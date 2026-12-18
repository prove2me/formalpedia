-- Prove2me | solution 1 for RedundancyFreeHam.eq_41
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:16:01.529195+00:00
-- url     : https://prove2.me/submissions/d2cf37b0-8eb0-4a59-997d-fd2b58df53fc

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass
import Theorems.hex_b7.hex_9c.Thm_RedundancyFreeHam_term_removal_monotone

open Matrix
open RedundancyFreeHam

namespace P2MEq41

section Pauli

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Tensor product of single-qubit matrices. -/
def tens (M : Q → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (QBasis Q) (QBasis Q) ℂ :=
  fun s t => ∏ q, M q (s q) (t q)

lemma pauliString_eq_tens (P : Q → Fin 4) : pauliString P = tens (fun q => pauli1 (P q)) := rfl

lemma tens_mul (M M' : Q → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens M' = tens (fun q => M q * M' q) := by
  ext s u
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (Finset.prod_mul_distrib).symm

lemma trace_tens (M : Q → Matrix (Fin 2) (Fin 2) ℂ) : (tens M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tens_one : tens (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  simp only [tens, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, s q ≠ t q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma tens_conjTranspose (M : Q → Matrix (Fin 2) (Fin 2) ℂ) :
    (tens M)ᴴ = tens (fun q => (M q)ᴴ) := by
  ext s t
  simp only [tens, Matrix.conjTranspose_apply, star_prod]

lemma p0 : pauli1 0 = 1 := rfl
lemma pX : pauli1 1 = !![0, 1; 1, 0] := rfl
lemma pY : pauli1 2 = !![0, -Complex.I; Complex.I, 0] := rfl
lemma pZ : pauli1 3 = !![1, 0; 0, -1] := rfl

lemma herm1 (k : Fin 4) : (pauli1 k)ᴴ = pauli1 k := by
  fin_cases k
  · simp [pauli1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]

lemma sq1 (k : Fin 4) : pauli1 k * pauli1 k = 1 := by
  fin_cases k
  · simp [pauli1]
  all_goals (ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])

lemma trace_pauli1_ne (k : Fin 4) (hk : k ≠ 0) : (pauli1 k).trace = 0 := by
  fin_cases k
  · exact absurd rfl hk
  all_goals simp [pauli1, Matrix.trace, Fin.sum_univ_two]

lemma pauli1_mul_letter (a : Fin 4) (x z : Fin 2) :
    ∃ c : ℂ, pauli1 a * pauli1 (letterOf x z) = c • pauli1 (letterOf (xBit a + x) (zBit a + z)) := by
  fin_cases a <;> fin_cases x <;> fin_cases z
  all_goals first
    | (refine ⟨1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, letterOf, xBit, zBit, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
    | (refine ⟨Complex.I, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, letterOf, xBit, zBit, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
    | (refine ⟨-Complex.I, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, letterOf, xBit, zBit, Matrix.mul_apply, Fin.sum_univ_two] <;> done)

lemma letterOf_ne_zero (x z : Fin 2) (h : x ≠ 0 ∨ z ≠ 0) : letterOf x z ≠ 0 := by
  fin_cases x <;> fin_cases z <;> simp_all [letterOf]

lemma pauli1_comm (a b : Fin 4) (h : xBit a * zBit b + zBit a * xBit b = 0) :
    pauli1 a * pauli1 b = pauli1 b * pauli1 a := by
  fin_cases a <;> fin_cases b <;> simp [xBit, zBit] at h ⊢
  all_goals (ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two])

lemma pauliString_herm (P : Q → Fin 4) : (pauliString P).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [pauliString_eq_tens, tens_conjTranspose]
  simp only [herm1]

lemma pauliString_sq (P : Q → Fin 4) : pauliString P * pauliString P = 1 := by
  rw [pauliString_eq_tens, tens_mul]
  simp only [sq1]
  exact tens_one

lemma pauliString_commute (P P' : Q → Fin 4)
    (h : ∀ q, xBit (P q) * zBit (P' q) + zBit (P q) * xBit (P' q) = 0) :
    Commute (pauliString P) (pauliString P') := by
  unfold Commute SemiconjBy
  rw [pauliString_eq_tens, pauliString_eq_tens, tens_mul, tens_mul]
  congr 1
  funext q
  exact pauli1_comm _ _ (h q)

lemma list_prod_pauli (L : List (Fin 4)) :
    ∃ c : ℂ, (L.map pauli1).prod = c • pauli1 (letterOf (L.map xBit).sum (L.map zBit).sum) := by
  induction L with
  | nil => exact ⟨1, by simp [letterOf, pauli1]⟩
  | cons a L ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := pauli1_mul_letter a (L.map xBit).sum (L.map zBit).sum
    refine ⟨c * c', ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hc, Matrix.mul_smul, hc', smul_smul]

lemma wordProd_pauli {ι : Type*} (T : ι → Q → Fin 4) (w : List ι) :
    wordProd (fun i => pauliString (T i)) w =
      tens (fun q => ((w.map (fun i => T i q)).map pauli1).prod) := by
  induction w with
  | nil => simp only [wordProd, List.map_nil, List.prod_nil]; exact tens_one.symm
  | cons i w ih =>
    simp only [wordProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pauliString_eq_tens, tens_mul]

lemma nsmul_fin2 (n : ℕ) (a : Fin 2) : n • a = if Odd n then a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases h : Odd n
    · have h' : ¬ Odd (n + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr h
      rw [if_pos h, if_neg h']
      fin_cases a <;> decide
    · have h' : Odd (n + 1) := by rw [Nat.odd_add_one]; exact h
      rw [if_neg h, if_pos h', zero_add]

lemma list_sum_map_eq_odd {ι : Type*} [Fintype ι] [DecidableEq ι] (w : List ι) (f : ι → Fin 2) :
    (w.map f).sum = ∑ i ∈ Finset.univ.filter (fun i => Odd (w.count i)), f i := by
  rw [Finset.sum_list_map_count, Finset.sum_filter]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_fin2]
  · intro i _ hi
    rw [List.mem_toFinset] at hi
    rw [List.count_eq_zero.mpr hi, zero_smul]

theorem isRF_of_pauliRF {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Q → Fin 4)
    (hT : PauliRedundancyFree T) : IsRedundancyFree (fun i => pauliString (T i)) := by
  intro w hw
  obtain ⟨i0, hi0⟩ := hw
  obtain ⟨q, hq⟩ := hT (Finset.univ.filter (fun i => Odd (w.count i))) ⟨i0, by simp [hi0]⟩
  rw [wordProd_pauli, trace_tens]
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  obtain ⟨c, hc⟩ := list_prod_pauli (w.map (fun i => T i q))
  rw [hc, Matrix.trace_smul, trace_pauli1_ne _ (letterOf_ne_zero _ _ ?_), smul_zero]
  rw [List.map_map, List.map_map, list_sum_map_eq_odd, list_sum_map_eq_odd]
  exact hq

lemma opNorm_le_one_of_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : Uᴴ * U = 1) : opNorm U ≤ 1 := by
  unfold opNorm
  set V := Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) U with hVdef
  have hV : star V * V = 1 := by
    rw [hVdef, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hU, map_one]
  have h1 : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hV]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  nlinarith [norm_nonneg V]

lemma opNorm_pauliString_le (P : Q → Fin 4) : opNorm (pauliString P) ≤ 1 :=
  opNorm_le_one_of_unitary _ (by rw [(pauliString_herm P).eq]; exact pauliString_sq P)

end Pauli

section Exp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma exp_smul_invol (P : Matrix κ κ ℂ) (hP : P * P = 1) (a : ℂ) :
    NormedSpace.exp (a • P) = Complex.cosh a • (1 : Matrix κ κ ℂ) + Complex.sinh a • P := by
  obtain ⟨Ep, hEp⟩ : ∃ E : Matrix κ κ ℂ, E = (1 / 2 : ℂ) • (1 + P) := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ E : Matrix κ κ ℂ, E = (1 / 2 : ℂ) • (1 - P) := ⟨_, rfl⟩
  have hPEp : P * Ep = Ep := by
    rw [hEp, Matrix.mul_smul, mul_add, mul_one, hP, add_comm]
  have hPEm : P * Em = -Em := by
    rw [hEm, Matrix.mul_smul, mul_sub, mul_one, hP, ← smul_neg, neg_sub]
  have hpow : ∀ n : ℕ, (a • P) ^ n = a ^ n • Ep + (-a) ^ n • Em := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, hEp, hEm, ← smul_add]
      rw [show (1 : Matrix κ κ ℂ) + P + (1 - P) = (2 : ℂ) • 1 by rw [two_smul]; abel]
      rw [smul_smul]; norm_num
    | succ n ih =>
      rw [pow_succ', ih, mul_add, smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, Matrix.mul_smul,
        hPEp, hPEm]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, pow_succ']
      ring
  have hsc : ∀ z : ℂ, HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • z ^ n) (Complex.exp z) := by
    intro z
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) z
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (a • P) ^ n)
      (Complex.exp a • Ep + Complex.exp (-a) • Em) := by
    have h1 := (hsc a).smul_const Ep
    have h2 := (hsc (-a)).smul_const Em
    have hfun : (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (a • P) ^ n) =
        fun n => (((n.factorial : ℚ)⁻¹) • a ^ n) • Ep + (((n.factorial : ℚ)⁻¹) • (-a) ^ n) • Em := by
      funext n
      rw [hpow n, smul_add, smul_assoc, smul_assoc]
    rw [hfun]
    exact h1.add h2
  have key : NormedSpace.exp (a • P) = Complex.exp a • Ep + Complex.exp (-a) • Em := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
    exact hs.tsum_eq
  rw [key, Complex.cosh, Complex.sinh, hEp, hEm]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma pow_expand {ι : Type*} [Fintype ι] (O : ι → Matrix κ κ ℂ) (c : ι → ℂ) (N : ℕ) :
    (∑ i, c i • O i) ^ N = ∑ w : Fin N → ι, (∏ t, c (w t)) • wordProd O (List.ofFn w) := by
  induction N with
  | zero =>
    simp [wordProd]
  | succ N ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
      wordProd, List.map_cons, List.prod_cons, smul_mul_smul_comm, mul_smul]

lemma trace_mul_exp_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (O : ι → Matrix κ κ ℂ)
    (hRF : IsRedundancyFree O) (c : ι → ℂ) (k : ι) (hk : c k = 0) :
    (O k * NormedSpace.exp (∑ i, c i • O i)).trace = 0 := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
  let T : Matrix κ κ ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap κ ℂ ℂ).comp (LinearMap.mulLeft ℂ (O k)))
  have hT : ∀ A, T A = (O k * A).trace := fun A => rfl
  simp only
  rw [← hT, T.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℚ) _)]
  have hz : ∀ N : ℕ, T (((N.factorial : ℚ)⁻¹) • (∑ i, c i • O i) ^ N) = 0 := by
    intro N
    rw [hT, Matrix.mul_smul, Matrix.trace_smul, pow_expand, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_zero, smul_zero]
    intro w _
    rw [Matrix.mul_smul, Matrix.trace_smul]
    by_cases hw : ∃ t, w t = k
    · obtain ⟨t, ht⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, hk]), zero_smul]
    · push Not at hw
      have hwp : O k * wordProd O (List.ofFn w) = wordProd O (k :: List.ofFn w) := by
        simp [wordProd]
      have hodd : Odd ((k :: List.ofFn w).count k) := by
        rw [List.count_cons_self, List.count_eq_zero.mpr]
        · exact odd_one
        · simp only [List.mem_ofFn, Set.mem_range, not_exists]
          exact hw
      rw [hwp, hRF _ ⟨k, hodd⟩, smul_zero]
  simp only [hz, tsum_zero]

lemma trace_exp_sum_commuting {ι : Type*} [Fintype ι] [DecidableEq ι] (O : ι → Matrix κ κ ℂ)
    (hRF : IsRedundancyFree O) (hsq : ∀ i, O i * O i = 1) (a : ι → ℝ) (R : Finset ι)
    (hcomm : ∀ i ∈ R, ∀ j ∈ R, Commute (O i) (O j)) :
    (NormedSpace.exp (∑ i ∈ R, ((a i : ℝ) : ℂ) • O i)).trace =
      (Fintype.card κ : ℂ) * ∏ i ∈ R, ((Real.cosh (a i) : ℝ) : ℂ) := by
  induction R using Finset.induction_on with
  | empty => simp [NormedSpace.exp_zero, Matrix.trace_one]
  | insert k R hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    have hcR : ∀ i ∈ R, ∀ j ∈ R, Commute (O i) (O j) := fun i hi j hj =>
      hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hck : Commute (((a k : ℝ) : ℂ) • O k) (∑ i ∈ R, ((a i : ℝ) : ℂ) • O i) := by
      apply Commute.sum_right
      intro i hi
      exact ((hcomm k (Finset.mem_insert_self k R) i
        (Finset.mem_insert_of_mem hi)).smul_left _).smul_right _
    have h0 : (O k * NormedSpace.exp (∑ i ∈ R, ((a i : ℝ) : ℂ) • O i)).trace = 0 := by
      have h := trace_mul_exp_eq_zero O hRF (fun i => if i ∈ R then ((a i : ℝ) : ℂ) else 0) k
        (by simp [hk])
      have e : (∑ i, (if i ∈ R then ((a i : ℝ) : ℂ) else 0) • O i) =
          ∑ i ∈ R, ((a i : ℝ) : ℂ) • O i := by
        simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [e] at h
      exact h
    rw [Matrix.exp_add_of_commute _ _ hck, exp_smul_invol (O k) (hsq k), add_mul, smul_mul_assoc,
      one_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ih hcR, h0,
      smul_zero, add_zero, smul_eq_mul, ← Complex.ofReal_cosh]
    ring

end Exp

section Removal

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma trace_exp_subset_le {ι : Type*} [Fintype ι] [DecidableEq ι] (O : ι → Matrix κ κ ℂ)
    (hHerm : ∀ i, (O i).IsHermitian) (hNorm : ∀ i, opNorm (O i) ≤ 1) (hRF : IsRedundancyFree O)
    (J : ι → ℝ) (R : Finset ι) :
    (NormedSpace.exp (∑ i ∈ R, (J i : ℂ) • O i)).trace.re ≤
      (NormedSpace.exp (∑ i, (J i : ℂ) • O i)).trace.re := by
  have key : ∀ S : Finset ι, (NormedSpace.exp (∑ i ∈ R, (J i : ℂ) • O i)).trace.re ≤
      (NormedSpace.exp (∑ i ∈ R ∪ S, (J i : ℂ) • O i)).trace.re := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hkS ih =>
      by_cases hk : k ∈ R ∪ S
      · rwa [Finset.union_insert, Finset.insert_eq_of_mem hk]
      · refine ih.trans ?_
        have h := term_removal_monotone O hHerm hNorm hRF
          (fun i => if i ∈ R ∪ S then J i else 0) k (J k)
        have hsub : R ∪ S ⊆ Finset.univ.erase k := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hi), Finset.mem_univ _⟩
        have e1 : ∑ i ∈ Finset.univ.erase k,
            (((fun i => if i ∈ R ∪ S then J i else 0) i : ℝ) : ℂ) • O i =
            ∑ i ∈ R ∪ S, (J i : ℂ) • O i := by
          rw [← Finset.sum_subset hsub (fun i _ hi => by simp only [if_neg hi]; simp)]
          exact Finset.sum_congr rfl fun i hi => by simp only [if_pos hi]
        rw [e1] at h
        rw [Finset.union_insert, Finset.sum_insert hk, add_comm]
        exact h
  have h := key Finset.univ
  rw [Finset.union_eq_right.mpr (Finset.subset_univ R)] at h
  exact h

end Removal

section Glass

lemma sum_trace_mul_trace {s : ℕ} (hs : 2 ≤ s) (c d : GF s) :
    ∑ y : GF s, Algebra.trace (ZMod 2) (GF s) (c * y) * Algebra.trace (ZMod 2) (GF s) (d * y) = 0 := by
  classical
  set f : GF s →ₗ[ZMod 2] ZMod 2 :=
    (Algebra.trace (ZMod 2) (GF s)).comp (LinearMap.mulLeft (ZMod 2) c) with hf
  set g : GF s →ₗ[ZMod 2] ZMod 2 :=
    (Algebra.trace (ZMod 2) (GF s)).comp (LinearMap.mulLeft (ZMod 2) d) with hg
  have hfin : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) < Module.finrank (ZMod 2) (GF s) := by
    rw [Module.finrank_prod, Module.finrank_self, GaloisField.finrank 2 (by omega)]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := f.prod g) hfin
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hw
  obtain ⟨hfw0, hgw0⟩ := hw
  have hfw : f w = 0 := hfw0
  have hgw : g w = 0 := hgw0
  have hfy : ∀ y, f y = Algebra.trace (ZMod 2) (GF s) (c * y) := fun y => rfl
  have hgy : ∀ y, g y = Algebra.trace (ZMod 2) (GF s) (d * y) := fun y => rfl
  apply Finset.sum_ninvolution (fun y => y + w)
  · intro y
    rw [← hfy, ← hgy, ← hfy, ← hgy, map_add, map_add, hfw, hgw, add_zero, add_zero]
    exact CharTwo.add_self_eq_zero _
  · intro y _ h
    apply hw0
    have := congrArg (· - y) h
    simpa using this
  · intro y; exact Finset.mem_univ _
  · intro y
    show y + w + w = y
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma glassA_sq {s : ℕ} (hs : 2 ≤ s) (α x z : GF s) :
    ∑ y : GF s, glassA α x y * glassA α y z = if x = z then 1 else 0 := by
  have e : ∀ y, glassA α x y * glassA α y z =
      (if x = y then (if y = z then (1 : ZMod 2) else 0) else 0) +
      (if x = y then Algebra.trace (ZMod 2) (GF s) (α * y * z) else 0) +
      (if y = z then Algebra.trace (ZMod 2) (GF s) (α * x * y) else 0) +
      Algebra.trace (ZMod 2) (GF s) (α * x * y) * Algebra.trace (ZMod 2) (GF s) (α * y * z) := by
    intro y
    unfold glassA
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have h0 : ∑ y : GF s, Algebra.trace (ZMod 2) (GF s) (α * x * y) *
      Algebra.trace (ZMod 2) (GF s) (α * y * z) = 0 := by
    have := sum_trace_mul_trace hs (α * x) (α * z)
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_right_comm α y z]
  rw [h0, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Glass

section GlassPRF

variable {N s : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}

lemma zBit_ite3 (a : ZMod 2) : (zBit (if a = 1 then 3 else 0) : ZMod 2) = a := by
  fin_cases a <;> rfl

theorem glass_PRF (hs : 2 ≤ s) (α : Fin N → GF s) :
    PauliRedundancyFree (glassString (G := G) (ori := ori) α) := by
  classical
  intro S hS
  by_cases hA : ∃ e i, (Sum.inr (Sum.inr (Sum.inl (e, i))) : GTerm G ori s) ∈ S
  · obtain ⟨e, i, hei⟩ := hA
    refine ⟨Sum.inr (e, i), Or.inl ?_⟩
    rw [Finset.sum_eq_single_of_mem _ hei]
    · simp [glassString, xBit]
    · intro T _ hT
      rcases T with ⟨v, j⟩ | ⟨v, j⟩ | ⟨e', j⟩ | ⟨e', j⟩
      · simp [glassString, xBit]
      · simp [glassString, xBit]
      · have : ¬ (e = e' ∧ i = j) := by
          rintro ⟨rfl, rfl⟩; exact hT rfl
        simp [glassString, xBit, this]
      · simp only [glassString]; split_ifs <;> simp [xBit]
  by_cases hB : ∃ e i, (Sum.inr (Sum.inr (Sum.inr (e, i))) : GTerm G ori s) ∈ S
  · obtain ⟨e, i, hei⟩ := hB
    refine ⟨Sum.inr (e, i), Or.inr ?_⟩
    rw [Finset.sum_eq_single_of_mem _ hei]
    · simp [glassString, zBit]
    · intro T _ hT
      rcases T with ⟨v, j⟩ | ⟨v, j⟩ | ⟨e', j⟩ | ⟨e', j⟩
      · simp [glassString, zBit]
      · simp [glassString, zBit]
      · simp only [glassString]; split_ifs <;> simp [zBit]
      · have : ¬ (e = e' ∧ i = j) := by
          rintro ⟨rfl, rfl⟩; exact hT rfl
        simp [glassString, zBit, this]
  push Not at hA hB
  by_cases hC : ∃ v i, (Sum.inl (v, i) : GTerm G ori s) ∈ S
  · obtain ⟨v, i, hvi⟩ := hC
    refine ⟨Sum.inl (v, i), Or.inl ?_⟩
    rw [Finset.sum_eq_single_of_mem _ hvi]
    · simp [glassString, xBit]
    · intro T hTS hT
      rcases T with ⟨v', j⟩ | ⟨v', j⟩ | ⟨e', j⟩ | ⟨e', j⟩
      · have : ¬ (v = v' ∧ i = j) := by
          rintro ⟨rfl, rfl⟩; exact hT rfl
        simp [glassString, xBit, this]
      · simp only [glassString]; split_ifs <;> simp [xBit]
      · exact absurd hTS (hA e' j)
      · exact absurd hTS (hB e' j)
  push Not at hC
  obtain ⟨T0, hT0⟩ := hS
  obtain ⟨v, i0, rfl⟩ : ∃ v i0, T0 = (Sum.inr (Sum.inl (v, i0)) : GTerm G ori s) := by
    rcases T0 with ⟨v', j⟩ | ⟨v', j⟩ | ⟨e', j⟩ | ⟨e', j⟩
    · exact absurd hT0 (hC v' j)
    · exact ⟨v', j, rfl⟩
    · exact absurd hT0 (hA e' j)
    · exact absurd hT0 (hB e' j)
  by_contra hcon
  push Not at hcon
  set S' : Finset (GF s) := Finset.univ.filter
    (fun i => (Sum.inr (Sum.inl (v, i)) : GTerm G ori s) ∈ S) with hS'
  have hi0 : i0 ∈ S' := by rw [hS', Finset.mem_filter]; exact ⟨Finset.mem_univ _, hT0⟩
  have hsumz : ∀ j, ((∑ T ∈ S, zBit (glassString α T (Sum.inl (v, j))) : Fin 2) : ZMod 2) =
      ∑ i ∈ S', glassA (α v) i j := by
    intro j
    have hinj : Set.InjOn (fun i : GF s => (Sum.inr (Sum.inl (v, i)) : GTerm G ori s)) S' := by
      intro a _ b _ hab
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hab
      exact hab.2
    have hsub : S'.image (fun i : GF s => (Sum.inr (Sum.inl (v, i)) : GTerm G ori s)) ⊆ S := by
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨i, hi, rfl⟩ := hT
      rw [hS', Finset.mem_filter] at hi
      exact hi.2
    rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
    · show (∑ i ∈ S', zBit (glassString α (Sum.inr (Sum.inl (v, i)) : GTerm G ori s)
        (Sum.inl (v, j))) : ZMod 2) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [glassString, true_and]
      exact zBit_ite3 _
    · intro T hTS hTn
      rcases T with ⟨v', j'⟩ | ⟨v', j'⟩ | ⟨e', j'⟩ | ⟨e', j'⟩
      · exact absurd hTS (hC v' j')
      · have hv : v ≠ v' := by
          rintro rfl
          apply hTn
          rw [Finset.mem_image]
          exact ⟨j', by rw [hS', Finset.mem_filter]; exact ⟨Finset.mem_univ _, hTS⟩, rfl⟩
        simp [glassString, zBit, hv]
      · exact absurd hTS (hA e' j')
      · exact absurd hTS (hB e' j')
  have hrow : ∀ j, ∑ i ∈ S', glassA (α v) i j = 0 := by
    intro j
    rw [← hsumz j]
    exact (hcon (Sum.inl (v, j))).2
  have h1 : ∑ j : GF s, (∑ i ∈ S', glassA (α v) i j) * glassA (α v) j i0 = 0 := by
    simp [hrow]
  have h2 : ∑ j : GF s, (∑ i ∈ S', glassA (α v) i j) * glassA (α v) j i0 = 1 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [glassA_sq hs]
    rw [Finset.sum_ite_eq']
    simp [hi0]
  rw [h1] at h2
  exact absurd h2 (by decide)

end GlassPRF

section Retained

variable {N s : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}

/-- Retained terms for the family choice `σ` (`false` = X family, `true` = Z family). -/
def keep (σ : Fin N → Bool) : GTerm G ori s → Prop
  | Sum.inl (v, _) => σ v = false
  | Sum.inr (Sum.inl (v, _)) => σ v = true
  | Sum.inr (Sum.inr (Sum.inl (e, _))) => σ e.1.1 = false ∧ σ e.1.2 = true
  | Sum.inr (Sum.inr (Sum.inr (e, _))) => σ e.1.1 = true ∧ σ e.1.2 = false

/-- The letter of the family `σ_w` (`X = 1`, `Z = 3`). -/
def fam (c : Bool) : Fin 4 := if c then 3 else 1

lemma keep_block (α : Fin N → GF s) (σ : Fin N → Bool) (T : GTerm G ori s) (hT : keep σ T)
    (w : Fin N) (j : GF s) :
    glassString α T (Sum.inl (w, j)) = 0 ∨ glassString α T (Sum.inl (w, j)) = fam (σ w) := by
  rcases T with ⟨v, i⟩ | ⟨v, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
  · simp only [keep] at hT
    simp only [glassString]
    split_ifs with h
    · right; rw [h.1]; simp [fam, hT]
    · left; rfl
  · simp only [keep] at hT
    simp only [glassString]
    split_ifs with h
    · right; rw [h.1]; simp [fam, hT]
    · left; rfl
  · simp only [keep] at hT
    simp only [glassString]
    split_ifs with h1 h2
    · right; rw [h1.1]; simp [fam, hT.1]
    · right; rw [h2.1]; simp [fam, hT.2]
    · left; rfl
  · simp only [keep] at hT
    simp only [glassString]
    split_ifs with h1 h2
    · right; rw [h1.1]; simp [fam, hT.1]
    · right; rw [h2.1]; simp [fam, hT.2]
    · left; rfl

lemma anc_ne_zero (α : Fin N → GF s) (T : GTerm G ori s) (e : GEdge G ori) (j : GF s)
    (h : glassString α T (Sum.inr (e, j)) ≠ 0) :
    T = Sum.inr (Sum.inr (Sum.inl (e, j))) ∨ T = Sum.inr (Sum.inr (Sum.inr (e, j))) := by
  rcases T with ⟨v, i⟩ | ⟨v, i⟩ | ⟨e', i⟩ | ⟨e', i⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [glassString] at h
    split_ifs at h with h1
    · obtain ⟨rfl, rfl⟩ := h1; left; rfl
    · exact absurd rfl h
  · simp only [glassString] at h
    split_ifs at h with h1
    · obtain ⟨rfl, rfl⟩ := h1; right; rfl
    · exact absurd rfl h

lemma symp_fam (a b : Fin 4) (c : Bool) (ha : a = 0 ∨ a = fam c) (hb : b = 0 ∨ b = fam c) :
    xBit a * zBit b + zBit a * xBit b = 0 := by
  cases c <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

lemma symp_zero_l (b : Fin 4) : xBit 0 * zBit b + zBit 0 * xBit b = 0 := by
  fin_cases b <;> decide

lemma symp_zero_r (a : Fin 4) : xBit a * zBit 0 + zBit a * xBit 0 = 0 := by
  fin_cases a <;> decide

lemma keep_commute (α : Fin N → GF s) (σ : Fin N → Bool) (T T' : GTerm G ori s)
    (hT : keep σ T) (hT' : keep σ T') :
    Commute (pauliString (glassString α T)) (pauliString (glassString α T')) := by
  by_cases hTT : T = T'
  · rw [hTT]
  apply pauliString_commute
  intro q
  rcases q with ⟨w, j⟩ | ⟨e, j⟩
  · exact symp_fam _ _ (σ w) (keep_block α σ T hT w j) (keep_block α σ T' hT' w j)
  · by_cases h1 : glassString α T (Sum.inr (e, j)) = 0
    · rw [h1]; exact symp_zero_l _
    by_cases h2 : glassString α T' (Sum.inr (e, j)) = 0
    · rw [h2]; exact symp_zero_r _
    exfalso
    rcases anc_ne_zero α T e j h1 with rfl | rfl <;> rcases anc_ne_zero α T' e j h2 with rfl | rfl
    · exact hTT rfl
    · simp only [keep] at hT hT'; rw [hT.1] at hT'; exact absurd hT'.1 (by decide)
    · simp only [keep] at hT hT'; rw [hT.1] at hT'; exact absurd hT'.1 (by decide)
    · exact hTT rfl

lemma prod_keep (σ : Fin N → Bool) (g : GTerm G ori s → ℝ) (A B : ℝ)
    (hg1 : ∀ x, g (Sum.inl x) = A) (hg2 : ∀ x, g (Sum.inr (Sum.inl x)) = A)
    (hg3 : ∀ x, g (Sum.inr (Sum.inr (Sum.inl x))) = B)
    (hg4 : ∀ x, g (Sum.inr (Sum.inr (Sum.inr x))) = B)
    [DecidablePred (keep (G := G) (ori := ori) (s := s) σ)] :
    ∏ T ∈ Finset.univ.filter (keep σ), g T =
      A ^ (N * Fintype.card (GF s)) *
        B ^ (Fintype.card (GF s) *
          (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card) := by
  classical
  rw [Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type, hg1, hg2, hg3, hg4, keep]
  have h1 : (∏ v : Fin N, ∏ _i : GF s, if σ v = false then A else 1) *
      (∏ v : Fin N, ∏ _i : GF s, if σ v = true then A else 1) =
      A ^ (N * Fintype.card (GF s)) := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ v : Fin N, (∏ _i : GF s, if σ v = false then A else 1) *
        (∏ _i : GF s, if σ v = true then A else 1) = A ^ Fintype.card (GF s) := by
      intro v
      cases σ v <;> simp [Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_congr rfl (fun v _ => this v), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  have h2 : (∏ e : GEdge G ori, ∏ _i : GF s,
        if σ e.1.1 = false ∧ σ e.1.2 = true then B else 1) *
      (∏ e : GEdge G ori, ∏ _i : GF s, if σ e.1.1 = true ∧ σ e.1.2 = false then B else 1) =
      B ^ (Fintype.card (GF s) *
          (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card) := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ e : GEdge G ori, (∏ _i : GF s, if σ e.1.1 = false ∧ σ e.1.2 = true then B else 1) *
        (∏ _i : GF s, if σ e.1.1 = true ∧ σ e.1.2 = false then B else 1) =
        if σ e.1.1 ≠ σ e.1.2 then B ^ Fintype.card (GF s) else 1 := by
      intro e
      cases σ e.1.1 <;> cases σ e.1.2 <;> simp [Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_congr rfl (fun e _ => this e), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, ← pow_mul]
  rw [← mul_assoc, h1, h2]

end Retained

section Cut

variable {N s : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}

lemma cut_le_edges (α : Fin N → GF s) (hadm : GlassAdmissible G α ori) (σ : Fin N → Bool)
    [DecidablePred (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)] :
    (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)).card ≤
      2 * (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card := by
  classical
  set E := Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2) with hE
  have hsub : Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2) ⊆
      E.image (fun e => e.1) ∪ E.image (fun e => (e.1.2, e.1.1)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hadj, hσ⟩ := hp
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases ho : ori p.1 p.2 = true
    · left; exact ⟨⟨p, hadj, ho⟩, by simp [hE, hσ], rfl⟩
    · right
      have ho' : ori p.2 p.1 = true := by
        have := hadm.2.2 p.1 p.2 hadj
        cases h : ori p.2 p.1 <;> simp_all
      exact ⟨⟨(p.2, p.1), hadj.symm, ho'⟩, by simp [hE, Ne.symm hσ], rfl⟩
  calc _ ≤ (E.image (fun e => e.1) ∪ E.image (fun e => (e.1.2, e.1.1))).card :=
        Finset.card_le_card hsub
    _ ≤ (E.image (fun e => e.1)).card + (E.image (fun e => (e.1.2, e.1.1))).card :=
        Finset.card_union_le _ _
    _ ≤ E.card + E.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * E.card := by ring

lemma card_adj_pairs (hG : IsCubic G) [DecidableRel G.Adj] :
    (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2)).card = 3 * N := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ v, (∑ u, if G.Adj v u then 1 else 0) = 3 := by
    intro v
    rw [← Finset.card_filter, ← SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.card_neighborFinset_eq_degree]
    convert hG v
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma cut_le_three (hG : IsCubic G) (σ : Fin N → Bool)
    [DecidablePred (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)] :
    (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)).card ≤ 3 * N := by
  classical
  rw [← card_adj_pairs hG]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma maxCut_le (hG : IsCubic G) : (maxCut G : ℝ) ≤ 3 * N / 2 := by
  classical
  have h : maxCut G ≤ 3 * N / 2 := by
    unfold maxCut
    apply Finset.sup_le
    intro σ _
    exact Nat.div_le_div_right (cut_le_three hG σ)
  calc (maxCut G : ℝ) ≤ ((3 * N / 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ ((3 * N : ℕ) : ℝ) / 2 := Nat.cast_div_le
    _ = 3 * N / 2 := by push_cast; ring

end Cut

section LogCosh

lemma sinh_le_mul_cosh (y : ℝ) (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y * Real.sinh y) (convex_Ici 0)
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro x _
      have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      have e : 1 * Real.cosh x + id x * Real.sinh x - Real.cosh x = x * Real.sinh x := by
        simp only [id]; ring
      rw [e] at h
      exact h.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.mpr (le_of_lt hx))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

lemma tanh_lower (y : ℝ) (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.sinh y / Real.cosh y := by
  have hmono : MonotoneOn (fun y => Real.sinh y / Real.cosh y - y + y ^ 3 / 3) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => (Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y) / Real.cosh y ^ 2
        - 1 + y ^ 2) (convex_Ici 0)
    · exact ((Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')).sub
        continuous_id |>.add ((continuous_pow 3).div_const 3)).continuousOn
    · intro x _
      have h := (((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').sub
        (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 3)
      exact (h.congr_deriv (by norm_num)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      have hc := Real.cosh_pos x
      have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := by
        rw [Real.cosh_sq]; ring
      have hk := sinh_le_mul_cosh x (le_of_lt hx')
      have hs0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr (le_of_lt hx')
      have h1 : Real.sinh x ^ 2 ≤ x ^ 2 * Real.cosh x ^ 2 := by
        have := mul_le_mul hk hk hs0 (mul_nonneg (le_of_lt hx') hc.le)
        nlinarith
      rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by nlinarith]
      have hc2 : 0 < Real.cosh x ^ 2 := by positivity
      have e1 : 1 / Real.cosh x ^ 2 = 1 - Real.sinh x ^ 2 / Real.cosh x ^ 2 := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc2.ne']
        linarith
      have e2 : Real.sinh x ^ 2 / Real.cosh x ^ 2 ≤ x ^ 2 := by
        rw [div_le_iff₀ hc2]; linarith
      rw [e1]; linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [Real.sinh_zero, Real.cosh_zero, div_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at this
  linarith

lemma log_cosh_ge (y : ℝ) (hy : 0 ≤ y) : y ^ 2 / 2 - y ^ 4 / 12 ≤ Real.log (Real.cosh y) := by
  have hmono : MonotoneOn (fun y => Real.log (Real.cosh y) - y ^ 2 / 2 + y ^ 4 / 12) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => Real.sinh y / Real.cosh y - y + y ^ 3 / 3) (convex_Ici 0)
    · exact (((Real.continuous_cosh.log (fun x => (Real.cosh_pos x).ne')).sub
        ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 12)).continuousOn
    · intro x _
      have h := (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 12)
      exact (h.congr_deriv (by norm_num <;> ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have := tanh_lower x (le_of_lt hx)
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [Real.cosh_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, add_zero] at this
  linarith

end LogCosh

end P2MEq41

open P2MEq41

theorem solution (s t b : ℕ) (hs : 16 ≤ 4 ^ s) (ht : 0 < t) (htb : t ≤ b) (N : ℕ)
    (G : SimpleGraph (Fin N)) (α : Fin N → GF s) (ori : Fin N → Fin N → Bool)
    (hG : IsCubic G) (hadm : GlassAdmissible G α ori) :
    (4 : ℝ) ^ s * N * Real.log (Real.cosh (b / Real.sqrt ((4 : ℝ) ^ s))) +
        (4 : ℝ) ^ s * Real.log (Real.cosh (t / Real.sqrt ((4 : ℝ) ^ s))) * maxCut G ≤
      Real.log (glassZ s t b G α ori) ∧
    (N : ℝ) * (b : ℝ) ^ 2 / 2 + (t : ℝ) ^ 2 / 2 * maxCut G -
        N * ((b : ℝ) ^ 4 / (12 * (4 : ℝ) ^ s) + (t : ℝ) ^ 4 / (8 * (4 : ℝ) ^ s)) ≤
      Real.log (glassZ s t b G α ori) := by
  classical
  have hs2 : 2 ≤ s := by
    by_contra h
    push Not at h
    interval_cases s <;> norm_num at hs
  have hb : 0 < b := lt_of_lt_of_le ht htb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hcard : Fintype.card (GF s) = 4 ^ s := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (2 * s) (by omega), pow_mul]
    norm_num
  have hnpos : (0 : ℝ) < (4 : ℝ) ^ s := by positivity
  have hβeq : glassBeta s b = b / Real.sqrt ((4 : ℝ) ^ s) := rfl
  have hβt : glassBeta s b * (t / b) = t / Real.sqrt ((4 : ℝ) ^ s) := by
    rw [hβeq]; field_simp
  -- the Hamiltonian as a sum of Pauli strings with real coefficients
  have hHam : -((glassBeta s b : ℝ) : ℂ) • glassHam s t b G α ori =
      ∑ T, (((-glassBeta s b * glassCoeff t b T : ℝ)) : ℂ) • pauliString (glassString α T) := by
    unfold glassHam hamiltonian
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have hRF : IsRedundancyFree (fun T : GTerm G ori s => pauliString (glassString α T)) :=
    isRF_of_pauliRF _ (glass_PRF hs2 α)
  have hHerm : ∀ T : GTerm G ori s, (pauliString (glassString α T)).IsHermitian :=
    fun T => pauliString_herm _
  have hNorm : ∀ T : GTerm G ori s, opNorm (pauliString (glassString α T)) ≤ 1 :=
    fun T => opNorm_pauliString_le _
  have hsq : ∀ T : GTerm G ori s, pauliString (glassString α T) * pauliString (glassString α T) = 1 :=
    fun T => pauliString_sq _
  -- a maximum cut
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N → Bool))
    Finset.univ_nonempty (fun σ : Fin N → Bool =>
      (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)).card / 2)
  have hmc : maxCut G =
      (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)).card / 2 := hσ
  have hmcE : maxCut G ≤ (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card := by
    rw [hmc]
    exact Nat.div_le_of_le_mul (cut_le_edges α hadm σ)
  -- the retained commuting family
  have hcommR : ∀ i ∈ Finset.univ.filter (keep (G := G) (ori := ori) (s := s) σ),
      ∀ j ∈ Finset.univ.filter (keep (G := G) (ori := ori) (s := s) σ),
      Commute (pauliString (glassString α i)) (pauliString (glassString α j)) := by
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    exact keep_commute α σ i j hi.2 hj.2
  have htrR := trace_exp_sum_commuting (fun T : GTerm G ori s => pauliString (glassString α T)) hRF
    hsq (fun T => -glassBeta s b * glassCoeff t b T) _ hcommR
  have hle := trace_exp_subset_le (fun T : GTerm G ori s => pauliString (glassString α T)) hHerm
    hNorm hRF (fun T => -glassBeta s b * glassCoeff t b T)
    (Finset.univ.filter (keep (G := G) (ori := ori) (s := s) σ))
  have hprod : ∏ T ∈ Finset.univ.filter (keep (G := G) (ori := ori) (s := s) σ),
      Real.cosh (-glassBeta s b * glassCoeff t b T) =
      Real.cosh (glassBeta s b) ^ (N * Fintype.card (GF s)) *
        Real.cosh (glassBeta s b * (t / b)) ^ (Fintype.card (GF s) *
          (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card) := by
    apply prod_keep σ (fun T => Real.cosh (-glassBeta s b * glassCoeff t b T))
    · intro x; simp [glassCoeff]
    · intro x; simp [glassCoeff]
    · intro x; simp [glassCoeff]
    · intro x; simp [glassCoeff]
  set E := (Finset.univ.filter (fun e : GEdge G ori => σ e.1.1 ≠ σ e.1.2)).card with hE
  have hZ : Real.cosh (glassBeta s b) ^ (N * Fintype.card (GF s)) *
      Real.cosh (glassBeta s b * (t / b)) ^ (Fintype.card (GF s) * E) ≤ glassZ s t b G α ori := by
    unfold glassZ
    rw [hHam]
    have hcardpos : (0 : ℝ) < Fintype.card (QBasis (GQubit G ori s)) := by
      exact_mod_cast Fintype.card_pos
    rw [le_inv_mul_iff₀ hcardpos, ← hprod]
    refine le_trans (le_of_eq ?_) hle
    rw [htrR, ← Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hL1 : 0 ≤ Real.log (Real.cosh (glassBeta s b)) := Real.log_nonneg (Real.one_le_cosh _)
  have hL2 : 0 ≤ Real.log (Real.cosh (glassBeta s b * (t / b))) :=
    Real.log_nonneg (Real.one_le_cosh _)
  have hpos : 0 < Real.cosh (glassBeta s b) ^ (N * Fintype.card (GF s)) *
      Real.cosh (glassBeta s b * (t / b)) ^ (Fintype.card (GF s) * E) := by positivity
  have hlog := Real.log_le_log hpos hZ
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hcard] at hlog
  push_cast at hlog
  have hmcR : (maxCut G : ℝ) ≤ E := by exact_mod_cast hmcE
  have first : (4 : ℝ) ^ s * N * Real.log (Real.cosh (b / Real.sqrt ((4 : ℝ) ^ s))) +
        (4 : ℝ) ^ s * Real.log (Real.cosh (t / Real.sqrt ((4 : ℝ) ^ s))) * maxCut G ≤
      Real.log (glassZ s t b G α ori) := by
    rw [← hβeq, ← hβt]
    have : (4 : ℝ) ^ s * Real.log (Real.cosh (glassBeta s b * (t / b))) * maxCut G ≤
        (4 : ℝ) ^ s * E * Real.log (Real.cosh (glassBeta s b * (t / b))) := by
      have := mul_le_mul_of_nonneg_left hmcR (mul_nonneg hnpos.le hL2)
      linarith
    linarith
  refine ⟨first, ?_⟩
  set n : ℝ := (4 : ℝ) ^ s with hn
  have hx1 := log_cosh_ge (b / Real.sqrt n) (by positivity)
  have hx2 := log_cosh_ge (t / Real.sqrt n) (by positivity)
  have hsq1 : (b / Real.sqrt n : ℝ) ^ 2 = b ^ 2 / n := by rw [div_pow, Real.sq_sqrt hnpos.le]
  have hsq2 : (t / Real.sqrt n : ℝ) ^ 2 = t ^ 2 / n := by rw [div_pow, Real.sq_sqrt hnpos.le]
  have hq1 : (b / Real.sqrt n : ℝ) ^ 4 = (b ^ 2 / n) ^ 2 := by rw [← hsq1]; ring
  have hq2 : (t / Real.sqrt n : ℝ) ^ 4 = (t ^ 2 / n) ^ 2 := by rw [← hsq2]; ring
  rw [hsq1, hq1] at hx1
  rw [hsq2, hq2] at hx2
  have hmc3 := maxCut_le hG
  have hmc0 : (0 : ℝ) ≤ maxCut G := Nat.cast_nonneg _
  have k1 : (N : ℝ) * b ^ 2 / 2 - N * (b ^ 4 / (12 * n)) ≤
      n * N * Real.log (Real.cosh (b / Real.sqrt n)) := by
    have e : n * N * (b ^ 2 / n / 2 - (b ^ 2 / n) ^ 2 / 12) =
        (N : ℝ) * b ^ 2 / 2 - N * (b ^ 4 / (12 * n)) := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hx1 (by positivity)
  have k2 : (t : ℝ) ^ 2 / 2 * maxCut G - N * (t ^ 4 / (8 * n)) ≤
      n * Real.log (Real.cosh (t / Real.sqrt n)) * maxCut G := by
    have h3 : n * (t ^ 2 / n / 2 - (t ^ 2 / n) ^ 2 / 12) * maxCut G ≤
        n * Real.log (Real.cosh (t / Real.sqrt n)) * maxCut G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hnpos.le) hmc0
    have h4 : n * (t ^ 2 / n / 2 - (t ^ 2 / n) ^ 2 / 12) * maxCut G =
        (t : ℝ) ^ 2 / 2 * maxCut G - maxCut G * (t ^ 4 / (12 * n)) := by
      field_simp
    have h5 : (maxCut G : ℝ) * (t ^ 4 / (12 * n)) ≤ N * (t ^ 4 / (8 * n)) := by
      have ht4 : (0 : ℝ) ≤ t ^ 4 / (12 * n) := by positivity
      have := mul_le_mul_of_nonneg_right hmc3 ht4
      have e : (3 * (N : ℝ) / 2) * (t ^ 4 / (12 * n)) = N * (t ^ 4 / (8 * n)) := by
        field_simp; ring
      linarith
    linarith
  have e3 : (N : ℝ) * (b ^ 4 / (12 * n) + t ^ 4 / (8 * n)) =
      N * (b ^ 4 / (12 * n)) + N * (t ^ 4 / (8 * n)) := by ring
  rw [e3]
  linarith

