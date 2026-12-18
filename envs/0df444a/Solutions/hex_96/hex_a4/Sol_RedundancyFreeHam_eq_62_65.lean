-- Prove2me | solution 1 for RedundancyFreeHam.eq_62_65
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:45:28.282934+00:00
-- url     : https://prove2.me/submissions/5ab5ee4f-52a0-4fa0-a71f-5c9ac854754e

import Mathlib
import Definitions.hex_46.hex_df.Def_RedundancyFreeHam_Examples

open Matrix
open RedundancyFreeHam

namespace P2MEq6265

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

end Pauli

section Exp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma exp_mul_invol (Λ U : Matrix κ κ ℂ) (hU : U * U = 1) (hc : Commute Λ U) :
    NormedSpace.exp (Λ * U) =
      NormedSpace.exp Λ * ((1 / 2 : ℂ) • (1 + U)) +
        NormedSpace.exp (-Λ) * ((1 / 2 : ℂ) • (1 - U)) := by
  obtain ⟨Ep, hEp⟩ : ∃ E : Matrix κ κ ℂ, E = (1 / 2 : ℂ) • (1 + U) := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ E : Matrix κ κ ℂ, E = (1 / 2 : ℂ) • (1 - U) := ⟨_, rfl⟩
  rw [← hEp, ← hEm]
  have hUEp : U * Ep = Ep := by rw [hEp, Matrix.mul_smul, mul_add, mul_one, hU, add_comm]
  have hUEm : U * Em = -Em := by
    rw [hEm, Matrix.mul_smul, mul_sub, mul_one, hU, ← smul_neg, neg_sub]
  have hsum : Ep + Em = 1 := by
    rw [hEp, hEm, ← smul_add,
      show (1 : Matrix κ κ ℂ) + U + (1 - U) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
    norm_num
  have hpow : ∀ n : ℕ, (Λ * U) ^ n = Λ ^ n * Ep + (-Λ) ^ n * Em := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      rw [pow_succ', ih, mul_add]
      have e1 : Λ * U * (Λ ^ n * Ep) = Λ ^ (n + 1) * Ep := by
        calc Λ * U * (Λ ^ n * Ep) = Λ * (U * Λ ^ n) * Ep := by simp only [mul_assoc]
          _ = Λ * (Λ ^ n * U) * Ep := by rw [← (hc.pow_left n).eq]
          _ = Λ * Λ ^ n * (U * Ep) := by simp only [mul_assoc]
          _ = Λ ^ (n + 1) * Ep := by rw [hUEp, pow_succ']
      have e2 : Λ * U * ((-Λ) ^ n * Em) = (-Λ) ^ (n + 1) * Em := by
        calc Λ * U * ((-Λ) ^ n * Em) = Λ * (U * (-Λ) ^ n) * Em := by simp only [mul_assoc]
          _ = Λ * ((-Λ) ^ n * U) * Em := by rw [← (hc.neg_left.pow_left n).eq]
          _ = Λ * (-Λ) ^ n * (U * Em) := by simp only [mul_assoc]
          _ = (-Λ) ^ (n + 1) * Em := by
            rw [hUEm, pow_succ']; simp only [mul_neg, neg_mul, mul_assoc]
      rw [e1, e2]
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (Λ * U) ^ n)
      (NormedSpace.exp Λ * Ep + NormedSpace.exp (-Λ) * Em) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) Λ).mul_right Ep
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-Λ)).mul_right Em
    have hfun : (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (Λ * U) ^ n) =
        fun n => ((n.factorial : ℚ)⁻¹ • Λ ^ n) * Ep + ((n.factorial : ℚ)⁻¹ • (-Λ) ^ n) * Em := by
      funext n
      rw [hpow n, smul_add, smul_mul_assoc, smul_mul_assoc]
    rw [hfun]
    exact h1.add h2
  exact (congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ)) (Λ * U)).trans hs.tsum_eq

end Exp

section GForm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Row-form matrix `M x y = δ_{y,x} p x + [y = f x] q x`. -/
def rowM (f : κ → κ) (p q : κ → ℂ) : Matrix κ κ ℂ :=
  fun x y => (if y = x then p x else 0) + (if y = f x then q x else 0)

lemma rowM_mul_apply (f : κ → κ) (p q : κ → ℂ) (M : Matrix κ κ ℂ) (x z : κ) :
    (rowM f p q * M) x z = p x * M x z + q x * M (f x) z := by
  simp only [rowM, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma exp_gform (G : Matrix κ κ ℂ) (D c : κ → ℝ) (f : κ → κ) (hf : ∀ x, f (f x) = x)
    (hfx : ∀ x, f x ≠ x) (hD : ∀ x, D (f x) = -D x) (hc : ∀ x, c (f x) = c x)
    (hG : G = rowM f (fun x => (D x : ℂ)) (fun x => (c x : ℂ))) (β : ℝ) :
    NormedSpace.exp (-(β : ℂ) • G) =
      rowM f (fun x => ((Real.cosh (β * Real.sqrt (D x ^ 2 + c x ^ 2)) -
          D x * Real.sinh (β * Real.sqrt (D x ^ 2 + c x ^ 2)) /
            Real.sqrt (D x ^ 2 + c x ^ 2) : ℝ) : ℂ))
        (fun x => ((-(c x * Real.sinh (β * Real.sqrt (D x ^ 2 + c x ^ 2)) /
          Real.sqrt (D x ^ 2 + c x ^ 2)) : ℝ) : ℂ)) := by
  set lam : κ → ℝ := fun x => Real.sqrt (D x ^ 2 + c x ^ 2) with hlam
  have hlamf : ∀ x, lam (f x) = lam x := by
    intro x; simp only [hlam, hD, hc, neg_sq]
  have hlamsq : ∀ x, lam x ^ 2 = D x ^ 2 + c x ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hlam0 : ∀ x, lam x = 0 → D x = 0 ∧ c x = 0 := by
    intro x h
    have h2 := hlamsq x
    rw [h] at h2
    constructor <;> nlinarith [sq_nonneg (D x), sq_nonneg (c x)]
  set u1 : κ → ℂ := fun x => if lam x = 0 then 1 else (D x : ℂ) / (lam x : ℂ) with hu1
  set u2 : κ → ℂ := fun x => if lam x = 0 then 0 else (c x : ℂ) / (lam x : ℂ) with hu2
  set U := rowM f u1 u2 with hU
  set Λ : Matrix κ κ ℂ := Matrix.diagonal (fun x => ((-β * lam x : ℝ) : ℂ)) with hΛ
  have hGU : -(β : ℂ) • G = Λ * U := by
    ext x y
    rw [hΛ, Matrix.diagonal_mul, Matrix.smul_apply, hG, hU]
    simp only [rowM, smul_eq_mul, hu1, hu2]
    by_cases h0 : lam x = 0
    · obtain ⟨hD0, hc0⟩ := hlam0 x h0
      simp [h0, hD0, hc0]
    · have h0' : (lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      simp only [h0, if_false]
      push_cast
      split_ifs <;> field_simp <;> ring
  have hUU : U * U = 1 := by
    ext x z
    rw [hU, rowM_mul_apply]
    simp only [rowM, hf, Matrix.one_apply]
    by_cases h0 : lam x = 0
    · have h0f : lam (f x) = 0 := by rw [hlamf]; exact h0
      simp only [hu1, hu2, h0, h0f, if_true]
      by_cases hzx : z = x
      · subst hzx; simp [hfx z]
      · simp [hzx, Ne.symm hzx]
    · have h0f : lam (f x) ≠ 0 := by rw [hlamf]; exact h0
      have h0' : (lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      simp only [hu1, hu2, h0, h0f, if_false, hlamf, hD, hc]
      have hsq : ((D x : ℂ) / lam x) ^ 2 + ((c x : ℂ) / lam x) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h0')]
        exact_mod_cast (hlamsq x).symm
      by_cases hzx : z = x
      · subst hzx
        have hne : ¬ (z = f z) := fun h => hfx z h.symm
        simp only [if_true, hne, if_false, add_zero]
        push_cast
        linear_combination hsq
      · by_cases hzf : z = f x
        · subst hzf
          simp only [if_true, hfx x, if_false, zero_add, add_zero, Ne.symm (hfx x)]
          push_cast
          ring
        · simp [hzx, hzf, Ne.symm hzx]
  have hcomm : Commute Λ U := by
    show Λ * U = U * Λ
    ext x y
    rw [hΛ, Matrix.diagonal_mul, Matrix.mul_diagonal, hU]
    simp only [rowM]
    by_cases hyx : y = x
    · subst hyx; ring
    · by_cases hyf : y = f x
      · subst hyf; rw [hlamf]; ring
      · simp [hyx, hyf]
  rw [hGU, exp_mul_invol Λ U hUU hcomm, hΛ, Matrix.diagonal_neg, Matrix.exp_diagonal,
    Matrix.exp_diagonal]
  ext x y
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Pi.coe_exp, smul_eq_mul]
  rw [← Complex.exp_eq_exp_ℂ]
  have e1 : Complex.exp (((-β * lam x : ℝ) : ℂ)) = ((Real.exp (-β * lam x) : ℝ) : ℂ) :=
    (Complex.ofReal_exp _).symm
  have e2 : Complex.exp (-((-β * lam x : ℝ) : ℂ)) = ((Real.exp (β * lam x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 2; ring
  rw [e1, e2]
  simp only [rowM, hU, hu1, hu2]
  rw [Real.cosh_eq, Real.sinh_eq]
  have hl : ∀ z, Real.sqrt (D z ^ 2 + c z ^ 2) = lam z := fun z => rfl
  simp only [hl]
  by_cases hyx : y = x
  · subst hyx
    have hne : ¬ (y = f y) := fun h => hfx y h.symm
    simp only [if_true, hne, if_false, add_zero]
    by_cases h0 : lam y = 0
    · simp only [h0, if_true, mul_zero, Real.exp_zero, div_zero]
      push_cast
      norm_num
    · simp only [h0, if_false]
      have h0' : (lam y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      push_cast
      field_simp
      ring
  · have hxy : ¬ (x = y) := fun h => hyx h.symm
    by_cases hyf : y = f x
    · subst hyf
      simp only [hxy, if_false, if_true, zero_add, hyx]
      by_cases h0 : lam x = 0
      · simp only [h0, if_true, mul_zero, Real.exp_zero, div_zero]
        push_cast; ring
      · simp only [h0, if_false]
        have h0' : (lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        push_cast
        field_simp
        ring
    · simp [hxy, hyx, hyf]

end GForm

section Entries

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Bit flip on the `X`-letters of `P`. -/
def flipP (P : Q → Fin 4) (x : QBasis Q) : QBasis Q := fun q => if P q = 1 then x q + 1 else x q

/-- Sign from the `Z`-letters of `P`. -/
def sgnP (P : Q → Fin 4) (x : QBasis Q) : ℂ := ∏ q, (if P q = 3 ∧ x q = 1 then -1 else 1)

lemma pauli1_entry (p : Fin 4) (hp : p ≠ 2) (a b : Fin 2) :
    pauli1 p a b =
      if b = (if p = 1 then a + 1 else a) then (if p = 3 ∧ a = 1 then -1 else 1) else 0 := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> simp [pauli1] at hp ⊢

lemma pauliString_entry (P : Q → Fin 4) (hP : ∀ q, P q ≠ 2) (x y : QBasis Q) :
    pauliString P x y = if y = flipP P x then sgnP P x else 0 := by
  unfold pauliString
  rw [Finset.prod_congr rfl (fun q _ => pauli1_entry (P q) (hP q) (x q) (y q)),
    Fintype.prod_ite_zero]
  by_cases h : y = flipP P x
  · rw [if_pos (fun q => by rw [h]; rfl), if_pos h]; rfl
  · rw [if_neg, if_neg h]
    intro hall; exact h (funext fun q => by rw [hall q]; rfl)

end Entries

section Cond

/-- Complement of a bit string. -/
def flipAll {d : ℕ} (x : QBasis (Fin d)) : QBasis (Fin d) := fun q => x q + 1

/-- Diagonal part `Σ_i Z_i` of `G_d`. -/
noncomputable def Dc {d : ℕ} (x : QBasis (Fin d)) : ℝ := ∑ i : Fin d, (if x i = 1 then -1 else 1)

lemma flipAll_flipAll {d : ℕ} (x : QBasis (Fin d)) : flipAll (flipAll x) = x := by
  funext q; simp only [flipAll]; generalize x q = a; fin_cases a <;> decide

lemma flipAll_ne {d : ℕ} (hd : 1 ≤ d) (x : QBasis (Fin d)) : flipAll x ≠ x := by
  intro h
  have := congrFun h ⟨0, hd⟩
  simp only [flipAll] at this
  generalize x ⟨0, hd⟩ = a at this
  fin_cases a <;> simp_all

lemma Dc_flip {d : ℕ} (x : QBasis (Fin d)) : Dc (flipAll x) = -Dc x := by
  simp only [Dc, flipAll, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a : Fin 2, (if a + 1 = 1 then (-1 : ℝ) else 1) = -(if a = 1 then -1 else 1) := by
    intro a; fin_cases a <;> norm_num
  exact key (x i)

lemma condHam_rowM (d : ℕ) :
    condHam d = rowM flipAll (fun x => ((Dc x : ℝ) : ℂ)) (fun _ => ((d : ℝ) : ℂ)) := by
  ext x y
  unfold condHam
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hZ : ∀ i : Fin d, pauliString (fun q : Fin d => if q = i then (3 : Fin 4) else 0) x y =
      if y = x then (if x i = 1 then -1 else 1) else 0 := by
    intro i
    rw [pauliString_entry _ (fun q => by split_ifs <;> decide)]
    have hf : flipP (fun q : Fin d => if q = i then (3 : Fin 4) else 0) x = x := by
      funext q; simp only [flipP]; split_ifs with h1 h2 <;> simp_all
    have hs : sgnP (fun q : Fin d => if q = i then (3 : Fin 4) else 0) x =
        if x i = 1 then -1 else 1 := by
      unfold sgnP
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hf, hs]
  have hX : pauliString (fun _ : Fin d => (1 : Fin 4)) x y = if y = flipAll x then 1 else 0 := by
    rw [pauliString_entry _ (fun q => by decide)]
    have hf : flipP (fun _ : Fin d => (1 : Fin 4)) x = flipAll x := by
      funext q; simp [flipP, flipAll]
    have hs : sgnP (fun _ : Fin d => (1 : Fin 4)) x = 1 := by
      unfold sgnP; simp
    rw [hf, hs]
  have hcast : ∀ i, (((if x i = 1 then (-1 : ℝ) else 1 : ℝ)) : ℂ) = if x i = 1 then -1 else 1 := by
    intro i; split_ifs <;> simp
  simp only [hZ, hX, rowM, Dc, smul_eq_mul]
  push_cast
  simp only [hcast]
  by_cases h1 : y = x <;> by_cases h2 : y = flipAll x <;> simp [h1, h2]

end Cond

section CondFacts

lemma sum_half (m : ℕ) (a b : ℝ) :
    ∑ i : Fin (m + m), (if i.val < m then a else b) = m * a + m * b := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then a else b) (m + m), Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then a else b) = ∑ _x ∈ Finset.range m, a :=
    Finset.sum_congr rfl fun x hx => by rw [if_pos (Finset.mem_range.mp hx)]
  have h2 : ∑ x ∈ Finset.range m, (if m + x < m then a else b) = ∑ _x ∈ Finset.range m, b :=
    Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]

lemma fin2_flip_comm (a b : Fin 2) (h : a = b + 1) : b = a + 1 := by
  subst h; fin_cases b <;> decide

lemma mix_eq {d : ℕ} (T : Finset (Fin d)) (x y : QBasis (Fin d))
    (h : (fun q => if q ∈ T then x q else y q) = (fun q => if q ∈ T then y q else x q)) :
    x = y := by
  funext q
  have := congrFun h q
  by_cases hq : q ∈ T <;> simp only [hq, if_true, if_false] at this
  · exact this
  · exact this.symm

lemma mix_eq_flip {d : ℕ} (T : Finset (Fin d)) (x y : QBasis (Fin d))
    (h : (fun q => if q ∈ T then x q else y q) = flipAll (fun q => if q ∈ T then y q else x q)) :
    y = flipAll x := by
  funext q
  have := congrFun h q
  by_cases hq : q ∈ T <;> simp only [hq, if_true, if_false, flipAll] at this
  · exact fin2_flip_comm _ _ this
  · simp only [flipAll]; exact this

end CondFacts

section CondPart

lemma cond_part (d : ℕ) (hd : 2 ≤ d) (heven : Even d) : ∀ β : ℝ, 0 ≤ β →
      let M := ptranspose (condL1 d) (NormedSpace.exp (-(β : ℂ) • condHam d))
      M (condStr d true) (condStr d true) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d false) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d true) (condStr d false) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d true) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      (∀ x y, (x = condStr d true ∨ x = condStr d false) → y ≠ condStr d true →
        y ≠ condStr d false → M x y = 0 ∧ M y x = 0) ∧
      Module.End.HasEigenvalue (Matrix.toLin' M)
        (((Real.cosh (β * d) - Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2 : ℝ)) : ℂ) := by
  intro β _
  have hd1 : 1 ≤ d := by omega
  obtain ⟨m, hm⟩ := heven
  have hdm : d / 2 = m := by omega
  have hm1 : 1 ≤ m := by omega
  have hE := exp_gform (condHam d) Dc (fun _ => (d : ℝ)) flipAll flipAll_flipAll (flipAll_ne hd1)
    Dc_flip (fun _ => rfl) (condHam_rowM d) β
  set E := NormedSpace.exp (-(β : ℂ) • condHam d) with hEdef
  intro M
  set ct := condStr d true with hct
  set cf := condStr d false with hcf
  set T := condL1 d with hT
  have hMst : ∀ s t, M s t = E (fun q => if q ∈ T then t q else s q)
      (fun q => if q ∈ T then s q else t q) := fun s t => rfl
  have hct_q : ∀ q : Fin d, ct q = if q.val < m then 1 else 0 := by
    intro q; simp only [hct, condStr, hdm]; by_cases h : q.val < m <;> simp [h]
  have hcf_q : ∀ q : Fin d, cf q = if q.val < m then 0 else 1 := by
    intro q; simp only [hcf, condStr, hdm]; by_cases h : q.val < m <;> simp [h]
  have hTq : ∀ q : Fin d, q ∈ T ↔ q.val < m := by intro q; simp [hT, condL1, hdm]
  set z0 : QBasis (Fin d) := fun _ => 0 with hz0
  set z1 : QBasis (Fin d) := fun _ => 1 with hz1
  have hmix1 : (fun q => if q ∈ T then cf q else ct q) = z0 := by
    funext q; rw [hcf_q, hct_q]; by_cases h : q.val < m <;> simp [hTq, h, hz0]
  have hmix2 : (fun q => if q ∈ T then ct q else cf q) = z1 := by
    funext q; rw [hcf_q, hct_q]; by_cases h : q.val < m <;> simp [hTq, h, hz1]
  have hself : ∀ x : QBasis (Fin d), (fun q => if q ∈ T then x q else x q) = x := by
    intro x; funext q; simp
  have hflip_ct : flipAll ct = cf := by
    funext q; simp only [flipAll, hct_q, hcf_q]; split_ifs <;> decide
  have hflip_cf : flipAll cf = ct := by
    funext q; simp only [flipAll, hct_q, hcf_q]; split_ifs <;> decide
  have hflip_z0 : flipAll z0 = z1 := by funext q; rfl
  have hflip_z1 : flipAll z1 = z0 := by funext q; rfl
  have hne_ctcf : ct ≠ cf := by
    intro h; have := congrFun h ⟨0, by omega⟩
    rw [hct_q, hcf_q] at this; simp [show (0 : ℕ) < m by omega] at this
  have hne_z : z1 ≠ z0 := by
    intro h; have := congrFun h ⟨0, by omega⟩
    exact absurd this (by decide)
  have hdR : (d : ℝ) = m + m := by exact_mod_cast hm
  have hD_ct : Dc ct = 0 := by
    unfold Dc
    have : ∀ q : Fin d, (if ct q = 1 then (-1 : ℝ) else 1) = if q.val < m then -1 else 1 := by
      intro q; rw [hct_q]; by_cases h : q.val < m <;> simp [h]
    simp only [this]
    subst hm
    rw [sum_half]; ring
  have hD_cf : Dc cf = 0 := by
    unfold Dc
    have : ∀ q : Fin d, (if cf q = 1 then (-1 : ℝ) else 1) = if q.val < m then 1 else -1 := by
      intro q; rw [hcf_q]; by_cases h : q.val < m <;> simp [h]
    simp only [this]
    subst hm
    rw [sum_half]; ring
  have hD_z0 : Dc z0 = d := by
    unfold Dc; simp [hz0]
  have hD_z1 : Dc z1 = -d := by
    unfold Dc; simp [hz1]
  have hEab : ∀ a b, E a b =
      (if b = a then (((Real.cosh (β * Real.sqrt (Dc a ^ 2 + (d : ℝ) ^ 2)) -
        Dc a * Real.sinh (β * Real.sqrt (Dc a ^ 2 + (d : ℝ) ^ 2)) /
          Real.sqrt (Dc a ^ 2 + (d : ℝ) ^ 2) : ℝ)) : ℂ) else 0) +
      (if b = flipAll a then ((-((d : ℝ) * Real.sinh (β * Real.sqrt (Dc a ^ 2 + (d : ℝ) ^ 2)) /
        Real.sqrt (Dc a ^ 2 + (d : ℝ) ^ 2)) : ℝ) : ℂ) else 0) := by
    intro a b; rw [hE]; rfl
  have hs0 : Real.sqrt ((0 : ℝ) ^ 2 + (d : ℝ) ^ 2) = d := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (Nat.cast_nonneg d)]
  have hs2 : Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * d := by
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg d)]
  have hs2' : Real.sqrt ((-(d : ℝ)) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * d := by rw [neg_sq, hs2]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hval : (-((d : ℝ) * Real.sinh (β * (Real.sqrt 2 * d)) / (Real.sqrt 2 * d)) : ℝ) =
      -(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) := by
    rw [show β * (Real.sqrt 2 * d) = Real.sqrt 2 * β * d by ring]
    field_simp
  have e11 : M ct ct = ((Real.cosh (β * d) : ℝ) : ℂ) := by
    rw [hMst, hself, hEab, if_pos rfl, hflip_ct, if_neg hne_ctcf, hD_ct, hs0]
    simp
  have e22 : M cf cf = ((Real.cosh (β * d) : ℝ) : ℂ) := by
    rw [hMst, hself, hEab, if_pos rfl, hflip_cf, if_neg (Ne.symm hne_ctcf), hD_cf, hs0]
    simp
  have e12 : M ct cf = ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hMst, hmix1, hmix2, hEab, if_neg hne_z, hflip_z0, if_pos rfl, zero_add, hD_z0, hs2, hval]
  have e21 : M cf ct = ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hMst, hmix1, hmix2, hEab, if_neg (Ne.symm hne_z), hflip_z1, if_pos rfl, zero_add, hD_z1,
      hs2', hval]
  have hzero : ∀ x y, (x = ct ∨ x = cf) → y ≠ ct → y ≠ cf → M x y = 0 ∧ M y x = 0 := by
    intro x y hx hy1 hy2
    have hxy : x ≠ y := by
      rintro rfl; rcases hx with h | h
      · exact hy1 h
      · exact hy2 h
    have hfl : y ≠ flipAll x := by
      rcases hx with rfl | rfl
      · rw [hflip_ct]; exact hy2
      · rw [hflip_cf]; exact hy1
    constructor
    · rw [hMst, hEab, if_neg (fun h => hxy (mix_eq T x y h)),
        if_neg (fun h => hfl (mix_eq_flip T x y h)), add_zero]
    · rw [hMst, hEab, if_neg (fun h => hxy (mix_eq T y x h).symm), if_neg, add_zero]
      intro h
      have := mix_eq_flip T y x h
      apply hfl; rw [this, flipAll_flipAll]
  have hev : Module.End.HasEigenvalue (Matrix.toLin' M)
      (((Real.cosh (β * d) - Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2 : ℝ)) : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := fun z => if z = ct ∨ z = cf then (1 : ℂ) else 0)
    rw [Module.End.hasEigenvector_iff]
    constructor
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      funext z
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hv : ∀ w, (if w = ct ∨ w = cf then (1 : ℂ) else 0) =
          (if w = ct then 1 else 0) + (if w = cf then 1 else 0) := by
        intro w
        by_cases h1 : w = ct
        · subst h1; simp [hne_ctcf]
        · by_cases h2 : w = cf
          · subst h2; simp [Ne.symm hne_ctcf]
          · simp [h1, h2]
      simp only [hv, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h1 : z = ct
      · subst h1
        rw [e11, e12, if_pos rfl, if_neg hne_ctcf]
        push_cast; ring
      · by_cases h2 : z = cf
        · subst h2
          rw [e21, e22, if_neg (Ne.symm hne_ctcf), if_pos rfl]
          push_cast; ring
        · rw [(hzero ct z (Or.inl rfl) h1 h2).2, (hzero cf z (Or.inr rfl) h1 h2).2,
            if_neg h1, if_neg h2]
    · intro h
      have := congrFun h ct
      simp at this
  exact ⟨e11, e22, e12, e21, hzero, hev⟩

end CondPart

section Had

/-- `1/√2`. -/
noncomputable def rh : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma rh_sq : rh * rh = 1 / 2 := by
  unfold rh
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

/-- The Hadamard matrix. -/
noncomputable def had : Matrix (Fin 2) (Fin 2) ℂ := fun a b => rh * (if a = 1 ∧ b = 1 then -1 else 1)

lemma had_symm (a b : Fin 2) : had a b = had b a := by
  simp only [had, and_comm]

lemma rh_sq' : rh ^ 2 = 1 / 2 := by rw [sq, rh_sq]

lemma had_star (a b : Fin 2) : star (had a b) = had a b := by
  unfold had rh
  split_ifs <;> simp [Complex.conj_ofReal]

lemma had_sq : had * had = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> (try simp only [rh_sq']) <;>
    (try norm_num)

lemma had_X : had * pauli1 1 * had = pauli1 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, pauli1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    (try simp only [rh_sq']) <;> (try norm_num)

lemma had_Z : had * pauli1 3 * had = pauli1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, pauli1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    (try simp only [rh_sq']) <;> (try norm_num)

end Had

section WConj

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The Hadamard transform on all qubits. -/
noncomputable def W (Q : Type*) [Fintype Q] [DecidableEq Q] : Matrix (QBasis Q) (QBasis Q) ℂ :=
  tens (fun _ : Q => had)

lemma W_sq : W Q * W Q = 1 := by
  unfold W; rw [tens_mul]; simp only [had_sq]; exact tens_one

lemma W_conjTranspose : (W Q)ᴴ = W Q := by
  unfold W; rw [tens_conjTranspose]; congr 1; funext q
  ext a b; rw [Matrix.conjTranspose_apply, had_star, had_symm]

/-- `X ↔ Z` swap of letters. -/
def swL : Fin 4 → Fin 4 := ![0, 3, 2, 1]

lemma had_conj_letter (p : Fin 4) (hp : p ≠ 2) : had * pauli1 p * had = pauli1 (swL p) := by
  fin_cases p
  · show had * pauli1 0 * had = pauli1 0
    rw [p0, mul_one, had_sq]
  · exact had_X
  · exact absurd rfl hp
  · exact had_Z

lemma W_conj_pauli (P : Q → Fin 4) (hP : ∀ q, P q ≠ 2) :
    W Q * pauliString P * W Q = pauliString (fun q => swL (P q)) := by
  unfold W; rw [pauliString_eq_tens, tens_mul, tens_mul, pauliString_eq_tens]
  congr 1; funext q; exact had_conj_letter _ (hP q)

lemma ptranspose_W_conj (T : Finset Q) (M : Matrix (QBasis Q) (QBasis Q) ℂ) :
    ptranspose T (W Q * M * W Q) = W Q * ptranspose T M * W Q := by
  ext s t
  have key : ∀ a b : QBasis Q,
      W Q (fun q => if q ∈ T then t q else s q) a * W Q b (fun q => if q ∈ T then s q else t q) =
      W Q s (fun q => if q ∈ T then b q else a q) * W Q (fun q => if q ∈ T then a q else b q) t := by
    intro a b
    simp only [W, tens, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : q ∈ T
    · simp only [hq, if_true]; rw [had_symm (t q), had_symm (b q)]; ring
    · simp only [hq, if_false]
  have hinv : Function.Involutive (fun p : QBasis Q × QBasis Q =>
      ((fun q => if q ∈ T then p.2 q else p.1 q), (fun q => if q ∈ T then p.1 q else p.2 q))) := by
    intro p
    refine Prod.ext ?_ ?_ <;> funext q <;> by_cases hq : q ∈ T <;> simp [hq]
  simp only [ptranspose, Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type' (f := fun b a => W Q (fun q => if q ∈ T then t q else s q) a * M a b *
      W Q b (fun q => if q ∈ T then s q else t q)),
    ← Fintype.sum_prod_type' (f := fun b a => W Q s a *
      M (fun q => if q ∈ T then b q else a q) (fun q => if q ∈ T then a q else b q) * W Q b t)]
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun p => ?_
  simp only [Function.Involutive.coe_toPerm]
  have e1 : (fun q => if q ∈ T then (fun q => if q ∈ T then p.1 q else p.2 q) q else
      (fun q => if q ∈ T then p.2 q else p.1 q) q) = p.1 := by
    funext q; by_cases hq : q ∈ T <;> simp [hq]
  have e2 : (fun q => if q ∈ T then (fun q => if q ∈ T then p.2 q else p.1 q) q else
      (fun q => if q ∈ T then p.1 q else p.2 q) q) = p.2 := by
    funext q; by_cases hq : q ∈ T <;> simp [hq]
  rw [e1, e2]
  have := key p.2 p.1
  linear_combination M p.2 p.1 * this

end WConj

section Bip

/-- `ε(b) = (-1)^b`. -/
noncomputable def epsB (b : Fin 2) : ℝ := if b = 1 then -1 else 1

/-- Flip of the `L` bits. -/
def fL (d : ℕ) (x : QBasis (Fin (2 * d))) : QBasis (Fin (2 * d)) :=
  fun q => if q.val < d then x q + 1 else x q

/-- Diagonal coefficient `Σ_{i ∈ L} Z_i`. -/
noncomputable def DL (d : ℕ) (x : QBasis (Fin (2 * d))) : ℝ :=
  ∑ i : Fin (2 * d), if i.val < d then epsB (x i) else 0

/-- Off-diagonal coefficient `Σ_{j ∈ R} Z_j`. -/
noncomputable def cL (d : ℕ) (x : QBasis (Fin (2 * d))) : ℝ :=
  ∑ i : Fin (2 * d), if i.val < d then 0 else epsB (x i)

/-- The Hadamard-conjugated Hamiltonian. -/
noncomputable def bipHam' (d : ℕ) : Matrix (QBasis (Fin (2 * d))) (QBasis (Fin (2 * d))) ℂ :=
  ∑ i, pauliString (fun q => swL (canonicalString (bipGraph d) i q))

lemma bip_adj (d : ℕ) (i q : Fin (2 * d)) :
    (bipGraph d).Adj i q ↔ i ≠ q ∧ ((i.val < d ∧ d ≤ q.val) ∨ (q.val < d ∧ d ≤ i.val)) := by
  unfold bipGraph; rw [SimpleGraph.fromRel_adj]

lemma canon_L (d : ℕ) (i : Fin (2 * d)) (hi : i.val < d) :
    (fun q => swL (canonicalString (bipGraph d) i q)) = fun q => if q = i then 3 else 0 := by
  funext q
  unfold canonicalString
  by_cases hqi : q = i
  · simp [hqi, swL]
  · have : ¬ (q < i ∧ (bipGraph d).Adj i q) := by
      rintro ⟨hlt, hadj⟩
      rw [bip_adj] at hadj
      have : q.val < i.val := hlt
      obtain ⟨_, h | h⟩ := hadj <;> omega
    simp [hqi, this, swL]

lemma canon_R (d : ℕ) (i : Fin (2 * d)) (hi : d ≤ i.val) :
    (fun q => swL (canonicalString (bipGraph d) i q)) =
      fun q => if q = i then 3 else if q.val < d then 1 else 0 := by
  funext q
  unfold canonicalString
  by_cases hqi : q = i
  · simp [hqi, swL]
  · have hiff : (q < i ∧ (bipGraph d).Adj i q) ↔ q.val < d := by
      rw [bip_adj]
      constructor
      · rintro ⟨_, _, h | h⟩ <;> omega
      · intro h
        refine ⟨?_, Ne.symm hqi, Or.inr ⟨h, hi⟩⟩
        show q.val < i.val; omega
    by_cases hq : q.val < d
    · simp [hqi, hiff.mpr hq, hq, swL]
    · have : ¬ (q < i ∧ (bipGraph d).Adj i q) := fun h => hq (hiff.mp h)
      simp [hqi, this, hq, swL]

lemma bipHam'_rowM (d : ℕ) :
    bipHam' d = rowM (fL d) (fun x => ((DL d x : ℝ) : ℂ)) (fun x => ((cL d x : ℝ) : ℂ)) := by
  ext x y
  unfold bipHam'
  rw [Matrix.sum_apply]
  have hterm : ∀ i : Fin (2 * d),
      pauliString (fun q => swL (canonicalString (bipGraph d) i q)) x y =
      (if i.val < d then (if y = x then ((epsB (x i) : ℝ) : ℂ) else 0) else 0) +
      (if i.val < d then 0 else (if y = fL d x then ((epsB (x i) : ℝ) : ℂ) else 0)) := by
    intro i
    by_cases hi : i.val < d
    · rw [canon_L d i hi, pauliString_entry _ (fun q => by split_ifs <;> decide)]
      have hf : flipP (fun q : Fin (2 * d) => if q = i then (3 : Fin 4) else 0) x = x := by
        funext q; simp only [flipP]; split_ifs with h1 h2 <;> simp_all
      have hs : sgnP (fun q : Fin (2 * d) => if q = i then (3 : Fin 4) else 0) x =
          ((epsB (x i) : ℝ) : ℂ) := by
        unfold sgnP epsB
        rw [Finset.prod_eq_single i]
        · split_ifs <;> simp_all
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hf, hs]; simp [hi]
    · rw [canon_R d i (by omega), pauliString_entry _ (fun q => by split_ifs <;> decide)]
      have hf : flipP (fun q : Fin (2 * d) =>
          if q = i then (3 : Fin 4) else if q.val < d then 1 else 0) x = fL d x := by
        funext q; simp only [flipP, fL]
        by_cases hqi : q = i
        · subst hqi; simp [hi]
        · by_cases hq : q.val < d <;> simp [hqi, hq]
      have hs : sgnP (fun q : Fin (2 * d) =>
          if q = i then (3 : Fin 4) else if q.val < d then 1 else 0) x =
          ((epsB (x i) : ℝ) : ℂ) := by
        unfold sgnP epsB
        rw [Finset.prod_eq_single i]
        · split_ifs <;> simp_all
        · intro b _ hb; by_cases hb' : b.val < d <;> simp [hb, hb']
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hf, hs]; simp [hi]
  simp only [hterm, Finset.sum_add_distrib]
  have s1 : (∑ i : Fin (2 * d), if i.val < d then (if y = x then ((epsB (x i) : ℝ) : ℂ) else 0)
      else 0) = if y = x then ((DL d x : ℝ) : ℂ) else 0 := by
    by_cases h : y = x
    · simp only [h, if_true]; unfold DL; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    · simp [h]
  have s2 : (∑ i : Fin (2 * d), if i.val < d then 0 else
      (if y = fL d x then ((epsB (x i) : ℝ) : ℂ) else 0)) =
      if y = fL d x then ((cL d x : ℝ) : ℂ) else 0 := by
    by_cases h : y = fL d x
    · simp only [h, if_true]; unfold cL; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
    · simp [h]
  rw [s1, s2]; rfl

end Bip

section Numeric

lemma num_ineq : Real.cosh 2 * Real.sqrt 2 < Real.sinh (2 * Real.sqrt 2) := by
  have hs1 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 1.4143 := by
    rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he1 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 7.39 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hen2 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-2 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hc : Real.cosh 2 < 4.2 := by
    rw [Real.cosh_eq]; linarith
  have hlow : (15.37 : ℝ) ≤ Real.exp 2.8 := by
    have := Real.sum_le_exp_of_nonneg (x := 2.8) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hmono : Real.exp 2.8 ≤ Real.exp (2 * Real.sqrt 2) := Real.exp_le_exp.mpr (by linarith)
  have hneg : Real.exp (-(2 * Real.sqrt 2)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(2 * Real.sqrt 2) < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  have hsinh : (7.18 : ℝ) < Real.sinh (2 * Real.sqrt 2) := by
    rw [Real.sinh_eq]; linarith
  have hcpos : 0 < Real.cosh 2 := Real.cosh_pos 2
  nlinarith

lemma tau_pos (D c β : ℝ) (hβ : 0 ≤ β) :
    0 < Real.cosh (β * Real.sqrt (D ^ 2 + c ^ 2)) -
      D * Real.sinh (β * Real.sqrt (D ^ 2 + c ^ 2)) / Real.sqrt (D ^ 2 + c ^ 2) := by
  set l := Real.sqrt (D ^ 2 + c ^ 2) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  rcases hl0.eq_or_lt with h | h
  · rw [← h]; simp
  · have hsh : 0 ≤ Real.sinh (β * l) := Real.sinh_nonneg_iff.mpr (mul_nonneg hβ hl0)
    have hD : |D| ≤ l := by
      rw [hl]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg c])
    have h1 : D * Real.sinh (β * l) / l ≤ Real.sinh (β * l) := by
      rw [div_le_iff₀ h]
      have : D * Real.sinh (β * l) ≤ |D| * Real.sinh (β * l) :=
        mul_le_mul_of_nonneg_right (le_abs_self D) hsh
      nlinarith
    have h2 := Real.sinh_lt_cosh (β * l)
    linarith

end Numeric

section Block

lemma fL_fL (d : ℕ) (x : QBasis (Fin (2 * d))) : fL d (fL d x) = x := by
  funext q; simp only [fL]
  split_ifs
  · have key : ∀ a : Fin 2, a + 1 + 1 = a := by decide
    exact key (x q)
  · rfl

lemma fL_ne (d : ℕ) (hd : 1 ≤ d) (x : QBasis (Fin (2 * d))) : fL d x ≠ x := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp only [fL, show (0 : ℕ) < d by omega, if_true] at this
  have key : ∀ a : Fin 2, a + 1 ≠ a := by decide
  exact key _ this

lemma DL_fL (d : ℕ) (x : QBasis (Fin (2 * d))) : DL d (fL d x) = -DL d x := by
  simp only [DL, fL, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < d
  · simp only [hi, if_true]
    have key : ∀ a : Fin 2, epsB (a + 1) = -epsB a := by
      intro a; fin_cases a <;> norm_num [epsB]
    exact key (x i)
  · simp [hi]

lemma cL_fL (d : ℕ) (x : QBasis (Fin (2 * d))) : cL d (fL d x) = cL d x := by
  simp only [cL, fL]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < d <;> simp [hi]

variable (m : ℕ)

/-- Strings constant on the blocks `[0,m)`, `[m,2m)`, `[2m,4m)`. -/
def blockStr (u1 u2 u3 : Fin 2) : QBasis (Fin (2 * (m + m))) :=
  fun q => if q.val < m then u1 else if q.val < m + m then u2 else u3

lemma sum_three (g : ℕ → ℝ) :
    ∑ i : Fin (2 * (m + m)), g i.val = ∑ k ∈ Finset.range m, g k +
      ∑ k ∈ Finset.range m, g (m + k) + ∑ k ∈ Finset.range (m + m), g (m + m + k) := by
  rw [Fin.sum_univ_eq_sum_range g (2 * (m + m)), show 2 * (m + m) = m + m + (m + m) by ring,
    Finset.sum_range_add, Finset.sum_range_add]

lemma sum_range_const_of (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (h : ∀ k < n, f k = c) :
    ∑ k ∈ Finset.range n, f k = n * c := by
  rw [Finset.sum_congr rfl (fun k hk => h k (Finset.mem_range.mp hk)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

lemma DL_block (u1 u2 u3 : Fin 2) :
    DL (m + m) (blockStr m u1 u2 u3) = m * epsB u1 + m * epsB u2 := by
  have h := sum_three m (fun k => if k < m + m then
    epsB (if k < m then u1 else if k < m + m then u2 else u3) else 0)
  unfold DL blockStr
  rw [h, sum_range_const_of m _ (epsB u1) (fun k hk => by simp [show k < m + m by omega, hk]),
    sum_range_const_of m _ (epsB u2) (fun k hk => by
      simp [show m + k < m + m by omega, show ¬ (m + k < m) by omega]),
    sum_range_const_of (m + m) _ 0 (fun k hk => by simp [show ¬ (m + m + k < m + m) by omega])]
  ring

lemma cL_block (u1 u2 u3 : Fin 2) :
    cL (m + m) (blockStr m u1 u2 u3) = (m + m) * epsB u3 := by
  have h := sum_three m (fun k => if k < m + m then 0 else
    epsB (if k < m then u1 else if k < m + m then u2 else u3))
  unfold cL blockStr
  rw [h, sum_range_const_of m _ 0 (fun k hk => by simp [show k < m + m by omega]),
    sum_range_const_of m _ 0 (fun k hk => by simp [show m + k < m + m by omega]),
    sum_range_const_of (m + m) _ (epsB u3) (fun k hk => by
      simp [show ¬ (m + m + k < m + m) by omega, show ¬ (m + m + k < m) by omega])]
  push_cast; ring

lemma fL_block (u1 u2 u3 : Fin 2) :
    fL (m + m) (blockStr m u1 u2 u3) = blockStr m (u1 + 1) (u2 + 1) u3 := by
  funext q; simp only [fL, blockStr]
  split_ifs <;> first | rfl | omega

lemma mix_block (u1 u2 u3 v1 v2 v3 : Fin 2) :
    (fun q => if q ∈ bipL1 (m + m) then blockStr m u1 u2 u3 q else blockStr m v1 v2 v3 q) =
      blockStr m u1 v2 v3 := by
  funext q
  simp only [blockStr, bipL1, Finset.mem_filter, Finset.mem_univ, true_and,
    show (m + m) / 2 = m by omega]
  split_ifs <;> first | rfl | omega

lemma block_ne1 (hm : 1 ≤ m) (u1 u2 u3 v1 v2 v3 : Fin 2) (h : u1 ≠ v1) :
    blockStr m u1 u2 u3 ≠ blockStr m v1 v2 v3 := by
  intro he
  have := congrFun he ⟨0, by omega⟩
  simp only [blockStr, show (0 : ℕ) < m by omega, if_true] at this
  exact h this

end Block

section NPT

open scoped ComplexOrder

lemma bipHam_conj (d : ℕ) : bipHam d = W (Fin (2 * d)) * bipHam' d * W (Fin (2 * d)) := by
  have h1 : bipHam' d = W _ * bipHam d * W _ := by
    unfold bipHam' bipHam
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W_conj_pauli]
    intro q; unfold canonicalString; split_ifs <;> decide
  rw [h1]
  simp only [mul_assoc, W_sq, mul_one]
  rw [← mul_assoc, W_sq, one_mul]

lemma exp_bip (d : ℕ) (β : ℝ) :
    NormedSpace.exp (-(β : ℂ) • bipHam d) =
      W _ * NormedSpace.exp (-(β : ℂ) • bipHam' d) * W (Fin (2 * d)) := by
  have hu : IsUnit (W (Fin (2 * d))) := ⟨⟨W _, W _, W_sq, W_sq⟩, rfl⟩
  have hinv : (W (Fin (2 * d)))⁻¹ = W _ := Matrix.inv_eq_right_inv W_sq
  have : -(β : ℂ) • bipHam d = W _ * (-(β : ℂ) • bipHam' d) * (W (Fin (2 * d)))⁻¹ := by
    rw [hinv, bipHam_conj d, Matrix.mul_smul, Matrix.smul_mul]
  rw [this, Matrix.exp_conj _ _ hu, hinv]

lemma bipExp' (d : ℕ) (hd : 1 ≤ d) (β : ℝ) :
    NormedSpace.exp (-(β : ℂ) • bipHam' d) =
      rowM (fL d) (fun x => ((Real.cosh (β * Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) -
          DL d x * Real.sinh (β * Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) /
            Real.sqrt (DL d x ^ 2 + cL d x ^ 2) : ℝ) : ℂ))
        (fun x => ((-(cL d x * Real.sinh (β * Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) /
          Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) : ℝ) : ℂ)) :=
  exp_gform (bipHam' d) (DL d) (cL d) (fL d) (fL_fL d) (fL_ne d hd) (DL_fL d) (cL_fL d)
    (bipHam'_rowM d) β

lemma bip_trace (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ τ : ℝ, 0 < τ ∧ (NormedSpace.exp (-(β : ℂ) • bipHam d)).trace = (τ : ℂ) := by
  rw [exp_bip, Matrix.trace_mul_comm, ← mul_assoc, W_sq, one_mul, bipExp' d hd β]
  refine ⟨∑ x, (Real.cosh (β * Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) -
    DL d x * Real.sinh (β * Real.sqrt (DL d x ^ 2 + cL d x ^ 2)) /
      Real.sqrt (DL d x ^ 2 + cL d x ^ 2)), ?_, ?_⟩
  · exact Finset.sum_pos (fun x _ => tau_pos _ _ _ hβ) Finset.univ_nonempty
  · rw [Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [rowM, if_true, if_neg (Ne.symm (fL_ne d hd x)), add_zero]

lemma quad_two {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (a b : κ)
    (hab : a ≠ b) :
    star (fun z => if z = a ∨ z = b then (1 : ℂ) else 0) ⬝ᵥ
      (M *ᵥ (fun z => if z = a ∨ z = b then (1 : ℂ) else 0)) = M a a + M a b + M b a + M b b := by
  have hv : (fun z => if z = a ∨ z = b then (1 : ℂ) else 0) =
      fun z => (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
    funext z
    by_cases h1 : z = a
    · subst h1; simp [hab]
    · by_cases h2 : z = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hv]
  have hs : ∀ z c : κ, star (if z = c then (1 : ℂ) else 0) = if z = c then 1 else 0 := by
    intro z c; split_ifs <;> simp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_add, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_mul]
  simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

end NPT

section NPTMain

open scoped ComplexOrder

lemma bip_npt (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    IsNPT (bipL1 d) (gibbsState (2 / d) (bipHam d)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hd1 : 1 ≤ m + m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set β : ℝ := 2 / ((m + m : ℕ) : ℝ) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβd : β * ((m : ℝ) + m) = 2 := by rw [hβ]; push_cast; (try field_simp)
  obtain ⟨τ, hτ, htr⟩ := bip_trace (m + m) hd1 β hβ0
  have hEW := exp_bip (m + m) β
  have hE'r := bipExp' (m + m) hd1 β
  set E := NormedSpace.exp (-(β : ℂ) • bipHam (m + m)) with hEdef
  set E' := NormedSpace.exp (-(β : ℂ) • bipHam' (m + m)) with hE'def
  intro hpsd
  have hρ : ptranspose (bipL1 (m + m)) (gibbsState β (bipHam (m + m))) =
      ((τ : ℂ))⁻¹ • ptranspose (bipL1 (m + m)) E := by
    unfold gibbsState; rw [← hEdef, htr]; ext s t; rfl
  have h1 : (ptranspose (bipL1 (m + m)) E).PosSemidef := by
    have : ptranspose (bipL1 (m + m)) E =
        (τ : ℂ) • ptranspose (bipL1 (m + m)) (gibbsState β (bipHam (m + m))) := by
      rw [hρ, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hτ.ne'), one_smul]
    rw [this]
    exact hpsd.smul (Complex.zero_le_real.mpr hτ.le)
  have h2 : (ptranspose (bipL1 (m + m)) E').PosSemidef := by
    have : ptranspose (bipL1 (m + m)) E' =
        W _ * ptranspose (bipL1 (m + m)) E * (W (Fin (2 * (m + m))))ᴴ := by
      rw [W_conjTranspose, hEW, ptranspose_W_conj]
      simp only [← mul_assoc, W_sq, one_mul]
      rw [mul_assoc, W_sq, mul_one]
    rw [this]
    exact h1.mul_mul_conjTranspose_same _
  have hab : blockStr m 1 0 0 ≠ blockStr m 0 1 0 := block_ne1 m hm _ _ _ _ _ _ (by decide)
  have hq := h2.dotProduct_mulVec_nonneg
    (fun z => if z = blockStr m 1 0 0 ∨ z = blockStr m 0 1 0 then (1 : ℂ) else 0)
  rw [quad_two _ _ _ hab] at hq
  have hPT : ∀ s t, ptranspose (bipL1 (m + m)) E' s t =
      E' (fun q => if q ∈ bipL1 (m + m) then t q else s q)
        (fun q => if q ∈ bipL1 (m + m) then s q else t q) := fun s t => rfl
  rw [hPT, hPT, hPT, hPT, mix_block, mix_block, mix_block, mix_block] at hq
  -- block values
  have hD100 : DL (m + m) (blockStr m 1 0 0) = 0 := by rw [DL_block]; simp [epsB]
  have hC100 : cL (m + m) (blockStr m 1 0 0) = m + m := by rw [cL_block]; simp [epsB]
  have hD010 : DL (m + m) (blockStr m 0 1 0) = 0 := by rw [DL_block]; simp [epsB]
  have hC010 : cL (m + m) (blockStr m 0 1 0) = m + m := by rw [cL_block]; simp [epsB]
  have hD000 : DL (m + m) (blockStr m 0 0 0) = m + m := by rw [DL_block]; simp [epsB]
  have hC000 : cL (m + m) (blockStr m 0 0 0) = m + m := by rw [cL_block]; simp [epsB]
  have hD110 : DL (m + m) (blockStr m 1 1 0) = -(m + m) := by rw [DL_block]; simp [epsB]; try ring
  have hC110 : cL (m + m) (blockStr m 1 1 0) = m + m := by rw [cL_block]; simp [epsB]
  have hsqA : Real.sqrt ((0 : ℝ) ^ 2 + ((m : ℝ) + m) ^ 2) = (m : ℝ) + m := by
    rw [show (0 : ℝ) ^ 2 + ((m : ℝ) + m) ^ 2 = ((m : ℝ) + m) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hsqB : Real.sqrt (((m : ℝ) + m) ^ 2 + ((m : ℝ) + m) ^ 2) = Real.sqrt 2 * ((m : ℝ) + m) := by
    rw [show ((m : ℝ) + m) ^ 2 + ((m : ℝ) + m) ^ 2 = 2 * ((m : ℝ) + m) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hsqC : Real.sqrt ((-((m : ℝ) + m)) ^ 2 + ((m : ℝ) + m) ^ 2) =
      Real.sqrt 2 * ((m : ℝ) + m) := by
    rw [neg_sq, hsqB]
  have hβ2 : β * (Real.sqrt 2 * ((m : ℝ) + m)) = 2 * Real.sqrt 2 := by
    rw [show β * (Real.sqrt 2 * ((m : ℝ) + m)) = Real.sqrt 2 * (β * ((m : ℝ) + m)) by ring, hβd]
    ring
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hmm : (0 : ℝ) < (m : ℝ) + m := by positivity
  have hfl100 : fL (m + m) (blockStr m 1 0 0) ≠ blockStr m 1 0 0 := fL_ne _ hd1 _
  have hfl010 : fL (m + m) (blockStr m 0 1 0) ≠ blockStr m 0 1 0 := fL_ne _ hd1 _
  have hfz0 : fL (m + m) (blockStr m 0 0 0) = blockStr m 1 1 0 := by rw [fL_block]; rfl
  have hfzL : fL (m + m) (blockStr m 1 1 0) = blockStr m 0 0 0 := by rw [fL_block]; rfl
  have hz : blockStr m 1 1 0 ≠ blockStr m 0 0 0 := block_ne1 m hm _ _ _ _ _ _ (by decide)
  have haa : E' (blockStr m 1 0 0) (blockStr m 1 0 0) = ((Real.cosh 2 : ℝ) : ℂ) := by
    rw [hE'r]; simp only [rowM, if_true, if_neg (Ne.symm hfl100), add_zero]
    rw [hD100, hC100, hsqA, hβd]
    simp
  have hbb : E' (blockStr m 0 1 0) (blockStr m 0 1 0) = ((Real.cosh 2 : ℝ) : ℂ) := by
    rw [hE'r]; simp only [rowM, if_true, if_neg (Ne.symm hfl010), add_zero]
    rw [hD010, hC010, hsqA, hβd]
    simp
  have hzz : E' (blockStr m 0 0 0) (blockStr m 1 1 0) =
      ((-(Real.sinh (2 * Real.sqrt 2) / Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hE'r]; simp only [rowM]
    rw [if_neg hz, zero_add, hfz0, if_pos rfl, hD000, hC000, hsqB, hβ2]
    congr 1
    field_simp
  have hzz' : E' (blockStr m 1 1 0) (blockStr m 0 0 0) =
      ((-(Real.sinh (2 * Real.sqrt 2) / Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hE'r]; simp only [rowM]
    rw [if_neg (Ne.symm hz), zero_add, hfzL, if_pos rfl, hD110, hC110, hsqC, hβ2]
    congr 1
    field_simp
  rw [haa, hbb, hzz, hzz'] at hq
  have hq' : (0 : ℂ) ≤ ((2 * Real.cosh 2 - 2 * (Real.sinh (2 * Real.sqrt 2) / Real.sqrt 2) : ℝ) : ℂ) := by
    convert hq using 1; push_cast; ring
  have hq'' := Complex.zero_le_real.mp hq'
  have hnum := num_ineq
  have : Real.cosh 2 < Real.sinh (2 * Real.sqrt 2) / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsq2]; exact hnum
  linarith

end NPTMain

end P2MEq6265

open P2MEq6265

/-- **Canonical `K_{d,d}` example** (arXiv:2610.03697v1, Eqs. (62)–(65), p. 19). For every even
`d ≥ 2`, the Gibbs state at `β = 2/d` of the canonical realization of the complete bipartite
anticommutation graph `K_{d,d}` (all `L` vertices before all `R` vertices, unit couplings) is NPT
across `L_1 | (L_2 ∪ R)`, where `L_1` is the first `d/2` qubits of `L`. Moreover, for every
`β ≥ 0`, the partial transpose on the first `d/2` qubits of the unnormalized Gibbs operator
`e^{−βG_d}` of the conditional Hamiltonian `G_d = Σ_i Z_i + d X_1⋯X_d` (Eq. (63)) contains the block
`[[cosh(βd), −sinh(√2βd)/√2], [−sinh(√2βd)/√2, cosh(βd)]]` on the strings `1^{d/2}0^{d/2}` and
`0^{d/2}1^{d/2}` (Eq. (64)), and has the eigenvalue `cosh(βd) − sinh(√2βd)/√2` (Eq. (65)). -/
theorem solution (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    IsNPT (bipL1 d) (gibbsState (2 / d) (bipHam d)) ∧
    ∀ β : ℝ, 0 ≤ β →
      let M := ptranspose (condL1 d) (NormedSpace.exp (-(β : ℂ) • condHam d))
      M (condStr d true) (condStr d true) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d false) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d true) (condStr d false) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d true) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      (∀ x y, (x = condStr d true ∨ x = condStr d false) → y ≠ condStr d true →
        y ≠ condStr d false → M x y = 0 ∧ M y x = 0) ∧
      Module.End.HasEigenvalue (Matrix.toLin' M)
        (((Real.cosh (β * d) - Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2 : ℝ)) : ℂ) :=
  ⟨bip_npt d hd heven, cond_part d hd heven⟩
