-- Prove2me | solution 1 for CliffordCert.Optimal.UB.pauli_frame_clifford
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:58:02.942192+00:00
-- url     : https://prove2.me/submissions/5642137d-f815-4b87-b0e9-9ecae66cfc1e

import Theorems.hex_41.hex_96.Thm_CliffordCert_Optimal_UB_pauli_mul
import Theorems.hex_1e.hex_ee.Thm_CliffordCert_Optimal_pauli_coordinates
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
namespace PFAux
variable {n : ℕ}
lemma comm_symm (v w : Label n) : commutation v w = commutation w v := by
  unfold commutation
  exact Finset.sum_congr rfl fun j _ => by ring
lemma comm_sum (v : Label n) {ι : Type} (S : Finset ι) (w : ι → Label n) :
    commutation v (∑ j ∈ S, w j) = ∑ j ∈ S, commutation v (w j) := by
  unfold commutation
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
lemma comm_zero (v : Label n) : commutation v 0 = 0 := by
  simp [commutation]
lemma pauli_commute (hn : 1 ≤ n) (v w : Label n) (h : commutation v w = 0) :
    Commute (pauli v) (pauli w) := by
  have := (pauli_coordinates n hn).2.1 v w
  rw [h] at this
  have h0 : (0 : ZMod 2).val = 0 := rfl
  rw [h0] at this
  simp only [pow_zero, one_smul] at this
  exact this
lemma pauli_anti (hn : 1 ≤ n) (v w : Label n) (h : commutation v w = 1) :
    pauli v * pauli w = -(pauli w * pauli v) := by
  have := (pauli_coordinates n hn).2.1 v w
  rw [h] at this
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1] at this
  simpa using this
lemma pauli_sq (hn : 1 ≤ n) (v : Label n) : pauli v * pauli v = 1 :=
  ((pauli_coordinates n hn).1 v).2
lemma pauli_herm (hn : 1 ≤ n) (v : Label n) : (pauli v)ᴴ = pauli v :=
  ((pauli_coordinates n hn).1 v).1
lemma trace_pauli (hn : 1 ≤ n) (v : Label n) (hv : v ≠ 0) : Matrix.trace (pauli v) = 0 := by
  have := (pauli_coordinates n hn).2.2.1 v 0
  rw [(UB.pauli_mul v v).1, mul_one] at this
  simpa [hv] using this
lemma pw {ι : Type} {M : Type} [Monoid M] (g : ι → M) (hg : ∀ i j, Commute (g i) (g j))
    (S : Finset ι) : (S : Set ι).Pairwise (Function.onFun Commute g) := fun i _ j _ _ => hg i j
def prodS {ι : Type} {M : Type} [Monoid M] (g : ι → M) (hg : ∀ i j, Commute (g i) (g j))
    (S : Finset ι) : M :=
  S.noncommProd g (pw g hg S)
lemma prodS_empty {ι : Type} {M : Type} [Monoid M] (g : ι → M) (hg : ∀ i j, Commute (g i) (g j)) :
    prodS g hg ∅ = 1 := by unfold prodS; exact Finset.noncommProd_empty _ _
lemma prodS_insert {ι : Type} [DecidableEq ι] {M : Type} [Monoid M] (g : ι → M)
    (hg : ∀ i j, Commute (g i) (g j)) (S : Finset ι) (i : ι) (hi : i ∉ S) :
    prodS g hg (insert i S) = g i * prodS g hg S := by
  unfold prodS
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
lemma prodS_commute_through {ι : Type} [DecidableEq ι] {R : Type} [Ring R] [Algebra ℂ R]
    (g : ι → R) (hg : ∀ i j, Commute (g i) (g j)) (X : R) (c : ι → ℂ)
    (hc : ∀ i, X * g i = c i • (g i * X)) (S : Finset ι) :
    X * prodS g hg S = (∏ i ∈ S, c i) • (prodS g hg S * X) := by
  induction S using Finset.induction_on with
  | empty => simp [prodS_empty]
  | insert i S hi ih =>
    rw [prodS_insert _ _ _ _ hi, Finset.prod_insert hi, ← mul_assoc, hc, smul_mul_assoc,
      mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc, mul_comm (c i)]
lemma prodS_one_add {ι : Type} [DecidableEq ι] {R : Type} [Ring R] (g : ι → R)
    (hg : ∀ i j, Commute (g i) (g j)) (h1 : ∀ i j, Commute (1 + g i) (1 + g j))
    (S : Finset ι) :
    prodS (fun j => 1 + g j) h1 S = ∑ T ∈ S.powerset, prodS g hg T := by
  induction S using Finset.induction_on with
  | empty => simp [prodS_empty]
  | insert i S hi ih =>
    rw [prodS_insert _ _ _ _ hi, ih, Finset.sum_powerset_insert hi, add_mul, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [prodS_insert _ _ _ _ (fun h => hi (Finset.mem_powerset.mp hT h))]
lemma prodS_unitary {ι : Type} [DecidableEq ι] {m : Type} [Fintype m] [DecidableEq m]
    (g : ι → Matrix m m ℂ) (hg : ∀ i j, Commute (g i) (g j)) (hh : ∀ i, (g i)ᴴ = g i)
    (hs : ∀ i, g i * g i = 1) (S : Finset ι) :
    (prodS g hg S)ᴴ * prodS g hg S = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [prodS_empty]
  | insert i S hi ih =>
    rw [prodS_insert _ _ _ _ hi, Matrix.conjTranspose_mul, hh]
    calc (prodS g hg S)ᴴ * g i * (g i * prodS g hg S)
        = (prodS g hg S)ᴴ * (g i * g i) * prodS g hg S := by simp only [mul_assoc]
      _ = 1 := by rw [hs, mul_one, ih]
lemma zero_bits (k : Fin n) :
    (⟨((0 : Fin n → ZMod 2) k).val, ZMod.val_lt _⟩ : Fin 2) = 0 := rfl
lemma pauliZ_entry (j : Fin n) (x y : Bits n) :
    pauli ((0, Pi.single j 1) : Label n) x y =
      if x = y then (if y j = 1 then -1 else 1) else 0 := by
  simp only [pauli, ShallowShadows.ShadowNorm.pauli, labelBits, Matrix.of_apply, zero_bits,
    add_zero, Pi.zero_apply, ZMod.val_zero, zero_mul, pow_zero, one_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Finset.prod_eq_single j]
    · have : (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) j = 1 := by simp
      have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
      simp only [this, h1, if_true, one_mul]
      generalize x j = t
      fin_cases t <;> simp
    · intro k _ hk
      simp [hk]
    · simp
  · rw [if_neg hxy]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]
lemma single_bits (i k : Fin n) :
    (⟨((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) k).val,
      ZMod.val_lt _⟩ : Fin 2) = (Pi.single i (1 : Fin 2) : Bits n) k := by
  by_cases h : k = i
  · subst h; simp; try rfl
  · simp [h]; try rfl
lemma pauliX_entry (i : Fin n) (x y : Bits n) :
    pauli ((Pi.single i 1, 0) : Label n) x y =
      if x = y + Pi.single i 1 then 1 else 0 := by
  simp only [pauli, ShallowShadows.ShadowNorm.pauli, labelBits, Matrix.of_apply, single_bits]
  simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, pow_zero, zero_mul, one_mul]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
  congr 1
  apply propext
  rw [funext_iff]
  simp
lemma label_ne_zero (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (T : Finset (Fin n)) (hT : T.Nonempty) : (∑ j ∈ T, f j) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := hT
  have h1 := comm_sum (e i) T f
  rw [h0, comm_zero] at h1
  simp only [hef] at h1
  rw [Finset.sum_ite_eq] at h1
  simp [hi] at h1
lemma exists_fixed_vector (hn : 1 ≤ n) (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (hff : ∀ i j, commutation (f i) (f j) = 0) :
    ∃ ψ₀ : Bits n → ℂ, star ψ₀ ⬝ᵥ ψ₀ = 1 ∧ ∀ j, pauli (f j) *ᵥ ψ₀ = ψ₀ := by
  set B : Fin n → Mat (Bits n) := fun j => pauli (f j) with hBdef
  have hB : ∀ i j, Commute (B i) (B j) := fun i j => pauli_commute hn _ _ (hff i j)
  have h1B : ∀ i j, Commute (1 + B i) (1 + B j) := fun i j =>
    (Commute.one_left (1 + B j)).add_left ((Commute.one_right (B i)).add_right (hB i j))
  set PP := prodS (fun j => 1 + B j) h1B Finset.univ with hPP
  have hlab : ∀ T : Finset (Fin n), ∃ c : ℂ, prodS B hB T = c • pauli (∑ j ∈ T, f j) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp [prodS_empty, (UB.pauli_mul (0 : Label n) 0).1]⟩
    | insert i T hi ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', -, hc'⟩ := (UB.pauli_mul (f i) (∑ j ∈ T, f j)).2
      refine ⟨c * c', ?_⟩
      rw [prodS_insert _ _ _ _ hi, hc, Finset.sum_insert hi, mul_smul_comm]
      simp only [hBdef]
      rw [hc', smul_smul]
  have htr : Matrix.trace PP = (2 : ℂ) ^ n := by
    rw [hPP, prodS_one_add B hB h1B, Matrix.trace_sum, Finset.sum_eq_single ∅]
    · simp [prodS_empty, Matrix.trace_one, Fintype.card_fun]
    · intro T _ hT
      obtain ⟨c, hc⟩ := hlab T
      rw [hc, Matrix.trace_smul,
        trace_pauli hn _ (label_ne_zero e f hef T (Finset.nonempty_iff_ne_empty.mpr hT)),
        smul_zero]
    · simp
  have hfix : ∀ j, B j * PP = PP := by
    intro j
    have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
    rw [hPP, ← Finset.insert_erase (Finset.mem_univ j), prodS_insert _ _ _ _ hj, ← mul_assoc,
      mul_add, mul_one, pauli_sq hn, add_comm]
  have hne : PP ≠ 0 := by
    intro h; rw [h, Matrix.trace_zero] at htr
    exact (pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0)) htr.symm
  obtain ⟨a, c, hac⟩ : ∃ a c, PP a c ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hne (Matrix.ext hcon)
  set w : Bits n → ℂ := fun a => PP a c with hw
  have hwfix : ∀ j, B j *ᵥ w = w := by
    intro j; funext b
    have := congrFun (congrFun (hfix j) b) c
    rw [Matrix.mul_apply] at this
    simpa [Matrix.mulVec, dotProduct, hw] using this
  have hw0 : w ≠ 0 := fun h => hac (by simpa [hw] using congrFun h a)
  have hpos : 0 < star w ⬝ᵥ w :=
    lt_of_le_of_ne (dotProduct_star_self_nonneg w)
      (fun h => hw0 (dotProduct_star_self_eq_zero.mp h.symm))
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  set k := (star w ⬝ᵥ w).re with hk
  have hkc : star w ⬝ᵥ w = (k : ℂ) := Complex.ext (by simp [hk]) (by simp [him])
  refine ⟨((Real.sqrt k)⁻¹ : ℂ) • w, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hkc, smul_smul]
    have hs : star ((Real.sqrt k)⁻¹ : ℂ) = ((Real.sqrt k)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
    rw [hs, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← sq, inv_pow, Real.sq_sqrt hre.le, inv_mul_cancel₀ hre.ne', Complex.ofReal_one]
  · intro j
    rw [Matrix.mulVec_smul, hwfix]
lemma inner_mulVec {m : Type} [Fintype m] (M N : Matrix m m ℂ) (v w : m → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (N *ᵥ w) = star v ⬝ᵥ ((Mᴴ * N) *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
lemma main_pos (hn : 1 ≤ n) (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (hee : ∀ i j, commutation (e i) (e j) = 0)
    (hff : ∀ i j, commutation (f i) (f j) = 0) :
    ∃ U : Mat (Bits n), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i, (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (e i) * Uᴴ = s • pauli ((Pi.single i 1, 0) : Label n)) ∧
           (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (f i) * Uᴴ = s • pauli ((0, Pi.single i 1) : Label n)) := by
  obtain ⟨ψ₀, hψ₀n, hψ₀f⟩ := exists_fixed_vector hn e f hef hff
  set A : Fin n → Mat (Bits n) := fun i => pauli (e i) with hAdef
  have hA : ∀ i j, Commute (A i) (A j) := fun i j => pauli_commute hn _ _ (hee i j)
  set Ax : Bits n → Mat (Bits n) :=
    fun x => prodS A hA (Finset.univ.filter (fun i => x i = 1)) with hAx
  set ψ : Bits n → Bits n → ℂ := fun x => Ax x *ᵥ ψ₀ with hψ
  set sg : Bits n → Fin n → ℂ := fun x j => if x j = 1 then -1 else 1 with hsg
  have hBA : ∀ j x, pauli (f j) * Ax x = sg x j • (Ax x * pauli (f j)) := by
    intro j x
    have := prodS_commute_through A hA (pauli (f j)) (fun i => if i = j then -1 else 1)
      (by
        intro i
        by_cases hij : i = j
        · subst hij
          have hc : commutation (f i) (e i) = 1 := by rw [comm_symm, hef]; simp
          rw [if_pos rfl, pauli_anti hn _ _ hc, neg_one_smul]
        · have hc : commutation (f j) (e i) = 0 := by rw [comm_symm, hef]; simp [hij]
          rw [if_neg hij, one_smul]
          exact (pauli_commute hn _ _ hc).eq)
      (Finset.univ.filter (fun i => x i = 1))
    rw [Finset.prod_ite_eq'] at this
    simpa [hsg, hAx] using this
  have hBψ : ∀ j x, pauli (f j) *ᵥ ψ x = sg x j • ψ x := by
    intro j x
    simp only [hψ]
    rw [Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hψ₀f]
  have hAu : ∀ x, (Ax x)ᴴ * Ax x = 1 := fun x =>
    prodS_unitary A hA (fun i => pauli_herm hn _) (fun i => pauli_sq hn _) _
  have hAstep : ∀ i y, A i * Ax y = Ax (y + Pi.single i 1) := by
    intro i y
    have key : ∀ k, (y + Pi.single i 1 : Bits n) k = if k = i then y i + 1 else y k := by
      intro k; by_cases h : k = i
      · subst h; simp
      · simp [h]
    by_cases hy : y i = 1
    · have hS : Finset.univ.filter (fun k => y k = 1) =
          insert i (Finset.univ.filter (fun k => (y + Pi.single i 1 : Bits n) k = 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, key]
        by_cases h : k = i
        · subst h; simp [hy]; try decide
        · simp [h]
      have hi : i ∉ Finset.univ.filter (fun k => (y + Pi.single i 1 : Bits n) k = 1) := by
        simp [key, hy]; try decide
      simp only [hAx]
      rw [hS, prodS_insert _ _ _ _ hi, ← mul_assoc, pauli_sq hn, one_mul]
    · have hS : Finset.univ.filter (fun k => (y + Pi.single i 1 : Bits n) k = 1) =
          insert i (Finset.univ.filter (fun k => y k = 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, key]
        by_cases h : k = i
        · subst h; simp only [if_true, true_or, iff_true]
          generalize y k = t at hy ⊢; fin_cases t
          · decide
          · exact absurd rfl hy
        · simp [h]
      have hi : i ∉ Finset.univ.filter (fun k => y k = 1) := by simp [hy]
      simp only [hAx]
      rw [hS, prodS_insert _ _ _ _ hi]
  have hsg_star : ∀ x j, star (sg x j) = sg x j := by
    intro x j; simp only [hsg]; split_ifs <;> simp
  have hor : ∀ x y, star (ψ x) ⬝ᵥ ψ y = if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      simp only [hψ]
      have := inner_mulVec (Ax x) (Ax x) ψ₀ ψ₀
      rw [hAu, Matrix.one_mulVec] at this
      rw [this, hψ₀n]
    · rw [if_neg hxy]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      have h1 : star (ψ x) ⬝ᵥ (pauli (f j) *ᵥ ψ y) = sg y j * (star (ψ x) ⬝ᵥ ψ y) := by
        rw [hBψ, dotProduct_smul, smul_eq_mul]
      have h2 : star (ψ x) ⬝ᵥ (pauli (f j) *ᵥ ψ y) = sg x j * (star (ψ x) ⬝ᵥ ψ y) := by
        have := inner_mulVec (pauli (f j)) 1 (ψ x) (ψ y)
        rw [Matrix.one_mulVec, Matrix.mul_one, pauli_herm hn] at this
        rw [← this, hBψ, star_smul, smul_dotProduct, hsg_star, smul_eq_mul]
      have hne : sg x j ≠ sg y j := by
        simp only [hsg]
        generalize x j = a at hj ⊢; generalize y j = b at hj ⊢
        fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
      have := h1.symm.trans h2
      have h3 : (sg y j - sg x j) * (star (ψ x) ⬝ᵥ ψ y) = 0 := by rw [sub_mul, this, sub_self]
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd (sub_eq_zero.mp h).symm hne
      · exact h
  set V : Mat (Bits n) := Matrix.of fun a x => ψ x a with hV
  have hVV : Vᴴ * V = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, ← hor x y]
    simp [hV, dotProduct]
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hVV
  have hconj : ∀ (M : Mat (Bits n)) x y, (Vᴴ * M * V) x y = star (ψ x) ⬝ᵥ (M *ᵥ ψ y) := by
    intro M x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨Vᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hVV,
    by rw [Matrix.conjTranspose_conjTranspose]; exact hVV', fun i => ⟨⟨1, Or.inl rfl, ?_⟩,
      ⟨1, Or.inl rfl, ?_⟩⟩⟩
  · rw [Matrix.conjTranspose_conjTranspose, one_smul]
    ext x y
    rw [hconj, pauliX_entry, ← hor x (y + Pi.single i 1)]
    simp only [hψ]
    rw [Matrix.mulVec_mulVec, hAstep]
  · rw [Matrix.conjTranspose_conjTranspose, one_smul]
    ext x y
    rw [hconj, pauliZ_entry, hBψ, dotProduct_smul, hor, smul_eq_mul]
    split_ifs <;> simp_all [hsg]
end PFAux
theorem solution {n : ℕ} (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (hee : ∀ i j, commutation (e i) (e j) = 0)
    (hff : ∀ i j, commutation (f i) (f j) = 0) :
    ∃ U : Mat (Bits n), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i, (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (e i) * Uᴴ = s • pauli ((Pi.single i 1, 0) : Label n)) ∧
           (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (f i) * Uᴴ = s • pauli ((0, Pi.single i 1) : Label n)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ⟨1, by simp, by simp, fun i => i.elim0⟩
  · exact PFAux.main_pos hpos e f hef hee hff
