-- Prove2me | solution 1 for IncompatRoI.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:51:51.397676+00:00
-- url     : https://prove2.me/submissions/c3bf66e6-fd61-42d7-a207-ea6b5a02be94

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Theorems.hex_a7.hex_52.Thm_IncompatRoI_proposition_6
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle

open scoped Matrix ComplexOrder MatrixOrder Kronecker

open IncompatRoI

set_option linter.unusedSectionVars false

namespace T1W

section CPkit
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- conjugation `ρ ↦ W ρ W†` -/
noncomputable def conjMap (W : Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := W * ρ * Wᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

lemma conjMap_apply (W : Matrix B A ℂ) (ρ : Matrix A A ℂ) : conjMap W ρ = W * ρ * Wᴴ := rfl

lemma star_ite' (p : Prop) [Decidable p] (a : ℂ) :
    star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

lemma ampliate_conj (R : Type) [Fintype R] [DecidableEq R] (W : Matrix B A ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (conjMap W) X = (W ⊗ₖ (1 : Matrix R R ℂ)) * X * (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [ampliate, conjMap_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, star_ite', star_one, star_zero, Finset.sum_mul]

lemma isCP_conj (W : Matrix B A ℂ) : IsCP (conjMap W) := by
  intro k X hX
  rw [ampliate_conj]
  exact hX.mul_mul_conjTranspose_same _

lemma ampliate_comp (R : Type) (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ.comp Ψ) X = ampliate R Φ (ampliate R Ψ X) := by
  ext p q
  simp only [ampliate, Matrix.of_apply, LinearMap.coe_comp, Function.comp_apply]
  congr 2

lemma isCP_comp (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (Φ.comp Ψ) := by
  intro k X hX
  rw [ampliate_comp]
  exact hΦ k _ (hΨ k X hX)

lemma ampliate_add (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ + Ψ) X = ampliate R Φ X + ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma ampliate_smul (R : Type) (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (c • Φ) X = c • ampliate R Φ X := by
  ext p q; simp [ampliate]

lemma ampliate_sub (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ - Ψ) X = ampliate R Φ X - ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma isCP_add (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) (hΨ : IsCP Ψ) :
    IsCP (Φ + Ψ) := by
  intro k X hX
  rw [ampliate_add]
  exact (hΦ k X hX).add (hΨ k X hX)

lemma isCP_smul (c : ℝ) (hc : 0 ≤ c) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) :
    IsCP ((c : ℂ) • Φ) := by
  intro k X hX
  rw [ampliate_smul]
  exact (hΦ k X hX).smul (by exact_mod_cast hc)

lemma isCP_zero : IsCP (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  intro k X hX
  have : ampliate (Fin k) (⇑(0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) X = 0 := by
    ext p q; simp [ampliate]
  rw [this]; exact Matrix.PosSemidef.zero

lemma isCP_sum {ι : Type} (s : Finset ι) (Φ : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hΦ : ∀ i ∈ s, IsCP (Φ i)) : IsCP (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCP_zero (A := A) (B := B))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCP_add _ _ (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

end CPkit


section Diamond
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma tn_nonneg {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

lemma tn_psd {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (hX : X.PosSemidef) :
    WildeQIT.traceNorm X = X.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hX.1.eq, CFC.sqrt_mul_self X (Matrix.nonneg_iff_posSemidef.mpr hX)]

lemma tn_neg {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    WildeQIT.traceNorm (-X) = WildeQIT.traceNorm X := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

lemma diamond_nonneg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ diamondNorm Φ := by
  unfold diamondNorm
  apply Real.sSup_nonneg
  rintro t ⟨k, ρ, _, rfl⟩
  exact tn_nonneg _

lemma trace_ampliate (R : Type) [Fintype R] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsTP Φ)
    (X : Matrix (A × R) (A × R) ℂ) : (ampliate R Φ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ampliate, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hΦ (Matrix.of fun a a' => X (a, r) (a', r))
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply] at this
  exact this

lemma diamond_smul_sub_le (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (hN : IsChannel N) (c : ℝ) (hc : 0 ≤ c) :
    diamondNorm ((c : ℂ) • (Λ - N)) ≤ 2 * c := by
  unfold diamondNorm
  apply Real.sSup_le _ (by linarith)
  rintro t ⟨k, ρ, hρ, rfl⟩
  rw [ampliate_smul, ampliate_sub, smul_sub]
  have h1 := hΛ.1 k ρ hρ.1
  have h2 := hN.1 k ρ hρ.1
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  have p1 := h1.smul hc'
  have p2 := h2.smul hc'
  have tri := HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ p1.1 p2.1.neg
  rw [← sub_eq_add_neg, tn_neg, tn_psd _ p1, tn_psd _ p2, Matrix.trace_smul, Matrix.trace_smul,
    trace_ampliate _ _ hΛ.2, trace_ampliate _ _ hN.2, hρ.2] at tri
  simp only [smul_eq_mul, mul_one, Complex.ofReal_re] at tri
  linarith

end Diamond


section Marg
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- the swap involution on one coordinate -/
def swapAt (i : Fin n) (b c : B i) : ((j : Fin n) → B j) ≃ ((j : Fin n) → B j) where
  toFun x := Function.update x i (Equiv.swap b c (x i))
  invFun x := Function.update x i (Equiv.swap b c (x i))
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

noncomputable def Vz (i : Fin n) (z : (j : Fin n) → B j) : Matrix (B i) ((j : Fin n) → B j) ℂ :=
  fun b y => if y = Function.update z i b then 1 else 0

lemma conj_Vz_apply (i : Fin n) (z : (j : Fin n) → B j)
    (M : Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) (b b' : B i) :
    conjMap (Vz i z) M b b' = M (Function.update z i b) (Function.update z i b') := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vz, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite', star_one, star_zero,
    mul_ite, mul_one, mul_zero]

lemma ptraceExcept_eq_sum (i : Fin n) (b0 : B i) :
    ptraceExcept i = ∑ z ∈ Finset.univ.filter (fun z : (j : Fin n) → B j => z i = b0),
      conjMap (Vz i z) := by
  apply LinearMap.ext; intro M
  ext b b'
  rw [LinearMap.sum_apply, Matrix.sum_apply]
  simp only [conj_Vz_apply]
  change (∑ x : ((j : Fin n) → B j), if x i = b then M x (Function.update x i b') else 0) = _
  rw [Finset.sum_filter]
  rw [← (swapAt i b b0).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [swapAt, Equiv.coe_fn_mk, Function.update_self, Function.update_idem]
  by_cases hx : x i = b0
  · have h1 : Equiv.swap b b0 (x i) = b := by rw [hx]; exact Equiv.swap_apply_right b b0
    rw [if_pos h1, if_pos hx, h1]
  · have h1 : Equiv.swap b b0 (x i) ≠ b := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hx
    rw [if_neg h1, if_neg hx]

lemma isChannel_marginal (Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ)
    (hΘ : IsChannel Θ) (i : Fin n) : IsChannel (marginal i Θ) := by
  have hne : Nonempty (B i) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hE : IsEmpty ((j : Fin n) → B j) := ⟨fun x => h.false (x i)⟩
    have h1 := hΘ.2 (1 : Matrix A A ℂ)
    rw [Matrix.trace_one] at h1
    have h2 : (Θ 1).trace = 0 := by simp [Matrix.trace]
    rw [h2] at h1
    have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact this h1.symm
  obtain ⟨b0⟩ := hne
  refine ⟨?_, ?_⟩
  · unfold marginal
    rw [ptraceExcept_eq_sum i b0]
    exact isCP_comp _ _ (isCP_sum _ _ fun z _ => isCP_conj _) hΘ.1
  · intro ρ
    unfold marginal
    rw [LinearMap.comp_apply, ← hΘ.2 ρ]
    simp only [Matrix.trace, Matrix.diag]
    change (∑ b : B i, ∑ x : ((j : Fin n) → B j),
      if x i = b then (Θ ρ) x (Function.update x i b) else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp

end Marg


section Joint
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- embedding of factor `i` next to the reference configuration `b0` -/
noncomputable def Wemb (b0 : (j : Fin n) → B j) (i : Fin n) : Matrix ((j : Fin n) → B j) (B i) ℂ :=
  fun x u => if x = Function.update b0 i u then 1 else 0

lemma sum_upd (b0 : (j : Fin n) → B j) (i : Fin n) (x : (j : Fin n) → B j) (g : B i → ℂ) :
    (∑ u, if x = Function.update b0 i u then g u else 0) =
      if x = Function.update b0 i (x i) then g (x i) else 0 := by
  rw [Finset.sum_eq_single (x i)]
  · intro u _ hu
    rw [if_neg]
    intro h; apply hu; rw [h]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conjW_apply (b0 : (j : Fin n) → B j) (i : Fin n) (M : Matrix (B i) (B i) ℂ)
    (x y : (j : Fin n) → B j) :
    conjMap (Wemb b0 i) M x y = if x = Function.update b0 i (x i) then
      (if y = Function.update b0 i (y i) then M (x i) (y i) else 0) else 0 := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, ite_mul, one_mul,
    zero_mul, star_ite', star_one, star_zero, mul_ite, mul_one, mul_zero]
  have : ∀ u', (∑ u, if x = Function.update b0 i u then M u u' else 0) =
      if x = Function.update b0 i (x i) then M (x i) u' else 0 := fun u' => sum_upd b0 i x _
  simp only [this]
  rw [sum_upd b0 i y (fun u' => if x = Function.update b0 i (x i) then M (x i) u' else 0)]
  split_ifs <;> rfl

lemma sum_upd_all (b0 : (j : Fin n) → B j) (i : Fin n) (f : B i → ℂ) :
    (∑ x : (j : Fin n) → B j, if x = Function.update b0 i (x i) then f (x i) else 0) = ∑ u, f u := by
  have : ∀ x : (j : Fin n) → B j, (if x = Function.update b0 i (x i) then f (x i) else 0) =
      ∑ u, if x = Function.update b0 i u then f u else 0 := fun x => (sum_upd b0 i x f).symm
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma ptrace_conjW_same (b0 : (j : Fin n) → B j) (l : Fin n) (M : Matrix (B l) (B l) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 l) M) = M := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 l) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Function.update_self]
  rw [Finset.sum_eq_single (Function.update b0 l b)]
  · simp
  · intro x _ hx
    by_cases h1 : x l = b
    · rw [if_pos h1, if_neg]
      intro h2; apply hx; rw [h2, h1]
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptrace_conjW_other (b0 : (j : Fin n) → B j) (i l : Fin n) (hil : i ≠ l)
    (M : Matrix (B i) (B i) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 i) M) = M.trace • Matrix.single (b0 l) (b0 l) (1 : ℂ) := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 i) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hli : l ≠ i := Ne.symm hil
  have key : ∀ x : (j : Fin n) → B j, (if x l = b then (if x = Function.update b0 i (x i) then
      (if Function.update x l b' = Function.update b0 i ((Function.update x l b') i) then
        M (x i) ((Function.update x l b') i) else 0) else 0) else 0) =
      if b0 l = b ∧ b0 l = b' then
        (if x = Function.update b0 i (x i) then M (x i) (x i) else 0) else 0 := by
    intro x
    rw [Function.update_of_ne hil]
    by_cases hx : x = Function.update b0 i (x i)
    · have hxl : x l = b0 l := by rw [hx, Function.update_of_ne hli]
      by_cases hb : b0 l = b ∧ b0 l = b'
      · obtain ⟨h1, h2⟩ := hb
        have e : Function.update x l b' = x := by rw [← h2, ← hxl]; simp
        simp only [if_pos (show x l = b by rw [hxl, h1]), if_pos hx, e,
          if_pos (show b0 l = b ∧ b0 l = b' from ⟨h1, h2⟩)]
      · rw [if_neg hb]
        by_cases h1 : x l = b
        · rw [if_pos h1, if_pos hx, if_neg]
          intro h3
          apply hb
          refine ⟨by rw [← hxl, h1], ?_⟩
          have := congrFun h3 l
          rw [Function.update_self, Function.update_of_ne hli] at this
          exact this.symm
        · rw [if_neg h1]
    · rw [if_neg hx]
      split_ifs <;> rfl
  simp only [key]
  by_cases hb : b0 l = b ∧ b0 l = b'
  · simp only [if_pos hb]
    rw [sum_upd_all b0 i (fun u => M u u)]
    simp [Matrix.trace]
  · simp only [if_neg hb, Finset.sum_const_zero]

end Joint


section Joint2
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- replacement channel onto the basis state `c` -/
noncomputable def repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
  ∑ a, conjMap (Matrix.single c a (1 : ℂ))

lemma repl_apply {C : Type} [Fintype C] [DecidableEq C] (c : C) (ρ : Matrix A A ℂ) :
    repl c ρ = ρ.trace • Matrix.single c c (1 : ℂ) := by
  rw [repl, LinearMap.sum_apply]
  ext x y
  rw [Matrix.sum_apply]
  simp only [conjMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hx : c = x
  · by_cases hy : c = y
    · subst hx; subst hy; simp
    · simp [hy]
  · simp [hx]

lemma isChannel_repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    IsChannel (repl (A := A) c) := by
  refine ⟨isCP_sum _ _ (fun a _ => isCP_conj _), fun ρ => ?_⟩
  rw [repl_apply, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.single_apply]

lemma ptrace_repl (b0 : (j : Fin n) → B j) (l : Fin n) (ρ : Matrix A A ℂ) :
    ptraceExcept l (repl b0 ρ) = repl (b0 l) ρ := by
  rw [repl_apply, repl_apply]
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    (ρ.trace • Matrix.single b0 b0 (1 : ℂ)) x (Function.update x l b') else 0) = _
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b0]
  · by_cases h1 : b0 l = b
    · rw [if_pos h1]
      by_cases h2 : b0 l = b'
      · rw [if_pos ⟨rfl, by rw [← h2]; simp⟩, if_pos ⟨h1, h2⟩]
      · rw [if_neg, if_neg]
        · intro h; exact h2 h.2
        · intro h; apply h2; have := congrFun h.2 l; rw [Function.update_self] at this; exact this
    · rw [if_neg h1, if_neg]; intro h; exact h1 h.1
  · intro x _ hx
    split_ifs with h1 h2
    · exact absurd h2.1.symm hx
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Wemb_isometry (b0 : (j : Fin n) → B j) (i : Fin n) :
    (Wemb b0 i)ᴴ * Wemb b0 i = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, star_ite', star_one, star_zero,
    mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update b0 i u)]
  · simp only [if_true]
    by_cases h : u = u'
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h2; apply h
      have := congrFun h2 i
      simpa using this
  · intro x _ hx; rw [if_neg hx]; split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the joint channel `(1/(n+1)) (Σ_i Λ_i ⊗ |b0⟩⟨b0|_{-i} + |b0⟩⟨b0| Tr)` -/
noncomputable def Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) :
    Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ :=
  ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (∑ i, (conjMap (Wemb b0 i)).comp (Λ i) + repl b0)

lemma isChannel_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    IsChannel (Theta0 b0 Λ) := by
  refine ⟨?_, ?_⟩
  · unfold Theta0
    apply isCP_smul _ (by positivity)
    exact isCP_add _ _ (isCP_sum _ _ fun i _ => isCP_comp _ _ (isCP_conj _) (hΛ i).1)
      (isChannel_repl b0).1
  · intro ρ
    unfold Theta0
    rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sum, (isChannel_repl b0).2 ρ]
    have h : ∀ i, (((conjMap (Wemb b0 i)).comp (Λ i)) ρ).trace = ρ.trace := by
      intro i
      rw [LinearMap.comp_apply, conjMap_apply, Matrix.trace_mul_cycle,
        Wemb_isometry, Matrix.one_mul, (hΛ i).2 ρ]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [nsmul_eq_mul]
    push_cast
    field_simp

lemma marginal_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i))
    (l : Fin n) :
    marginal l (Theta0 b0 Λ) =
      ((1 + (((n : ℝ)) : ℂ))⁻¹) • (Λ l + (((n : ℝ)) : ℂ) • repl (b0 l)) := by
  apply LinearMap.ext; intro ρ
  unfold marginal Theta0
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    map_smul, map_add, map_sum]
  simp only [LinearMap.comp_apply]
  rw [ptrace_repl, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ptrace_conjW_same]
  have h : ∀ i ∈ Finset.univ.erase l,
      ptraceExcept l (conjMap (Wemb b0 i) (Λ i ρ)) = repl (b0 l) ρ := by
    intro i hi
    rw [ptrace_conjW_other b0 i l (Finset.ne_of_mem_erase hi), (hΛ i).2 ρ, ← repl_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, Fintype.card_fin]
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have hn : 1 ≤ n := by have := l.2; omega
  have e1 : (n - 1) • repl (b0 l) ρ + repl (b0 l) ρ = (((n : ℝ)) : ℂ) • repl (A := A) (b0 l) ρ := by
    rw [← succ_nsmul, Nat.sub_add_cancel hn, ← Nat.cast_smul_eq_nsmul ℂ]
    simp
  rw [add_assoc, e1]
  congr 1
  push_cast
  rw [one_div, add_comm]

end Joint2


section Main1
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

lemma nonempty_of_channel {C : Type} [Fintype C] [DecidableEq C]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (hΦ : IsChannel Φ) : Nonempty C := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hΦ.2 (1 : Matrix A A ℂ)
  rw [Matrix.trace_one] at h1
  have h2 : (Φ 1).trace = 0 := by simp [Matrix.trace]
  rw [h2] at h1
  have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this h1.symm

lemma diff_eq {C : Type} [Fintype C] [DecidableEq C] (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (r : ℝ) (hr : 0 ≤ r) :
    Λ - ((1 + (r : ℂ))⁻¹) • (Λ + (r : ℂ) • N) = (((r / (1 + r) : ℝ)) : ℂ) • (Λ - N) := by
  have h1 : (1 + (r : ℂ)) ≠ 0 := by
    have : (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by linarith : (1 + r) ≠ 0)
  apply LinearMap.ext; intro ρ
  ext x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma roi_zero_of_compatible (Ξ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΞ : ∀ i, IsChannel (Ξ i)) (hc : Compatible Ξ) : RoI Ξ = 0 := by
  unfold RoI
  apply le_antisymm
  · apply csInf_le ⟨0, fun r hr => hr.1⟩
    refine ⟨le_rfl, Ξ, hΞ, ?_⟩
    have : (fun i => ((1 + ((0 : ℝ) : ℂ))⁻¹) • (Ξ i + ((0 : ℝ) : ℂ) • Ξ i)) = Ξ := by
      funext i; simp
    rw [this]; exact hc
  · apply le_csInf
    · refine ⟨0, le_rfl, Ξ, hΞ, ?_⟩
      have : (fun i => ((1 + ((0 : ℝ) : ℂ))⁻¹) • (Ξ i + ((0 : ℝ) : ℂ) • Ξ i)) = Ξ := by
        funext i; simp
      rw [this]; exact hc
    · intro r hr; exact hr.1

end Main1

end T1W

open T1W in
/-- arXiv:2605.11924v3, **Theorem 1**, p. 5 (Eq. (3)). -/
theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    2 * RoI Λ ≤ minTotalError Λ ∧
      minTotalError Λ ≤ 2 * (n : ℝ) * RoI Λ / (1 + RoI Λ) := by
  have hne : ∀ j, Nonempty (B j) := fun j => nonempty_of_channel (Λ j) (hΛ j)
  let b0 : (j : Fin n) → B j := fun j => Classical.choice (hne j)
  -- the feasible set of the RoI
  set S := {r : ℝ | 0 ≤ r ∧ ∃ N : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ),
    (∀ i, IsChannel (N i)) ∧
      Compatible (fun i => ((1 + (r : ℂ))⁻¹) • (Λ i + (r : ℂ) • N i))} with hSdef
  have hRS : RoI Λ = sInf S := rfl
  have hS0 : ∀ r ∈ S, 0 ≤ r := fun r hr => hr.1
  have hSne : (n : ℝ) ∈ S := by
    refine ⟨by positivity, fun i => repl (b0 i), fun i => isChannel_repl _, Theta0 b0 Λ,
      isChannel_Theta0 b0 Λ hΛ, fun l => ?_⟩
    rw [marginal_Theta0 b0 Λ hΛ l]
  have hR0 : 0 ≤ RoI Λ := by rw [hRS]; exact le_csInf ⟨_, hSne⟩ hS0
  -- the feasible set of the total error
  set T := {e : ℝ | ∃ Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ,
    IsChannel Θ ∧ e = ∑ i, diamondNorm (Λ i - marginal i Θ)} with hTdef
  have hET : minTotalError Λ = sInf T := rfl
  have hT0 : ∀ e ∈ T, 0 ≤ e := by
    rintro e ⟨Θ, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => diamond_nonneg _
  have hTne : T.Nonempty := ⟨_, Theta0 b0 Λ, isChannel_Theta0 b0 Λ hΛ, rfl⟩
  constructor
  · -- lower bound from Proposition 6
    rw [hET]
    apply le_csInf hTne
    rintro e ⟨Θ, hΘ, rfl⟩
    have hΞ := isChannel_marginal Θ hΘ
    have h6 := IncompatRoI.proposition_6 Λ (fun i => marginal i Θ) hΛ hΞ
    have hz : RoI (fun i => marginal i Θ) = 0 :=
      roi_zero_of_compatible _ hΞ ⟨Θ, hΘ, fun i => rfl⟩
    rw [hz, sub_zero, abs_of_nonneg hR0] at h6
    exact h6
  · -- upper bound from the definition of the RoI
    have key : ∀ r ∈ S, minTotalError Λ ≤ 2 * (n : ℝ) * (r / (1 + r)) := by
      rintro r ⟨hr0, N, hN, Θ, hΘ, hmarg⟩
      rw [hET]
      have h1 : sInf T ≤ ∑ i, diamondNorm (Λ i - marginal i Θ) :=
        csInf_le ⟨0, hT0⟩ ⟨Θ, hΘ, rfl⟩
      have h2 : ∀ i, diamondNorm (Λ i - marginal i Θ) ≤ 2 * (r / (1 + r)) := by
        intro i
        rw [hmarg i, diff_eq (Λ i) (N i) r hr0]
        exact diamond_smul_sub_le _ _ (hΛ i) (hN i) _ (by positivity)
      have h3 : ∑ i, diamondNorm (Λ i - marginal i Θ) ≤ ∑ _i : Fin n, 2 * (r / (1 + r)) :=
        Finset.sum_le_sum fun i _ => h2 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      linarith
    set R := RoI Λ with hRdef
    have hf : ∀ r, R ≤ r → r / (1 + r) ≤ R / (1 + R) + (r - R) := by
      intro r hr
      have h1 : 0 < 1 + R := by linarith
      have h2 : 0 < 1 + r := by linarith
      rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h2 h1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) hR0, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr)]
    have goal : ∀ ε > 0, minTotalError Λ ≤ 2 * (n : ℝ) * R / (1 + R) + 2 * (n : ℝ) * ε := by
      intro ε hε
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨_, hSne⟩ (show sInf S < R + ε by
        rw [← hRS]; linarith)
      have hRr : R ≤ r := by rw [hRS]; exact csInf_le ⟨0, hS0⟩ hrS
      have h1 := key r hrS
      have h2 := hf r hRr
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have h3 : 2 * (n : ℝ) * (r / (1 + r)) ≤ 2 * (n : ℝ) * (R / (1 + R) + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 2 * (n : ℝ) * (R / (1 + R) + ε) = 2 * (n : ℝ) * R / (1 + R) + 2 * (n : ℝ) * ε := by
        ring
      linarith
    apply le_of_forall_pos_le_add
    intro δ hδ
    by_cases hn : (n : ℝ) = 0
    · have := goal 1 one_pos
      rw [hn] at this ⊢
      simp at this ⊢
      linarith
    · have hnpos : 0 < (n : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hn)
      have := goal (δ / (2 * n)) (by positivity)
      have e : 2 * (n : ℝ) * (δ / (2 * n)) = δ := by field_simp
      linarith
