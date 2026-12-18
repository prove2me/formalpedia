-- Prove2me | solution 1 for DistMonogamy.appendix_A_rST
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:31.659103+00:00
-- url     : https://prove2.me/submissions/d5f68452-3e54-4cb4-84bf-461baf262b6c

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix MatrixMap Kronecker
open scoped ComplexOrder

namespace DistMonogamy
namespace AR

section TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma roots_eq (f : n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Finset.prod_eq_multiset_prod]
  have h : Multiset.map (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ.val =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Multiset.map f Finset.univ.val) := by
    rw [Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

/-- the trace norm of a Hermitian matrix is the sum of the absolute eigenvalues -/
lemma traceNorm_herm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold traceNorm
  set hY := Matrix.isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hX.eigenvectorUnitary
  have hY2 : Xᴴ * X = U * (Matrix.diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) * star U) := by
    rw [hX.eq]
    conv_lhs => rw [spec hX]
    have : Matrix.diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      push_cast
      ring
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hcp : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hY2, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hroots := hY.roots_charpoly_eq_eigenvalues
  rw [hcp, roots_eq] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map (fun z => Real.sqrt z.re)).sum) hroots
  have hc : ∀ r : ℝ, (RCLike.ofReal r : ℂ).re = r := fun r => RCLike.ofReal_re (K := ℂ) r
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, hc] at hsum
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.sqrt_sq_eq_abs]

/-- variational bound: `Tr[M X] ≤ ‖X‖₁/2` for `0 ≤ M ≤ 1` and traceless Hermitian `X` -/
lemma tr_mul_le (M : Matrix n n ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (htr : X.trace = 0) :
    (M * X).trace.re ≤ traceNorm X / 2 := by
  rw [traceNorm_herm X hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hX.eigenvectorUnitary
  set N := star U * M * U with hN
  have hNpsd : N.PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hN1psd : (1 - N).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU] at this
    exact this
  have htrMX : (M * X).trace = ∑ i, N i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [spec hX]
    rw [show M * (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) =
        (M * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * star U by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hN]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have hsum0 : ∑ i, hX.eigenvalues i = 0 := by
    have h := hX.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h2 := congrArg Complex.re h
    simp [Complex.re_sum] at h2
    linarith
  have hdiag : ∀ i, 0 ≤ (N i i).re ∧ (N i i).re ≤ 1 ∧ (N i i).im = 0 := by
    intro i
    have h1 := hNpsd.diag_nonneg (i := i)
    have h2 := hN1psd.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h2
    rw [Complex.nonneg_iff] at h1 h2
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h2
    refine ⟨h1.1, by linarith [h2.1], h1.2.symm⟩
  rw [htrMX, Complex.re_sum]
  have hterm : ∀ i, (N i i * ((hX.eigenvalues i : ℝ) : ℂ)).re ≤
      (hX.eigenvalues i + |hX.eigenvalues i|) / 2 := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hdiag i
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rcases le_or_gt 0 (hX.eigenvalues i) with hl | hl
    · rw [abs_of_nonneg hl]
      nlinarith
    · rw [abs_of_neg hl]
      nlinarith
  calc ∑ i, (N i i * ((hX.eigenvalues i : ℝ) : ℂ)).re
      ≤ ∑ i, (hX.eigenvalues i + |hX.eigenvalues i|) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i, hX.eigenvalues i + ∑ i, |hX.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (∑ i, |hX.eigenvalues i|) / 2 := by rw [hsum0, zero_add]

lemma variational (ρ σ M : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : ρ.trace = σ.trace) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (M * (ρ - σ)).trace.re ≤ traceDist ρ σ := by
  unfold traceDist
  apply tr_mul_le M hM hM1 (ρ - σ) (hρ.sub hσ)
  rw [Matrix.trace_sub, htr, sub_self]

end TraceNorm

section Proj

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma proj_psd (P : Matrix n n ℂ) (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hH, hI] at this

lemma proj_compl_psd (P : Matrix n n ℂ) (hH : Pᴴ = P) (hI : P * P = P) : (1 - P).PosSemidef := by
  apply proj_psd
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hI]
    abel

/-- `Tr[M X] ≥ 0` for positive semidefinite `M`, `X` -/
lemma trace_mul_psd_nonneg (M X : Matrix n n ℂ) (hM : M.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (M * X).trace.re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  have h := hM.dotProduct_mulVec_nonneg (v k)
  have h2 : (M * vecMulVec (v k) (star (v k))).trace = star (v k) ⬝ᵥ (M *ᵥ v k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [h2]
  exact (Complex.nonneg_iff.mp h).1

end Proj

section Ops

variable (d : ℕ)

/-- the `C`-diagonal of `projC` -/
def cC : (Fin d ⊕ Unit) → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)

lemma projC_eq : projC d = Matrix.diagonal (cC d) := rfl

lemma cC_sq (s : Fin d ⊕ Unit) : cC d s * cC d s = cC d s := by
  rcases s with c | u <;> simp [cC]

/-- the maximally entangled vector `|φ⟩ = d^{-1/2} ∑_a |a⟩|a⟩` on `A ⊗ C ⊆ A ⊗ D` -/
noncomputable def phiv : (Fin d × (Fin d ⊕ Unit)) → ℂ :=
  fun x => if x.2 = Sum.inl x.1 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0

noncomputable def Phi : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ :=
  vecMulVec (phiv d) (star (phiv d))

noncomputable def Pc : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projC d

lemma Phi_apply (hd : 1 ≤ d) (a a' : Fin d) (s s' : Fin d ⊕ Unit) :
    Phi d (a, s) (a', s') = if s = Sum.inl a ∧ s' = Sum.inl a' then ((d : ℂ))⁻¹ else 0 := by
  simp only [Phi, vecMulVec_apply, phiv, Pi.star_apply]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd'.le]
    push_cast
    rfl
  have hsq' : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = ((d : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd'.le]
    push_cast
    rfl
  by_cases h1 : s = Sum.inl a <;> by_cases h2 : s' = Sum.inl a' <;> simp [h1, h2, hsq, hsq']

lemma phiv_norm (hd : 1 ≤ d) : star (phiv d) ⬝ᵥ phiv d = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [dotProduct, Pi.star_apply, phiv, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Sum.inl.injEq, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero]
  have h : ∀ a : Fin d, ∑ c : Fin d, (star (if c = a then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0)) *
      (if c = a then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0) = ((d : ℂ))⁻¹ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd'.le]
      push_cast
      rfl
    · intro c _ hc
      simp [hc]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Phi_herm : (Phi d)ᴴ = Phi d := by
  simp only [Phi]
  rw [Matrix.conjTranspose_vecMulVec, star_star]

lemma Phi_idem (hd : 1 ≤ d) : Phi d * Phi d = Phi d := by
  simp only [Phi]
  rw [Matrix.vecMulVec_mul_vecMulVec, phiv_norm d hd, one_smul]

lemma Pc_herm : (Pc d)ᴴ = Pc d := by
  simp only [Pc]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, projC_eq,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext s
  rcases s with c | u <;> simp [cC]

lemma Pc_idem : Pc d * Pc d = Pc d := by
  simp only [Pc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, projC_eq, diagonal_mul_diagonal]
  congr 2
  funext s
  exact cC_sq d s

lemma Pc_Phi (hd : 1 ≤ d) : Pc d * Phi d = Phi d := by
  ext ⟨a, s⟩ ⟨a', s'⟩
  simp only [Pc, Matrix.mul_apply, kroneckerMap_apply, projC_eq, Matrix.one_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single s]
    · simp only [if_true, one_mul]
      rw [Phi_apply d hd]
      rcases s with c | u
      · simp [cC]
      · simp [cC]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t _
    simp [Ne.symm hb]
  · simp

lemma Phi_Pc (hd : 1 ≤ d) : Phi d * Pc d = Phi d := by
  have h := congrArg Matrix.conjTranspose (Pc_Phi d hd)
  rw [Matrix.conjTranspose_mul, Phi_herm, Pc_herm] at h
  exact h

/-- `M_S = I ⊗ Π_C − Φ` -/
noncomputable def MS : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ := Pc d - Phi d

lemma MS_herm : (MS d)ᴴ = MS d := by
  simp only [MS]
  rw [Matrix.conjTranspose_sub, Pc_herm, Phi_herm]

lemma MS_idem (hd : 1 ≤ d) : MS d * MS d = MS d := by
  simp only [MS]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Pc_idem, Pc_Phi d hd, Phi_Pc d hd,
    Phi_idem d hd]
  abel

lemma MS_psd (hd : 1 ≤ d) : (MS d).PosSemidef := proj_psd _ (MS_herm d) (MS_idem d hd)

lemma MS_compl_psd (hd : 1 ≤ d) : (1 - MS d).PosSemidef :=
  proj_compl_psd _ (MS_herm d) (MS_idem d hd)

end Ops

section Rho

variable (d : ℕ)

lemma rho_ll (lam : ℝ) (a a' c c' : Fin d) :
    rhoLam d lam (a, Sum.inl c) (a', Sum.inl c') = if a = c ∧ a' = c' then (lam : ℂ) / d else 0 :=
  rfl

lemma rho_rr (lam : ℝ) (a a' : Fin d) (u u' : Unit) :
    rhoLam d lam (a, Sum.inr u) (a', Sum.inr u') = if a = a' then ((1 - lam : ℝ) : ℂ) / d else 0 :=
  rfl

lemma rho_lr (lam : ℝ) (a a' c : Fin d) (u : Unit) :
    rhoLam d lam (a, Sum.inl c) (a', Sum.inr u) = 0 := rfl

lemma rho_rl (lam : ℝ) (a a' c : Fin d) (u : Unit) :
    rhoLam d lam (a, Sum.inr u) (a', Sum.inl c) = 0 := rfl

lemma rho_herm (lam : ℝ) : (rhoLam d lam).IsHermitian := by
  ext ⟨a, s⟩ ⟨a', s'⟩
  rw [Matrix.conjTranspose_apply]
  rcases s with c | u <;> rcases s' with c' | u'
  · rw [rho_ll, rho_ll]
    by_cases h : a' = c' ∧ a = c
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      simp [Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
      simp
  · rw [rho_lr, rho_rl]
    simp
  · rw [rho_rl, rho_lr]
    simp
  · rw [rho_rr, rho_rr]
    by_cases h : a' = a
    · rw [if_pos h, if_pos h.symm]
      simp [Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      simp

lemma rho_trace (hd : 1 ≤ d) (lam : ℝ) : (rhoLam d lam).trace = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_unique]
  simp only [rho_ll, rho_rr, and_self, if_true]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

lemma trace_MS_rho (hd : 1 ≤ d) (lam : ℝ) : (MS d * rhoLam d lam).trace = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (Pc d * rhoLam d lam).trace = lam := by
    simp only [Pc, Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, projC_eq,
      Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fintype.sum_unique]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, reduceCtorEq, if_false, Sum.inl.injEq,
      Finset.sum_const_zero, add_zero, zero_add, cC, Sum.elim_inl, Sum.elim_inr]
    simp only [rho_ll, and_self, if_true, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h2 : (Phi d * rhoLam d lam).trace = lam := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.sum_unique, Phi_apply d hd]
    simp only [Sum.inl.injEq, reduceCtorEq, false_and, and_false, if_false, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have h3 : ∀ a : Fin d, ∑ c : Fin d, ∑ a' : Fin d, ∑ c' : Fin d,
        (if c = a ∧ c' = a' then ((d : ℂ))⁻¹ else 0) * rhoLam d lam (a', Sum.inl c') (a, Sum.inl c) =
          ∑ a' : Fin d, ((d : ℂ))⁻¹ * ((lam : ℂ) / d) := by
      intro a
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [Finset.sum_eq_single a']
        · simp [rho_ll]
        · intro c' _ hc'
          simp [hc']
        · simp
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro a' _
        apply Finset.sum_eq_zero
        intro c' _
        simp [hc]
      · simp
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [MS, Matrix.sub_mul, Matrix.trace_sub, h1, h2, sub_self]

end Rho

section Kron

lemma kron_id_left_apply {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

lemma kron_single_apply {W₁ W₂ B D : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] [Fintype B] [Fintype D]
    (R : MatrixMap W₁ B ℂ) (R' : MatrixMap W₂ D ℂ) (u u' : W₁ × W₂) (b b' : B) (d d' : D) :
    (R ⊗ₖₘ R') (Matrix.single u u' 1) (b, d) (b', d') =
      R (Matrix.single u.1 u'.1 1) b b' * R' (Matrix.single u.2 u'.2 1) d d' := by
  have h : (Matrix.single u u' (1 : ℂ)) = Matrix.single u.1 u'.1 1 ⊗ₖ Matrix.single u.2 u'.2 1 := by
    rw [single_kronecker_single, mul_one]
  rw [h, kron_map_of_kron_state]
  rfl

lemma tp_single {W B : Type*} [Fintype W] [DecidableEq W] [Fintype B] (R : MatrixMap W B ℂ)
    (hR : R.IsTracePreserving) (w w' : W) :
    ∑ b, R (Matrix.single w w' 1) b b = if w = w' then 1 else 0 := by
  have h := hR (Matrix.single w w' 1)
  have h2 : (R (Matrix.single w w' 1)).trace = ∑ b, R (Matrix.single w w' 1) b b := rfl
  rw [← h2, h]
  by_cases hw : w = w'
  · subst hw
    rw [Matrix.trace_single_eq_same, if_pos rfl]
  · rw [if_neg hw]
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro x _
    simp only [Matrix.diag, Matrix.single_apply]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hw (h1.trans h2.symm)

end Kron

section Glue

variable {n : ℕ} {m : Fin n → ℕ}

/-- configurations off `S` split into configurations on `T` and off `S ∪ T` -/
def splitT (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ((i : {i // i ∈ T}) → Fin (m i)) × ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ≃
      ((i : {i // i ∉ S}) → Fin (m i)) where
  toFun p := fun i => if h : i.1 ∈ T then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, i.2, h⟩
  invFun y := (fun i => y ⟨i.1, fun hS => Finset.disjoint_left.mp hST hS i.2⟩,
    fun i => y ⟨i.1, i.2.1⟩)
  left_inv p := by
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      simp [i.2]
    · funext i
      simp [i.2.2]
  right_inv y := by
    funext i
    by_cases h : i.1 ∈ T <;> simp [h]

lemma glue_splitT (S T : Finset (Fin n)) (hST : Disjoint S T)
    (x : (i : {i // i ∈ S}) → Fin (m i)) (p : ((i : {i // i ∈ T}) → Fin (m i)) ×
      ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))) :
    glue (b := fun i => Fin (m i)) S x (splitT S T hST p) =
      glue₂ (b := fun i => Fin (m i)) S T x p.1 p.2 := by
  funext i
  unfold glue glue₂ splitT
  by_cases hS : i ∈ S
  · simp [hS]
  · simp [hS]

/-- configurations off `T` split into configurations on `S` and off `S ∪ T` -/
def splitS (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)) ≃
      ((i : {i // i ∉ T}) → Fin (m i)) where
  toFun p := fun i => if h : i.1 ∈ S then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, h, i.2⟩
  invFun y := (fun i => y ⟨i.1, fun hT => Finset.disjoint_left.mp hST i.2 hT⟩,
    fun i => y ⟨i.1, i.2.2⟩)
  left_inv p := by
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      simp [i.2]
    · funext i
      simp [i.2.1]
  right_inv y := by
    funext i
    by_cases h : i.1 ∈ S <;> simp [h]

lemma glue_splitS (S T : Finset (Fin n)) (hST : Disjoint S T)
    (y : (i : {i // i ∈ T}) → Fin (m i)) (p : ((i : {i // i ∈ S}) → Fin (m i)) ×
      ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i))) :
    glue (b := fun i => Fin (m i)) T y (splitS S T hST p) =
      glue₂ (b := fun i => Fin (m i)) S T p.1 y p.2 := by
  funext i
  unfold glue glue₂ splitS
  by_cases hT : i ∈ T
  · have hS : i ∉ S := fun hS => Finset.disjoint_left.mp hST hS hT
    simp [hT, hS]
  · by_cases hS : i ∈ S
    · simp [hT, hS]
    · simp [hT, hS]

variable {d : ℕ}

lemma marg2_trT (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (a a' : Fin d) (x x' : (i : {i // i ∈ S}) → Fin (m i)) :
    ∑ y, marginal₂ S T σ (a, (x, y)) (a', (x', y)) = marginal S σ (a, x) (a', x') := by
  unfold marginal₂ marginal
  rw [← Fintype.sum_equiv (splitT S T hST) _ _ (fun p => rfl), Fintype.sum_prod_type]
  simp only [glue_splitT]

lemma marg2_trS (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (a a' : Fin d) (y y' : (i : {i // i ∈ T}) → Fin (m i)) :
    ∑ x, marginal₂ S T σ (a, (x, y)) (a', (x, y')) = marginal T σ (a, y) (a', y') := by
  unfold marginal₂ marginal
  rw [← Fintype.sum_equiv (splitS S T hST) _ _ (fun p => rfl), Fintype.sum_prod_type]
  simp only [glue_splitS]

end Glue

section PT

variable {n d : ℕ} {m : Fin n → ℕ}

lemma rot3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

lemma PT_S (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (RS : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (RT : MatrixMap ((i : {i // i ∈ T}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hRT : RT.IsTracePreserving) (a a' : Fin d) (s s' : Fin d ⊕ Unit) :
    ∑ t, (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ) (a, (s, t)) (a', (s', t)) =
      (MatrixMap.id (Fin d) ℂ ⊗ₖₘ RS) (marginal S σ) (a, s) (a', s') := by
  simp only [kron_id_left_apply, kron_single_apply]
  rw [rot3 (fun t w w' => RS (Matrix.single w.1 w'.1 1) s s' * RT (Matrix.single w.2 w'.2 1) t t *
    marginal₂ S T σ (a, w) (a', w'))]
  have h1 : ∀ w w' : ((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∈ T}) → Fin (m i)),
      ∑ t, RS (Matrix.single w.1 w'.1 1) s s' * RT (Matrix.single w.2 w'.2 1) t t *
        marginal₂ S T σ (a, w) (a', w') =
      if w.2 = w'.2 then RS (Matrix.single w.1 w'.1 1) s s' * marginal₂ S T σ (a, w) (a', w')
        else 0 := by
    intro w w'
    rw [show (∑ t, RS (Matrix.single w.1 w'.1 1) s s' * RT (Matrix.single w.2 w'.2 1) t t *
        marginal₂ S T σ (a, w) (a', w')) = RS (Matrix.single w.1 w'.1 1) s s' *
        (∑ t, RT (Matrix.single w.2 w'.2 1) t t) * marginal₂ S T σ (a, w) (a', w') by
      rw [Finset.mul_sum, Finset.sum_mul]]
    rw [tp_single RT hRT]
    split_ifs <;> ring
  simp only [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun wS _ => ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun wS' _ => ?_)
  rw [← marg2_trT S T hST σ a a' wS wS', Finset.mul_sum]

lemma PT_T (S T : Finset (Fin n)) (hST : Disjoint S T)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (RS : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (RT : MatrixMap ((i : {i // i ∈ T}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hRS : RS.IsTracePreserving) (a a' : Fin d) (t t' : Fin d ⊕ Unit) :
    ∑ s, (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ) (a, (s, t)) (a', (s, t')) =
      (MatrixMap.id (Fin d) ℂ ⊗ₖₘ RT) (marginal T σ) (a, t) (a', t') := by
  simp only [kron_id_left_apply, kron_single_apply]
  rw [rot3 (fun s w w' => RS (Matrix.single w.1 w'.1 1) s s * RT (Matrix.single w.2 w'.2 1) t t' *
    marginal₂ S T σ (a, w) (a', w'))]
  have h1 : ∀ w w' : ((i : {i // i ∈ S}) → Fin (m i)) × ((i : {i // i ∈ T}) → Fin (m i)),
      ∑ s, RS (Matrix.single w.1 w'.1 1) s s * RT (Matrix.single w.2 w'.2 1) t t' *
        marginal₂ S T σ (a, w) (a', w') =
      if w.1 = w'.1 then RT (Matrix.single w.2 w'.2 1) t t' * marginal₂ S T σ (a, w) (a', w')
        else 0 := by
    intro w w'
    rw [show (∑ s, RS (Matrix.single w.1 w'.1 1) s s * RT (Matrix.single w.2 w'.2 1) t t' *
        marginal₂ S T σ (a, w) (a', w')) = (∑ s, RS (Matrix.single w.1 w'.1 1) s s) *
        RT (Matrix.single w.2 w'.2 1) t t' * marginal₂ S T σ (a, w) (a', w') by
      rw [Finset.sum_mul, Finset.sum_mul]]
    rw [tp_single RS hRS]
    split_ifs <;> ring
  simp only [h1, Fintype.sum_prod_type]
  have h2 : ∀ (wS : (i : {i // i ∈ S}) → Fin (m i)) (wT : (i : {i // i ∈ T}) → Fin (m i)),
      ∑ wS' : (i : {i // i ∈ S}) → Fin (m i), ∑ wT' : (i : {i // i ∈ T}) → Fin (m i),
        (if wS = wS' then RT (Matrix.single wT wT' 1) t t' *
          marginal₂ S T σ (a, (wS, wT)) (a', (wS', wT')) else 0) =
      ∑ wT' : (i : {i // i ∈ T}) → Fin (m i),
        RT (Matrix.single wT wT' 1) t t' * marginal₂ S T σ (a, (wS, wT)) (a', (wS, wT')) := by
    intro wS wT
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun wT' _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  simp only [h2]
  rw [rot3 (fun wS wT wT' => RT (Matrix.single wT wT' 1) t t' *
    marginal₂ S T σ (a, (wS, wT)) (a', (wS, wT')))]
  refine Finset.sum_congr rfl (fun wT _ => Finset.sum_congr rfl (fun wT' _ => ?_))
  rw [← marg2_trS S T hST σ a a' wT wT', Finset.mul_sum]

end PT

section Pos

variable {n d : ℕ} {m : Fin n → ℕ}

lemma marg2_psd (S T : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : σ.PosSemidef) : (marginal₂ S T σ).PosSemidef := by
  have h : marginal₂ S T σ = ∑ z : ((i : {i // i ∉ S ∧ i ∉ T}) → Fin (m i)),
      σ.submatrix (fun x => (x.1, glue₂ (b := fun i => Fin (m i)) S T x.2.1 x.2.2 z))
        (fun x => (x.1, glue₂ (b := fun i => Fin (m i)) S T x.2.1 x.2.2 z)) := by
    ext x x'
    simp [marginal₂, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun z _ => hσ.submatrix _)

lemma marg_psd (S : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : σ.PosSemidef) : (marginal S σ).PosSemidef := by
  have h : marginal S σ = ∑ y : ((i : {i // i ∉ S}) → Fin (m i)),
      σ.submatrix (fun x => (x.1, glue (b := fun i => Fin (m i)) S x.2 y))
        (fun x => (x.1, glue (b := fun i => Fin (m i)) S x.2 y)) := by
    ext x x'
    simp [marginal, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun z _ => hσ.submatrix _)

lemma marg_trace (S : Finset (Fin n))
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ) :
    (marginal S σ).trace = σ.trace := by
  have key : ∀ f : ((i : Fin n) → Fin (m i)) → ℂ,
      ∑ x : (i : {i // i ∈ S}) → Fin (m i), ∑ y : (i : {i // i ∉ S}) → Fin (m i),
        f (glue (b := fun i => Fin (m i)) S x y) = ∑ b, f b := by
    intro f
    rw [← Fintype.sum_prod_type' (f := fun x y => f (glue (b := fun i => Fin (m i)) S x y))]
    exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => Fin (m i))).symm
      _ _ (fun p => rfl)
  simp only [Matrix.trace, Matrix.diag, marginal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact key (fun b => σ (a, b) (a, b))

end Pos

section Emb

variable (d : ℕ)

abbrev X3 := Fin d × ((Fin d ⊕ Unit) × (Fin d ⊕ Unit))

/-- `M` on `A D_S`, `N` on `D_T` -/
def embS (M : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (N : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℂ) : Matrix (X3 d) (X3 d) ℂ :=
  Matrix.of fun x y => M (x.1, x.2.1) (y.1, y.2.1) * N x.2.2 y.2.2

/-- `M` on `A D_T`, `N` on `D_S` -/
def embT (M : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (N : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℂ) : Matrix (X3 d) (X3 d) ℂ :=
  Matrix.of fun x y => M (x.1, x.2.2) (y.1, y.2.2) * N x.2.1 y.2.1

def eS : X3 d ≃ (Fin d × (Fin d ⊕ Unit)) × (Fin d ⊕ Unit) where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun y := (y.1.1, (y.1.2, y.2))
  left_inv x := rfl
  right_inv y := rfl

def eT : X3 d ≃ (Fin d × (Fin d ⊕ Unit)) × (Fin d ⊕ Unit) where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun y := (y.1.1, (y.2, y.1.2))
  left_inv x := rfl
  right_inv y := rfl

lemma embS_eq (M N) : embS d M N = (M ⊗ₖ N).submatrix (eS d) (eS d) := by
  ext x y
  rfl

lemma embT_eq (M N) : embT d M N = (M ⊗ₖ N).submatrix (eT d) (eT d) := by
  ext x y
  rfl

lemma embS_mul (M M' N N') : embS d M N * embS d M' N' = embS d (M * M') (N * N') := by
  rw [embS_eq, embS_eq, embS_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma embT_mul (M M' N N') : embT d M N * embT d M' N' = embT d (M * M') (N * N') := by
  rw [embT_eq, embT_eq, embT_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma embS_psd (M N) (hM : M.PosSemidef) (hN : N.PosSemidef) : (embS d M N).PosSemidef := by
  rw [embS_eq]
  exact (hM.kronecker hN).submatrix _

lemma embT_psd (M N) (hM : M.PosSemidef) (hN : N.PosSemidef) : (embT d M N).PosSemidef := by
  rw [embT_eq]
  exact (hM.kronecker hN).submatrix _

lemma embS_herm (M N) : (embS d M N)ᴴ = embS d Mᴴ Nᴴ := by
  rw [embS_eq, embS_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

lemma embT_herm (M N) : (embT d M N)ᴴ = embT d Mᴴ Nᴴ := by
  rw [embT_eq, embT_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

lemma Q_eq_S : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d) = embS d (Pc d) (projC d) := by
  ext ⟨a, s, t⟩ ⟨a', s', t'⟩
  simp only [embS, Pc, Matrix.of_apply, kroneckerMap_apply]
  ring

lemma Q_eq_T : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d) = embT d (Pc d) (projC d) := by
  ext ⟨a, s, t⟩ ⟨a', s', t'⟩
  simp only [embT, Pc, Matrix.of_apply, kroneckerMap_apply]
  ring

lemma projC_herm : (projC d)ᴴ = projC d := by
  rw [projC_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  rcases s with c | u <;> simp [cC]

lemma projC_idem : projC d * projC d = projC d := by
  rw [projC_eq, diagonal_mul_diagonal]
  congr 1
  funext s
  exact cC_sq d s

lemma projC_psd : (projC d).PosSemidef := proj_psd _ (projC_herm d) (projC_idem d)

lemma projC_compl_psd : (1 - projC d).PosSemidef := proj_compl_psd _ (projC_herm d) (projC_idem d)

end Emb

section TwoProj

open scoped InnerProductSpace

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma inner_T (M : Matrix X X ℂ) (v : X → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = ⟪(WithLp.toLp 2 v : EuclideanSpace ℂ X),
      Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) M (WithLp.toLp 2 v)⟫_ℂ := by
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma herm_idem_inner (P : Matrix X X ℂ) (hH : Pᴴ = P) (hI : P * P = P)
    (x : EuclideanSpace ℂ X) :
    ⟪x, Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x⟫_ℂ =
      ((‖Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x‖ ^ 2 : ℝ) : ℂ) := by
  have hsym : (Matrix.toEuclideanLin P).IsSymmetric :=
    (Matrix.isHermitian_iff_isSymmetric).mp hH
  have hTT : Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P (Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x) =
      Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, hI]
  have h1 : ⟪x, Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x⟫_ℂ =
      ⟪Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x, Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P x⟫_ℂ := by
    conv_lhs => rw [← hTT]
    exact (hsym x _).symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- two projections with overlap at most `c` sum to at most `1 + c` -/
lemma two_proj (P1 P2 : Matrix X X ℂ) (h1H : P1ᴴ = P1) (h1I : P1 * P1 = P1) (h2H : P2ᴴ = P2)
    (h2I : P2 * P2 = P2) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x : EuclideanSpace ℂ X,
      ‖⟪Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P1 x, Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P2 x⟫_ℂ‖ ≤
        c * ‖Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P1 x‖ *
          ‖Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P2 x‖) :
    ((((1 + c : ℝ) : ℂ)) • (1 : Matrix X X ℂ) - P1 - P2).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, h1H, h2H]
    simp
  · intro v
    rw [inner_T]
    set x : EuclideanSpace ℂ X := WithLp.toLp 2 v
    set T1 := Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P1
    set T2 := Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) P2
    have hK : Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) ((((1 + c : ℝ) : ℂ)) • (1 : Matrix X X ℂ) - P1 - P2) x =
        (((1 + c : ℝ) : ℂ)) • x - T1 x - T2 x := by
      simp [map_sub, map_smul, T1, T2]
    have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      have := herm_idem_inner (1 : Matrix X X ℂ) (by simp) (by simp) x
      simpa using this
    rw [hK, inner_sub_right, inner_sub_right, inner_smul_right, herm_idem_inner P1 h1H h1I,
      herm_idem_inner P2 h2H h2I, hxx]
    set u := T1 x
    set w := T2 x
    -- the two-projection estimate
    set S := ‖u‖ ^ 2 + ‖w‖ ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hSx : S ≤ ‖x‖ * ‖u + w‖ := by
      have h1 : S = (⟪x, u + w⟫_ℂ).re := by
        rw [inner_add_right, herm_idem_inner P1 h1H h1I, herm_idem_inner P2 h2H h2I,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [h1]
      exact re_inner_le_norm (𝕜 := ℂ) x (u + w)
    have huw : ‖u + w‖ ^ 2 ≤ (1 + c) * S := by
      rw [@norm_add_sq ℂ]
      have h3 : RCLike.re ⟪u, w⟫_ℂ ≤ c * ‖u‖ * ‖w‖ :=
        (RCLike.re_le_norm _).trans (hc x)
      have h4 : ‖u‖ * ‖w‖ ≤ S / 2 := by
        nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
      nlinarith
    have hfinal : S ≤ (1 + c) * ‖x‖ ^ 2 := by
      have h5 : S ^ 2 ≤ ‖x‖ ^ 2 * ((1 + c) * S) := by
        have := pow_le_pow_left₀ hS0 hSx 2
        rw [mul_pow] at this
        exact this.trans (mul_le_mul_of_nonneg_left huw (sq_nonneg _))
      rcases eq_or_lt_of_le hS0 with h0 | hpos
      · rw [← h0]
        positivity
      · nlinarith
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by nlinarith [hfinal])

end TwoProj

section Overlap

open scoped InnerProductSpace

variable (d : ℕ)

noncomputable def gS (x : EuclideanSpace ℂ (X3 d)) (t : Fin d ⊕ Unit) : ℂ :=
  ∑ a', ∑ s', star (phiv d (a', s')) * x.ofLp (a', (s', t))

noncomputable def gT (x : EuclideanSpace ℂ (X3 d)) (s : Fin d ⊕ Unit) : ℂ :=
  ∑ a', ∑ t', star (phiv d (a', t')) * x.ofLp (a', (s, t'))

lemma T1_apply (x : EuclideanSpace ℂ (X3 d)) (a : Fin d) (s t : Fin d ⊕ Unit) :
    (Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x).ofLp (a, (s, t)) =
      phiv d (a, s) * gS d x t := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, embS, Phi, Matrix.of_apply, vecMulVec_apply,
    Matrix.one_apply, Fintype.sum_prod_type, gS, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun s' _ => ?_))
  rw [Finset.sum_eq_single t]
  · simp only [if_true]
    ring
  · intro t' _ ht'
    simp [Ne.symm ht']
  · simp

lemma T2_apply (x : EuclideanSpace ℂ (X3 d)) (a : Fin d) (s t : Fin d ⊕ Unit) :
    (Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x).ofLp (a, (s, t)) =
      phiv d (a, t) * gT d x s := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, embT, Phi, Matrix.of_apply, vecMulVec_apply,
    Matrix.one_apply, Fintype.sum_prod_type, gT, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  rw [Finset.sum_eq_single s]
  · simp only [if_true]
    ring
  · intro s' _ hs'
    simp [Ne.symm hs']
  · simp

lemma phiv_sq (hd : 1 ≤ d) : ∑ a : Fin d, ∑ s : Fin d ⊕ Unit, ‖phiv d (a, s)‖ ^ 2 = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ a : Fin d, ∑ s : Fin d ⊕ Unit, ‖phiv d (a, s)‖ ^ 2 = (d : ℝ)⁻¹ := by
    intro a
    rw [Finset.sum_eq_single (Sum.inl a)]
    · simp only [phiv, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [inv_pow, Real.sq_sqrt hd'.le]
    · intro s _ hs
      simp [phiv, hs]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma norm_T1_sq (hd : 1 ≤ d) (x : EuclideanSpace ℂ (X3 d)) :
    ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x‖ ^ 2 =
      ∑ t, ‖gS d x t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  simp only [T1_apply, norm_mul, mul_pow]
  calc ∑ a, ∑ s, ∑ t, ‖phiv d (a, s)‖ ^ 2 * ‖gS d x t‖ ^ 2
      = (∑ a, ∑ s, ‖phiv d (a, s)‖ ^ 2) * ∑ t, ‖gS d x t‖ ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact (rot3 (fun a s t => ‖phiv d (a, s)‖ ^ 2 * ‖gS d x t‖ ^ 2)).trans
          (rot3 (fun s t a => ‖phiv d (a, s)‖ ^ 2 * ‖gS d x t‖ ^ 2))
    _ = ∑ t, ‖gS d x t‖ ^ 2 := by rw [phiv_sq d hd, one_mul]

lemma norm_T2_sq (hd : 1 ≤ d) (x : EuclideanSpace ℂ (X3 d)) :
    ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x‖ ^ 2 =
      ∑ s, ‖gT d x s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  simp only [T2_apply, norm_mul, mul_pow]
  calc ∑ a, ∑ s, ∑ t, ‖phiv d (a, t)‖ ^ 2 * ‖gT d x s‖ ^ 2
      = ∑ a, ∑ t, ∑ s, ‖phiv d (a, t)‖ ^ 2 * ‖gT d x s‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
    _ = (∑ a, ∑ t, ‖phiv d (a, t)‖ ^ 2) * ∑ s, ‖gT d x s‖ ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact (rot3 (fun a t s => ‖phiv d (a, t)‖ ^ 2 * ‖gT d x s‖ ^ 2)).trans
          (rot3 (fun t s a => ‖phiv d (a, t)‖ ^ 2 * ‖gT d x s‖ ^ 2))
    _ = ∑ s, ‖gT d x s‖ ^ 2 := by rw [phiv_sq d hd, one_mul]

lemma inner_T12 (hd : 1 ≤ d) (x : EuclideanSpace ℂ (X3 d)) :
    ⟪Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x,
      Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x⟫_ℂ =
      ((d : ℂ))⁻¹ * ∑ a, gT d x (Sum.inl a) * star (gS d x (Sum.inl a)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, T1_apply, T2_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (Sum.inl a)]
  · rw [Finset.sum_eq_single (Sum.inl a)]
    · simp only [phiv, if_true, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((d : ℂ))⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd'.le]
        push_cast
        rfl
      rw [← hsq]
      ring
    · intro t _ ht
      simp [phiv, ht]
    · simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro t _
    simp [phiv, hs]
  · simp

lemma overlap (hd : 1 ≤ d) (x : EuclideanSpace ℂ (X3 d)) :
    ‖⟪Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x,
      Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x⟫_ℂ‖ ≤
      (1 / (d : ℝ)) * ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x‖ *
        ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x‖ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set G : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => gS d x (Sum.inl a))
  set H : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => gT d x (Sum.inl a))
  have hGH : ⟪G, H⟫_ℂ = ∑ a, gT d x (Sum.inl a) * star (gS d x (Sum.inl a)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have hG : ‖G‖ ≤ ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_T1_sq d hd, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [G]
    have : 0 ≤ ∑ u : Unit, ‖gS d x (Sum.inr u)‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hH : ‖H‖ ≤ ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_T2_sq d hd, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [H]
    have : 0 ≤ ∑ u : Unit, ‖gT d x (Sum.inr u)‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  rw [inner_T12 d hd, ← hGH, norm_mul, norm_inv, Complex.norm_natCast]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) G H
  have h1 : ‖⟪G, H⟫_ℂ‖ ≤ ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embS d (Phi d) 1) x‖ *
      ‖Matrix.toEuclideanCLM (n := X3 d) (𝕜 := ℂ) (embT d (Phi d) 1) x‖ :=
    hcs.trans (mul_le_mul hG hH (norm_nonneg _) (norm_nonneg _))
  rw [one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Overlap

section TraceEmb

variable (d : ℕ)

lemma trace_embS_one (M : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (ω : Matrix (X3 d) (X3 d) ℂ) (ωS : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (hPT : ∀ a s a' s', ∑ t, ω (a, (s, t)) (a', (s', t)) = ωS (a, s) (a', s')) :
    (embS d M 1 * ω).trace = (M * ωS).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embS, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h1 : ∀ t : Fin d ⊕ Unit, ∑ a', ∑ s', ∑ t', M (a, s) (a', s') * (1 : Matrix _ _ ℂ) t t' *
      ω (a', (s', t')) (a, (s, t)) = ∑ a', ∑ s', M (a, s) (a', s') * ω (a', (s', t)) (a, (s, t)) := by
    intro t
    refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun s' _ => ?_))
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'
      simp [Matrix.one_apply_ne (Ne.symm ht')]
    · simp
  simp only [h1]
  rw [rot3 (fun t a' s' => M (a, s) (a', s') * ω (a', (s', t)) (a, (s, t)))]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun s' _ => ?_))
  rw [← Finset.mul_sum, hPT]

lemma trace_embT_one (M : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (ω : Matrix (X3 d) (X3 d) ℂ) (ωT : Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ)
    (hPT : ∀ a t a' t', ∑ s, ω (a, (s, t)) (a', (s, t')) = ωT (a, t) (a', t')) :
    (embT d M 1 * ω).trace = (M * ωT).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embT, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h1 : ∀ s t : Fin d ⊕ Unit, ∑ a', ∑ s', ∑ t', M (a, t) (a', t') * (1 : Matrix _ _ ℂ) s s' *
      ω (a', (s', t')) (a, (s, t)) = ∑ a', ∑ t', M (a, t) (a', t') * ω (a', (s, t')) (a, (s, t)) := by
    intro s t
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      apply Finset.sum_eq_zero
      intro t' _
      simp [Matrix.one_apply_ne (Ne.symm hs')]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [rot3 (fun s a' t' => M (a, t) (a', t') * ω (a', (s, t')) (a, (s, t)))]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun t' _ => ?_))
  rw [← Finset.mul_sum, hPT]

lemma embS_add (M N N' : _) : embS d M (N + N') = embS d M N + embS d M N' := by
  ext x y
  simp [embS, mul_add]

lemma embS_sub_left (M M' N : _) : embS d (M - M') N = embS d M N - embS d M' N := by
  ext x y
  simp [embS, sub_mul]

lemma embT_add (M N N' : _) : embT d M (N + N') = embT d M N + embT d M N' := by
  ext x y
  simp [embT, mul_add]

lemma embT_sub_left (M M' N : _) : embT d (M - M') N = embT d M N - embT d M' N := by
  ext x y
  simp [embT, sub_mul]

end TraceEmb

theorem main (n d : ℕ) (hd : 2 ≤ d) (m : Fin n → ℕ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : IsState σ) (S T : Finset (Fin n)) (hST : Disjoint S T) (lamS lamT ε : ℝ)
    (hlamS : 0 ≤ lamS ∧ lamS ≤ 1) (hlamT : 0 ≤ lamT ∧ lamT ≤ 1) (hε : 0 ≤ ε)
    (RS : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (RT : MatrixMap ((i : {i // i ∈ T}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hRS : IsChannel RS) (hRT : IsChannel RT)
    (hS : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RS) (marginal S σ)) (rhoLam d lamS) ≤ ε)
    (hT : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RT) (marginal T σ)) (rhoLam d lamT) ≤ ε) :
    (Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d)) *
        (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ))).re ≤
      2 * ε / (1 - 1 / (d : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  set ω := (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ) with hω
  set ωS := (MatrixMap.id (Fin d) ℂ ⊗ₖₘ RS) (marginal S σ) with hωS
  set ωT := (MatrixMap.id (Fin d) ℂ ⊗ₖₘ RT) (marginal T σ) with hωT
  have hCP2 : (RS ⊗ₖₘ RT).IsCompletelyPositive := hRS.1.kron hRT.1
  have hCP : (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hCP2
  have hm2 := marg2_psd S T σ hσ.1
  have hωpsd : ω.PosSemidef := hCP.IsPositive hm2
  have hωSpsd : ωS.PosSemidef :=
    (MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hRS.1).IsPositive
      (marg_psd S σ hσ.1)
  have hωTpsd : ωT.PosSemidef :=
    (MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hRT.1).IsPositive
      (marg_psd T σ hσ.1)
  have hωStr : ωS.trace = 1 := by
    rw [hωS, (MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hRS.2) (marginal S σ),
      marg_trace, hσ.2]
  have hωTtr : ωT.trace = 1 := by
    rw [hωT, (MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hRT.2) (marginal T σ),
      marg_trace, hσ.2]
  -- the single-subset bounds
  have haS : (MS d * ωS).trace.re ≤ ε := by
    have h1 : (MS d * ωS).trace = (MS d * (ωS - rhoLam d lamS)).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_MS_rho d hd1, sub_zero]
    rw [h1]
    exact (variational ωS (rhoLam d lamS) (MS d) hωSpsd.1 (rho_herm d lamS)
      (by rw [hωStr, rho_trace d hd1]) (MS_psd d hd1) (MS_compl_psd d hd1)).trans hS
  have haT : (MS d * ωT).trace.re ≤ ε := by
    have h1 : (MS d * ωT).trace = (MS d * (ωT - rhoLam d lamT)).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_MS_rho d hd1, sub_zero]
    rw [h1]
    exact (variational ωT (rhoLam d lamT) (MS d) hωTpsd.1 (rho_herm d lamT)
      (by rw [hωTtr, rho_trace d hd1]) (MS_psd d hd1) (MS_compl_psd d hd1)).trans hT
  have hPTS := PT_S S T hST σ RS RT hRT.2
  have hPTT := PT_T S T hST σ RS RT hRS.2
  have hbS : (embS d (MS d) 1 * ω).trace = (MS d * ωS).trace :=
    trace_embS_one d (MS d) ω ωS (fun a s a' s' => hPTS a a' s s')
  have hbT : (embT d (MS d) 1 * ω).trace = (MS d * ωT).trace :=
    trace_embT_one d (MS d) ω ωT (fun a t a' t' => hPTT a a' t t')
  have hcS : 0 ≤ (embS d (MS d) (1 - projC d) * ω).trace.re :=
    trace_mul_psd_nonneg _ _ (embS_psd d _ _ (MS_psd d hd1) (projC_compl_psd d)) hωpsd
  have hcT : 0 ≤ (embT d (MS d) (1 - projC d) * ω).trace.re :=
    trace_mul_psd_nonneg _ _ (embT_psd d _ _ (MS_psd d hd1) (projC_compl_psd d)) hωpsd
  set Q := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d) with hQ
  have hQS : Q = embS d (Pc d) (projC d) := Q_eq_S d
  have hQT : Q = embT d (Pc d) (projC d) := Q_eq_T d
  have hdS : embS d (MS d) 1 = (Q - embS d (Phi d) (projC d)) + embS d (MS d) (1 - projC d) := by
    rw [hQS, ← embS_sub_left, ← MS, ← embS_add, add_sub_cancel]
  have hdT : embT d (MS d) 1 = (Q - embT d (Phi d) (projC d)) + embT d (MS d) (1 - projC d) := by
    rw [hQT, ← embT_sub_left, ← MS, ← embT_add, add_sub_cancel]
  set r := (Q * ω).trace.re with hr
  set tS := (embS d (Phi d) (projC d) * ω).trace.re with htS
  set tT := (embT d (Phi d) (projC d) * ω).trace.re with htT
  have hS' : r - tS ≤ ε := by
    have := haS
    rw [← hbS, hdS, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re] at this
    linarith
  have hT' : r - tT ≤ ε := by
    have := haT
    rw [← hbT, hdT, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re] at this
    linarith
  -- the two-projection bound
  have h1H : (embS d (Phi d) 1)ᴴ = embS d (Phi d) 1 := by
    rw [embS_herm, Phi_herm, Matrix.conjTranspose_one]
  have h2H : (embT d (Phi d) 1)ᴴ = embT d (Phi d) 1 := by
    rw [embT_herm, Phi_herm, Matrix.conjTranspose_one]
  have h1I : embS d (Phi d) 1 * embS d (Phi d) 1 = embS d (Phi d) 1 := by
    rw [embS_mul, Phi_idem d hd1, Matrix.one_mul]
  have h2I : embT d (Phi d) 1 * embT d (Phi d) 1 = embT d (Phi d) 1 := by
    rw [embT_mul, Phi_idem d hd1, Matrix.one_mul]
  have hK := two_proj (embS d (Phi d) 1) (embT d (Phi d) 1) h1H h1I h2H h2I (1 / (d : ℝ))
    (by positivity) (overlap d hd1)
  set K := (((1 + 1 / (d : ℝ) : ℝ) : ℂ)) • (1 : Matrix (X3 d) (X3 d) ℂ) - embS d (Phi d) 1 -
    embT d (Phi d) 1 with hKdef
  have hQH : Qᴴ = Q := by
    rw [hQS, embS_herm, Pc_herm, projC_herm]
  have hQQ : Q * Q = Q := by
    rw [hQS, embS_mul, Pc_idem, projC_idem]
  have hQAQ : Q * embS d (Phi d) 1 * Q = embS d (Phi d) (projC d) := by
    rw [hQS, embS_mul, embS_mul, Pc_Phi d hd1, Phi_Pc d hd1, Matrix.mul_one, projC_idem]
  have hQBQ : Q * embT d (Phi d) 1 * Q = embT d (Phi d) (projC d) := by
    rw [hQT, embT_mul, embT_mul, Pc_Phi d hd1, Phi_Pc d hd1, Matrix.mul_one, projC_idem]
  have hQKQ : Q * K * Q = (((1 + 1 / (d : ℝ) : ℝ) : ℂ)) • Q - embS d (Phi d) (projC d) -
      embT d (Phi d) (projC d) := by
    rw [hKdef, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hQQ, hQAQ, hQBQ]
  have hQKQpsd : (Q * K * Q).PosSemidef := by
    have := hK.conjTranspose_mul_mul_same Q
    rwa [hQH] at this
  have he := trace_mul_psd_nonneg _ _ hQKQpsd hωpsd
  rw [hQKQ, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Complex.sub_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at he
  -- combine
  have hdpos : (0 : ℝ) < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  rw [le_div_iff₀ hdpos]
  have hrd : (1 + 1 / (d : ℝ)) * r - tS - tT ≥ 0 := he
  nlinarith

end AR
end DistMonogamy

open DistMonogamy
/-- Appendix A, bound on `r_ST`, arXiv:2607.08591v2, p. 6 (the quantity `r_ST` of Eq. (4),
p. 4). In the setting of Proposition 9 (`A = ℂ^d`, `d ≥ 2`; a state `σ_{A B_1 … B_n}`), let
`S`, `T` be disjoint subsets of `[n]` with channels `R_S : B_S → D_S`, `R_T : B_T → D_T`
(`D ≅ C ⊕ F`) and `λ_S, λ_T ∈ [0,1]`, `ϵ ≥ 0` such that
`½ ‖(id_A ⊗ R_S)(σ_{A B_S}) − ρ^{λ_S}‖₁ ≤ ϵ` and `½ ‖(id_A ⊗ R_T)(σ_{A B_T}) − ρ^{λ_T}‖₁ ≤ ϵ`.
Then the joint probability that both processed systems lie in their `C` subspaces,
`r_ST = Tr[(I_A ⊗ Π^S_C ⊗ Π^T_C) (id_A ⊗ R_S ⊗ R_T)(σ_{A B_S B_T})]`, satisfies
`r_ST ≤ 2ϵ/(1 − 1/d)`. -/
theorem solution (n d : ℕ) (hd : 2 ≤ d) (m : Fin n → ℕ)
    (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ)
    (hσ : IsState σ) (S T : Finset (Fin n)) (hST : Disjoint S T) (lamS lamT ε : ℝ)
    (hlamS : 0 ≤ lamS ∧ lamS ≤ 1) (hlamT : 0 ≤ lamT ∧ lamT ≤ 1) (hε : 0 ≤ ε)
    (RS : MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (RT : MatrixMap ((i : {i // i ∈ T}) → Fin (m i)) (Fin d ⊕ Unit) ℂ)
    (hRS : IsChannel RS) (hRT : IsChannel RT)
    (hS : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RS) (marginal S σ)) (rhoLam d lamS) ≤ ε)
    (hT : traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ RT) (marginal T σ)) (rhoLam d lamT) ≤ ε) :
    (Matrix.trace (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (projC d ⊗ₖ projC d)) *
        (MatrixMap.id (Fin d) ℂ ⊗ₖₘ (RS ⊗ₖₘ RT)) (marginal₂ S T σ))).re ≤
      2 * ε / (1 - 1 / (d : ℝ)) :=
  DistMonogamy.AR.main n d hd m σ hσ S T hST lamS lamT ε hlamS hlamT hε RS RT hRS hRT hS hT
