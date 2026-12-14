-- Prove2me | solution 1 for SymBreakQGT.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:47:20.388303+00:00
-- url     : https://prove2.me/submissions/788cdb06-d7e5-4c9e-a86a-22821c5e80f5

import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
open Matrix SymBreakQGT
open scoped ComplexOrder Topology ContDiff
open Filter
noncomputable section
namespace Fq
variable {d : Type} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ}

def J (q : ℝ) (ρ B : Matrix d d ℂ) :=
  (q : ℂ) • (ρ * B) + ((1 - q : ℝ) : ℂ) • (B * ρ)

def rot (h : ρ.IsHermitian) := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star h.eigenvectorUnitary)

lemma rot_apply (h : ρ.IsHermitian) (A : Matrix d d ℂ) (k l : d) :
    rot h A k l = eigEntry h A k l := by
  let U : Matrix d d ℂ := h.eigenvectorUnitary
  change (Uᴴ * A * (star (star h.eigenvectorUnitary) : ↥(unitary (Matrix d d ℂ))).val) k l = _
  rw [star_star, Matrix.mul_assoc]
  simp only [eigEntry, U, Matrix.mul_apply, Matrix.conjTranspose_apply, h.eigenvectorUnitary_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]

lemma rotJ (h : ρ.IsHermitian) (q : ℝ) (B : Matrix d d ℂ) (k l : d) :
    rot h (J q ρ B) k l =
      (mfq q (h.eigenvalues k) (h.eigenvalues l) : ℂ) * rot h B k l := by
  have hh : rot h ρ = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  rw [J, map_add, map_smul, map_smul, map_mul, map_mul, hh, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [mfq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma inner_rot (h : ρ.IsHermitian) (A B : Matrix d d ℂ) :
    (Aᴴ * B).trace = ∑ k, ∑ l, star (rot h A k l) * rot h B k l := by
  have tr (X : Matrix d d ℂ) : (rot h X).trace = X.trace := by
    let U := star h.eigenvectorUnitary
    change (U.val * X * (star U).val).trace = X.trace
    rw [Matrix.trace_mul_cycle, show (star U).val * U.val = 1 from U.property.1, Matrix.one_mul]
  rw [← tr, map_mul, show rot h Aᴴ = (rot h A)ᴴ from map_star (rot h) A, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma mfq_nn (hρ : ρ.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k l : d) :
    0 ≤ mfq q (hρ.isHermitian.eigenvalues k) (hρ.isHermitian.eigenvalues l) :=
  add_nonneg (mul_nonneg hq.1.le (hρ.eigenvalues_nonneg k))
    (mul_nonneg (sub_nonneg.mpr hq.2.le) (hρ.eigenvalues_nonneg l))

lemma input (hρ : ρ.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (B : Matrix d d ℂ) :
    fqForm q ρ (J q ρ B) (J q ρ B) = (Bᴴ * J q ρ B).trace := by
  rw [fqForm, dif_pos hρ.isHermitian, inner_rot hρ.isHermitian]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← rot_apply, rotJ]
  rcases (mfq_nn hρ hq k l).eq_or_lt with h|h
  · simp [← h]
  · rw [if_pos h, star_mul, Complex.star_def, Complex.conj_ofReal]
    field_simp

lemma output (hρ : ρ.PosSemidef) (q : ℝ) (A : Matrix d d ℂ) :
    ∃ X : Matrix d d ℂ, fqForm q ρ A A =
      2 * (Xᴴ * A).trace - (Xᴴ * J q ρ X).trace := by
  let h := hρ.isHermitian
  let Z : Matrix d d ℂ := .of fun k l =>
    if 0 < mfq q (h.eigenvalues k) (h.eigenvalues l) then
      rot h A k l / (mfq q (h.eigenvalues k) (h.eigenvalues l) : ℂ) else 0
  refine ⟨(rot h).symm Z, ?_⟩
  rw [fqForm, dif_pos h, inner_rot h, inner_rot h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← rot_apply, rotJ, StarAlgEquiv.apply_symm_apply]
  simp only [Z, Matrix.of_apply]
  split
  · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  · simp

end Fq

namespace Fq
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
  {ρ : Matrix d d ℂ} {E : Matrix d d ℂ →ₗ[ℂ] Matrix e e ℂ}

omit [DecidableEq d] [DecidableEq e] in
lemma blocks (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E)
    (K L : Matrix d d ℂ) :
    (fromBlocks (E (Kᴴ * ρ * K)) (E (Kᴴ * ρ * L))
      (E (Lᴴ * ρ * K)) (E (Lᴴ * ρ * L))).PosSemidef := by
  let D : Fin 2 → Matrix d d ℂ := ![K,L]
  let B : Matrix d (Fin 2 × d) ℂ := .of fun i j => D j.1 i j.2
  let f : e ⊕ e → Fin 2 × e := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  have h := (hE.1 2 _ (hρ.conjTranspose_mul_mul_same B)).submatrix f
  have hentry (a b : Fin 2) :
      Matrix.of (fun i j => (Bᴴ * ρ * B) (a,i) (b,j)) = (D a)ᴴ * ρ * D b := by
    ext i j
    simp only [B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  convert h using 1
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply, f, Sum.elim_inl, Sum.elim_inr,
      QAlgorithms.idTensorSuperop, Matrix.of_apply, hentry] <;> rfl

omit [DecidableEq e] in
lemma positive (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E) :
    (E ρ).PosSemidef := by
  have h := (blocks hρ hE 1 1).submatrix Sum.inl
  change (E ((1 : Matrix d d ℂ)ᴴ * ρ * 1)).PosSemidef at h
  simpa using h

omit [DecidableEq d] [DecidableEq e] in
lemma bound (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E)
    (K L : Matrix d d ℂ) (X Y : Matrix e e ℂ) :
    2 * (Xᴴ * E (Kᴴ * ρ * L) * Y).trace.re ≤
      (Xᴴ * E (Kᴴ * ρ * K) * X).trace.re + (Yᴴ * E (Lᴴ * ρ * L) * Y).trace.re := by
  have h := blocks hρ hE K L
  have he : E (Lᴴ * ρ * K) = (E (Kᴴ * ρ * L))ᴴ := by
    ext i j
    exact (h.isHermitian.apply (.inr i) (.inl j)).symm
  have hh := (Complex.nonneg_iff.mp
    (h.conjTranspose_mul_mul_same (fromRows X (-Y))).trace_nonneg).1
  have hr : (fromRows X (-Y))ᴴ = fromCols Xᴴ (-Yᴴ) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j => exact star_neg (Y j i)
  rw [Matrix.mul_assoc, hr, fromBlocks_mul_fromRows, fromCols_mul_fromRows, he] at hh
  have hs : (Yᴴ * (E (Kᴴ * ρ * L))ᴴ * X).trace.re =
      (Xᴴ * E (Kᴴ * ρ * L) * Y).trace.re := by
    conv => rhs; rw [← Complex.conj_re, ← Complex.star_def, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re, hs] at hh
  linarith


lemma combine {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ.PosSemidef)
    (hE : WildeQIT.EntBreaking.IsQuantumChannel E) (B : Matrix d d ℂ) (X : Matrix e e ℂ) :
    2 * (Xᴴ * E (J q ρ B)).trace.re ≤
      (Xᴴ * J q (E ρ) X).trace.re + (Bᴴ * J q ρ B).trace.re := by
  have h₁ := bound hρ hE 1 B X 1
  have h₂ := bound hρ hE Bᴴ 1 1 Xᴴ
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
    hE.2] at h₁ h₂
  rw [Matrix.trace_mul_comm (E (B * ρ)) Xᴴ, Matrix.trace_mul_cycle B ρ Bᴴ,
    Matrix.trace_mul_cycle X (E ρ) Xᴴ] at h₂
  simp only [J, map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left h₁ hq.1.le, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq.2.le)]

end Fq

open Fq

theorem Fq.contract {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Matrix d d ℂ) (hρ : IsState ρ)
    (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hℰ : WildeQIT.EntBreaking.IsQuantumChannel ℰ)
    (A : Matrix d d ℂ) (hA : ∃ B : Matrix d d ℂ, A = (q : ℂ) • (ρ * B) + ((1 - q : ℝ) : ℂ) • (B * ρ)) :
    (fqForm q (ℰ ρ) (ℰ A) (ℰ A)).re ≤ (fqForm q ρ A A).re := by
  obtain ⟨B,rfl⟩ := hA
  change (fqForm q (ℰ ρ) (ℰ (J q ρ B)) (ℰ (J q ρ B))).re ≤ (fqForm q ρ (J q ρ B) (J q ρ B)).re
  obtain ⟨X,hX⟩ := output (positive hρ.1 hℰ) q (ℰ (J q ρ B))
  rw [hX, input hρ.1 hq, Complex.sub_re, Complex.mul_re]
  norm_num
  linarith only [combine hq hρ.1 hℰ B X]

namespace Fq
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : ι → ℝ} {F : (ι → ℝ) → Matrix d d ℂ}

omit [DecidableEq d] [DecidableEq e] in
lemma tangent_map (h : DifferentiableAt ℝ (fun a i j => F a i j) θ)
    (E : Matrix d d ℂ →ₗ[ℂ] Matrix e e ℂ) (i : ι) :
    familyTangent (fun a => E (F a)) θ i = E (familyTangent F θ i) := by
  let L : (d → d → ℂ) →L[ℝ] (e → e → ℂ) := LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap.comp
      ((E.restrictScalars ℝ).comp (Matrix.ofLinearEquiv ℝ).toLinearMap))
  have hh := (L.hasFDerivAt.comp θ h.hasFDerivAt).fderiv
  exact congrArg (fun l => Matrix.of (l (Pi.single i 1))) hh

omit [DecidableEq d] in
lemma tangent_quad (h : DifferentiableAt ℝ (fun a i j => F a i j) θ)
    (hp : ∀ᶠ a in 𝓝 θ, (F a).PosSemidef) (v : d → ℂ) (hv : F θ *ᵥ v = 0) (i : ι) :
    star v ⬝ᵥ (familyTangent F θ i *ᵥ v) = 0 := by
  let L : (d → d → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => star v ⬝ᵥ (Matrix.of A *ᵥ v)
      map_add' := by
        intro A B
        change star v ⬝ᵥ ((Matrix.of A + Matrix.of B) *ᵥ v) = _
        rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by
        intro a A
        change star v ⬝ᵥ ((a • Matrix.of A) *ᵥ v) = _
        rw [Matrix.smul_mulVec, dotProduct_smul]
        rfl }
  let G := fun a i j => F a i j
  have hmin (p : ℂ →L[ℝ] ℝ) (pp : ∀ z : ℂ, 0 ≤ z → 0 ≤ p z) :
      p (star v ⬝ᵥ (familyTangent F θ i *ᵥ v)) = 0 := by
    have m : IsLocalMin ((p.comp L) ∘ G) θ := by
      filter_upwards [hp] with a ha
      change p (star v ⬝ᵥ (F θ *ᵥ v)) ≤ p (star v ⬝ᵥ (F a *ᵥ v))
      rw [hv, dotProduct_zero, map_zero]
      exact pp _ (ha.dotProduct_mulVec_nonneg v)
    have hm := m.hasFDerivAt_eq_zero ((p.comp L).hasFDerivAt.comp θ h.hasFDerivAt)
    exact DFunLike.congr_fun hm (Pi.single i 1)
  exact Complex.ext (hmin Complex.reCLM (fun _ hz => (Complex.nonneg_iff.mp hz).1))
    (hmin Complex.imCLM (fun _ hz => (Complex.nonneg_iff.mp hz).2.le))

omit [DecidableEq d] in
lemma tangent_pair (h : DifferentiableAt ℝ (fun a i j => F a i j) θ)
    (hp : ∀ᶠ a in 𝓝 θ, (F a).PosSemidef) (v w : d → ℂ) (hv : F θ *ᵥ v = 0)
    (hw : F θ *ᵥ w = 0) (i : ι) : star v ⬝ᵥ (familyTangent F θ i *ᵥ w) = 0 := by
  have hx (z : ℂ) := tangent_quad h hp (v + z • w)
    (by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw]) i
  simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, tangent_quad h hp v hv i,
    tangent_quad h hp w hw i, smul_eq_mul, mul_zero, add_zero, zero_add] at hx
  have h1 := hx 1
  have h2 := hx Complex.I
  simp only [star_one, one_mul, Complex.star_def, Complex.conj_I, neg_mul] at h1 h2
  rw [add_comm, ← sub_eq_add_neg, ← mul_sub] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
  linear_combination (h1 + h3) / 2

lemma tangent_range (h : DifferentiableAt ℝ (fun a i j => F a i j) θ)
    (hp : ∀ᶠ a in 𝓝 θ, (F a).PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : ι) :
    ∃ B, familyTangent F θ i = J q (F θ) B := by
  have hρ := hp.self_of_nhds
  let H := hρ.isHermitian
  let Z : Matrix d d ℂ := .of fun k l =>
    rot H (familyTangent F θ i) k l / (mfq q (H.eigenvalues k) (H.eigenvalues l) : ℂ)
  refine ⟨(rot H).symm Z, (rot H).injective ?_⟩
  change rot H (familyTangent F θ i) = rot H (J q (F θ) ((rot H).symm Z))
  ext k l
  rw [rotJ, StarAlgEquiv.apply_symm_apply]
  simp only [Z, Matrix.of_apply]
  by_cases hm : mfq q (H.eigenvalues k) (H.eigenvalues l) = 0
  · have hk : H.eigenvalues k = 0 := by
      unfold mfq at hm
      exact (mul_eq_zero.mp (show q * H.eigenvalues k = 0 by
        linarith only [hm, mul_nonneg hq.1.le (hρ.eigenvalues_nonneg k),
          mul_nonneg (sub_nonneg.mpr hq.2.le) (hρ.eigenvalues_nonneg l)])).resolve_left hq.1.ne'
    have hl : H.eigenvalues l = 0 := by
      simp only [mfq, hk, mul_zero, zero_add] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_pos.mpr hq.2).ne'
    rw [hm, Complex.ofReal_zero, zero_mul, rot_apply, eigEntry]
    exact tangent_pair h hp _ _ (by rw [H.mulVec_eigenvectorBasis, hk, zero_smul])
      (by rw [H.mulVec_eigenvectorBasis, hl, zero_smul]) i
  · exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm)).symm
end Fq

namespace Fq
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
  {ι : Type*} [Fintype ι] {ρ : Matrix d d ℂ}

lemma adj (h : ρ.IsHermitian) (q : ℝ) (A B : Matrix d d ℂ) :
    star (fqForm q ρ A B) = fqForm q ρ B A := by
  simp only [fqForm, dif_pos h, star_sum, apply_ite star, star_zero, star_div₀,
    star_mul, Complex.conj_conj, Complex.star_def, Complex.conj_ofReal]

lemma linear (h : ρ.IsHermitian) (q : ℝ) (A : Matrix d d ℂ) (T : ι → Matrix d d ℂ)
    (z : ι → ℂ) :
    fqForm q ρ A (∑ i, z i • T i) = ∑ i, z i * fqForm q ρ A (T i) := by
  simp only [fqForm, dif_pos h, ← rot_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k => ∑ l, z i *
    (if 0 < mfq q (h.eigenvalues k) (h.eigenvalues l) then
        star (rot h A k l) * rot h (T i) k l / (mfq q (h.eigenvalues k) (h.eigenvalues l) : ℂ)
     else 0))]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  split
  · simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp

omit [Fintype ι] in
lemma herm (h : ρ.IsHermitian) (q : ℝ) (T : ι → Matrix d d ℂ) : (fqQFI q ρ T).IsHermitian := by
  ext i j
  exact adj h q (T j) (T i)

lemma eval (h : ρ.IsHermitian) (q : ℝ) (T : ι → Matrix d d ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ (fqQFI q ρ T *ᵥ z) =
      fqForm q ρ (∑ i, z i • T i) (∑ i, z i • T i) := by
  rw [← adj h q, linear h, star_sum]
  unfold dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, adj h, linear h, mul_comm _ (star (z i))]
  simp only [Pi.star_apply, fqQFI, Matrix.of_apply, dotProduct, mul_comm (z _) _]

lemma fisher (hρ : IsState ρ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (T : ι → Matrix d d ℂ) (ht : ∀ i, ∃ B, T i = J q ρ B)
    (E : Matrix d d ℂ →ₗ[ℂ] Matrix e e ℂ) (hE : WildeQIT.EntBreaking.IsQuantumChannel E) :
    (fqQFI q ρ T - fqQFI q (E ρ) (fun i => E (T i))).PosSemidef := by
  have h := hρ.1.isHermitian
  have h' := (positive hρ.1 hE).isHermitian
  have hh := (herm h q T).sub (herm h' q (fun i => E (T i)))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun z =>
    Complex.nonneg_iff.mpr ⟨?_, (hh.im_star_dotProduct_mulVec_self z).symm⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, eval h, eval h', Complex.sub_re, sub_nonneg]
  choose B hB using ht
  have hx : (∑ i, z i • T i) = J q ρ (∑ i, z i • B i) := by
    simp only [hB, J, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> exact smul_comm _ _ _
  simpa only [map_sum, map_smul] using
    contract q hq ρ hρ E hE _ ⟨_,hx⟩
end Fq

namespace Fq
variable {d : Type} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ} {ι : Type*}

lemma weight {q x y : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qgtWeight q x y = if 0 < mfq q x y then q * (1-q) / mfq q x y else 0 := by
  have h : 0 < q := hq.1
  have h' : 0 < 1 - q := sub_pos.mpr hq.2
  unfold qgtWeight mfq
  rcases hx.eq_or_lt with rfl|hx
  · rcases hy.eq_or_lt with rfl|hy
    · simp
    · simp [hy, mul_pos h' hy]
      field_simp
  · rcases hy.eq_or_lt with rfl|hy
    · simp [hx, mul_pos h hx]
      field_simp
    · rw [if_pos hx, if_pos hy, if_pos (by positivity)]

lemma qgt_eq (hρ : ρ.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (T : ι → Matrix d d ℂ) : QGT q ρ T = (q * (1 - q)) • fqQFI q ρ T := by
  ext i j
  simp only [QGT, fqQFI, fqForm, dif_pos hρ.isHermitian, Matrix.of_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [weight hq (hρ.eigenvalues_nonneg k) (hρ.eigenvalues_nonneg l)]
  split
  · rw [Complex.ofReal_div]
    ring
  · simp

lemma cont_weight {x y : ℝ} : ContinuousOn (fun q => qgtWeight q x y) (Set.Icc 0 1) := by
  unfold qgtWeight
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · simp only [if_pos hx, if_pos hy]
      apply ContinuousOn.div
      · fun_prop
      · unfold mfq
        fun_prop
      · intro q hq
        have h₀ := hq.1
        have h₁ := sub_nonneg.mpr hq.2
        apply ne_of_gt
        unfold mfq
        rcases h₀.eq_or_lt with rfl|hq'
        · simpa using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos hq' hx) (mul_nonneg h₁ hy.le)
    · simp only [if_pos hx, if_neg hy]
      fun_prop
  · simp only [if_neg hx]
    by_cases hy : 0 < y
    · simp only [if_pos hy]
      fun_prop
    · simp only [if_neg hy]
      fun_prop

lemma qgt_cont (h : ρ.IsHermitian) (T : ι → Matrix d d ℂ) (i j : ι) :
    ContinuousOn (fun q => QGT q ρ T i j) (Set.Icc 0 1) := by
  simp only [QGT, dif_pos h, Matrix.of_apply]
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
  exact (Complex.continuous_ofReal.comp_continuousOn cont_weight).mul continuousOn_const

lemma qgt_herm (h : ρ.IsHermitian) (T : ι → Matrix d d ℂ) (q : ℝ) :
    (QGT q ρ T).IsHermitian := by
  ext i j
  simp only [QGT, dif_pos h, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma closed_psd [Fintype ι] (D : ℝ → Matrix ι ι ℂ) (hh : ∀ q, (D q).IsHermitian)
    (hc : ∀ i j, ContinuousOn (fun q => D q i j) (Set.Icc 0 1))
    (hp : ∀ q ∈ Set.Ioo (0 : ℝ) 1, (D q).PosSemidef) :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, (D q).PosSemidef := by
  intro q hq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hh q) fun z =>
    Complex.nonneg_iff.mpr ⟨?_, ((hh q).im_star_dotProduct_mulVec_self z).symm⟩
  have ct : ContinuousOn (fun r => star z ⬝ᵥ (D r *ᵥ z)) (Set.Icc 0 1) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact continuousOn_finsetSum _ fun j _ => (hc i j).mul continuousOn_const
  have cl := isClosed_Icc.isClosed_le (continuousOn_const (c := (0 : ℝ)))
    (Complex.continuous_re.comp_continuousOn ct)
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {r | r ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ (star z ⬝ᵥ D r *ᵥ z).re} :=
    fun r hr => ⟨⟨hr.1.le,hr.2.le⟩, (Complex.nonneg_iff.mp ((hp r hr).dotProduct_mulVec_nonneg z)).1⟩
  exact (closure_minimal hs cl (by rw [closure_Ioo zero_ne_one]; exact hq : q ∈ closure (Set.Ioo (0 : ℝ) 1))).2
end Fq


theorem solution {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ)
    (ρθ : (ι → ℝ) → Matrix d d ℂ)
    (hsmooth : ContDiffOn ℝ ∞ (fun θ (i j : d) => ρθ θ i j) Θ)
    (hstate : ∀ θ ∈ Θ, IsState (ρθ θ))
    (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hℰ : WildeQIT.EntBreaking.IsQuantumChannel ℰ) :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Θ,
      (fqQFI q (ρθ θ) (familyTangent ρθ θ) -
        fqQFI q (ℰ (ρθ θ)) (familyTangent (fun θ' => ℰ (ρθ θ')) θ)).PosSemidef) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Θ,
      (QGT q (ρθ θ) (familyTangent ρθ θ) -
        QGT q (ℰ (ρθ θ)) (familyTangent (fun θ' => ℰ (ρθ θ')) θ)).PosSemidef) := by
  have hf (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : ι → ℝ) (hθ : θ ∈ Θ) :
      (fqQFI q (ρθ θ) (familyTangent ρθ θ) -
        fqQFI q (ℰ (ρθ θ)) (familyTangent (fun θ' => ℰ (ρθ θ')) θ)).PosSemidef := by
    have hd := ((hsmooth.differentiableOn (by simp)) θ hθ).differentiableAt (hΘ.mem_nhds hθ)
    have hp : ∀ᶠ a in 𝓝 θ, (ρθ a).PosSemidef := by
      filter_upwards [hΘ.mem_nhds hθ] with a ha using (hstate a ha).1
    rw [show familyTangent (fun θ' => ℰ (ρθ θ')) θ = (fun i => ℰ (familyTangent ρθ θ i))
        from funext (tangent_map (F := ρθ) hd ℰ)]
    exact fisher (hstate θ hθ) hq _ (tangent_range hd hp hq) ℰ hℰ
  refine ⟨hf, fun q hq θ hθ => ?_⟩
  have hp := (hstate θ hθ).1
  have hp' := positive hp hℰ
  let T := familyTangent ρθ θ
  let T' := familyTangent (fun θ' => ℰ (ρθ θ')) θ
  let D := fun s => QGT s (ρθ θ) T - QGT s (ℰ (ρθ θ)) T'
  refine closed_psd D (fun s => (qgt_herm hp.isHermitian T s).sub (qgt_herm hp'.isHermitian T' s))
    (fun i j => (qgt_cont hp.isHermitian T i j).sub (qgt_cont hp'.isHermitian T' i j)) ?_ q hq
  intro s hs
  dsimp only [D]
  rw [qgt_eq hp hs, qgt_eq hp' hs, ← smul_sub]
  exact (hf s hs θ hθ).smul (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
