-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P12.corollary_6_8
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:58:06.735802+00:00
-- url     : https://prove2.me/submissions/8443cba1-b991-4b08-a248-b8bcffc3178d

import Definitions.hex_f9.hex_f1.Def_QAlgorithms_Papers_Independent_Support50_P12

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr LE logNonnegativeExtended)
open QAlgorithms.Papers.Independent.Frontier18.P17 (hs res)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Next46.P23 (Supports)
open QAlgorithms.Papers.Independent.Support50.P12

namespace ChernoffRepresentation

attribute [local instance] Classical.propDecidable

variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]

private def blockSum (P : κ → Mat I) (x : κ → ℂ) : Mat I := ∑ i, x i • P i

omit [DecidableEq I] in
private theorem blocks_mul (P : κ → Mat I)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (x y : κ → ℂ) :
    blockSum P x * blockSum P y = blockSum P (x * y) := by
  unfold blockSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hP, Pi.mul_apply]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul, mul_comm (y i) (x i)]

private def blockHom (P : κ → Mat I) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hsum : ∑ i, P i = 1) :
    (κ → ℂ) →⋆ₐ[ℂ] Mat I where
  toFun := blockSum P
  map_one' := by simpa [blockSum] using hsum
  map_mul' x y := (blocks_mul P (fun i j => by
    split_ifs with h
    · subst j; exact (hP i).isIdempotentElem.eq
    · exact horth i j h) x y).symm
  map_zero' := by simp [blockSum]
  map_add' x y := by simp [blockSum, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change (∑ i, c • P i) = algebraMap ℂ (Mat I) c
    rw [← Finset.smul_sum, hsum, Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    change (∑ i, (star (x i)) • P i) = star (∑ i, x i • P i)
    rw [star_sum]
    simp only [star_smul, (hP _).isSelfAdjoint.star_eq]

/-- A unital orthogonal family computes the spectral calculus coefficient by coefficient. -/
private theorem cfc_blocks (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (f : ℝ → ℝ) (x : κ → ℝ) :
    cfc f (φ (fun i => (x i : ℂ))) = φ (fun i => (f (x i) : ℂ)) := by
  let z : κ → ℂ := fun i => (x i : ℂ)
  have hz : IsSelfAdjoint z := by ext i; simp [z]
  let S := spectrum ℝ (φ z) ∪ Set.range x
  have hS : S.Finite := (φ z).finite_real_spectrum.union (Set.finite_range x)
  let p := Lagrange.interpolate hS.toFinset id f
  have hp : Set.EqOn p.eval f S := by
    intro y hy
    exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hy)
  change cfc f (φ z) = _
  rw [← cfc_congr (hp.mono subset_union_left), cfc_polynomial _ _ (hz.map φ)]
  have he := Polynomial.aeval_algHom_apply (φ.restrictScalars ℝ).toAlgHom z p
  change p.aeval (φ z) = φ (p.aeval z) at he
  rw [he]
  congr 1
  funext i
  rw [Polynomial.aeval_pi_apply₂, show z i = algebraMap ℝ ℂ (x i) from rfl,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact congrArg Complex.ofReal (hp (subset_union_right (mem_range_self i)))

private def indicator (a x : ℝ) : ℝ := if x = a then 1 else 0

omit [DecidableEq I] in
private theorem projection_congr {E F : Submodule ℂ (EuclideanSpace ℂ I)}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection] (h : E = F) :
    E.starProjection = F.starProjection := by subst F; rfl

omit [Fintype κ] in
private theorem projector_blocks (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x : κ → ℝ) (a : ℝ) :
    QAlgorithms.spectralProjector (φ (fun i => (x i : ℂ))) a =
      φ (fun i => (indicator a (x i) : ℂ)) := by
  let H := φ (fun i => (x i : ℂ))
  let E := φ (fun i => (indicator a (x i) : ℂ))
  let S := φ (fun i => ((x i - a : ℝ)⁻¹ : ℂ))
  let M := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hE : IsStarProjection E := by
    refine ⟨?_, ?_⟩
    · change E * E = E
      simp only [E, ← map_mul]
      congr 1
      ext i
      simp only [Pi.mul_apply, indicator]
      split_ifs <;> norm_num
    · change star E = E
      simp only [E, ← map_star]
      congr 1
      ext i
      simp
  have hshift : H - (a : ℂ) • 1 = φ (fun i => ((x i - a : ℝ) : ℂ)) := by
    simp only [H, Complex.ofReal_sub]
    change φ _ - (a : ℂ) • 1 = φ ((fun i => (x i : ℂ)) - algebraMap ℂ (κ → ℂ) (a : ℂ))
    rw [map_sub, AlgHomClass.commutes φ, Algebra.algebraMap_eq_smul_one]
  have hleft : S * (H - (a : ℂ) • 1) = 1 - E := by
    rw [hshift]
    simp only [S, E, ← map_mul, ← map_one φ, ← map_sub]
    congr 1
    ext i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, indicator]
    by_cases h : x i = a
    · simp [h]
    · have hn : (x i : ℂ) - (a : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr h
      simpa [h] using inv_mul_cancel₀ hn
  have hright : (H - (a : ℂ) • 1) * E = 0 := by
    rw [hshift]
    simp only [E, ← map_mul, ← map_zero φ]
    congr 1
    ext i
    simp only [Pi.mul_apply, Pi.zero_apply, indicator]
    by_cases h : x i = a <;> simp [h]
  have hid : M E * M E = M E := by rw [← map_mul, hE.isIdempotentElem.eq]
  have hproj : IsStarProjection (M E) := ⟨hid, hE.isSelfAdjoint.map M⟩
  have heig : Module.End.eigenspace (M H : _ →ₗ[ℂ] _) (a : ℂ) = (M E).range := by
    ext v
    rw [Module.End.mem_eigenspace_iff]
    change M H v = (a : ℂ) • v ↔ ∃ w, M E w = v
    have hshift' (w : EuclideanSpace ℂ I) : M (H - (a : ℂ) • 1) w = M H w - (a : ℂ) • w := by
      simp only [map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self]
    constructor
    · intro hv
      have hv' : M (H - (a : ℂ) • 1) v = 0 := by rw [hshift', hv, sub_self]
      have hs := congrArg (fun X => M X v) hleft
      rw [map_mul, mul_apply_eq_comp, hv', map_zero] at hs
      simp only [map_sub, map_one, _root_.sub_apply, one_apply_eq_self] at hs
      exact ⟨v, (sub_eq_zero.mp hs.symm).symm⟩
    · rintro ⟨w, rfl⟩
      have hs := congrArg (fun X => M X w) hright
      simp only [map_mul, mul_apply_eq_comp, map_zero,
        _root_.zero_apply, hshift'] at hs
      exact sub_eq_zero.mp hs
  obtain ⟨_, hM⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  apply Matrix.toEuclideanLin.injective
  unfold QAlgorithms.spectralProjector QAlgorithms.eigenProjection
  simp only [LinearEquiv.apply_symm_apply, iSup_singleton]
  change (((Module.End.eigenspace (M H : _ →ₗ[ℂ] _) (a : ℂ)).starProjection :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) : _ →ₗ[ℂ] _) = Matrix.toEuclideanLin E
  rw [projection_congr heig, ← hM]
  rfl

private theorem mem_spec_iff {X : Mat I} (hX : X.IsHermitian) (a : ℝ) :
    a ∈ spec X ↔ a ∈ spectrum ℝ X := by
  rw [spec, dif_pos hX, hX.spectrum_real_eq_range_eigenvalues]
  simp

private theorem coeff_mem_spec {P : κ → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hsum : ∑ i, P i = 1)
    (x : κ → ℝ) (i : κ) (hi : P i ≠ 0) :
    x i ∈ spec (blockHom P hP horth hsum (fun j => (x j : ℂ))) := by
  let φ := blockHom P hP horth hsum
  let X := φ (fun j => (x j : ℂ))
  have hself : IsSelfAdjoint (fun j => (x j : ℂ)) := by ext j; simp
  have hX : X.IsHermitian := (hself.map φ : IsSelfAdjoint X)
  change x i ∈ spec X
  rw [mem_spec_iff hX]
  by_contra hnot
  have hz : cfc (indicator (x i)) X = 0 := by
    rw [← cfc_zero ℝ X]
    exact cfc_congr fun a ha => if h : a = x i then (hnot (h ▸ ha)).elim else if_neg h
  change cfc (indicator (x i)) (φ (fun j => (x j : ℂ))) = 0 at hz
  rw [cfc_blocks] at hz
  have himage : φ (fun j => (indicator (x i) (x j) : ℂ)) * P i = P i := by
    change blockSum P _ * P i = P i
    rw [blockSum, Finset.sum_mul, Finset.sum_eq_single i]
    · simp [indicator, (hP i).isIdempotentElem.eq]
    · intro j _ hji
      simp [horth j i hji]
    · simp
  rw [hz, zero_mul] at himage
  exact hi himage.symm

/-- The two spectral sums retain exactly the coefficients corresponding to each block. -/
private theorem modular_blocks {P : κ → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hsum : ∑ i, P i = 1)
    (f : ℝ → ℝ) (x y z : κ → ℝ) :
    let φ := blockHom P hP horth hsum
    modular f (φ (fun i => (x i : ℂ))) (φ (fun i => (y i : ℂ))) (φ (fun i => (z i : ℂ))) =
      φ (fun i => ((f (x i / y i) * z i : ℝ) : ℂ)) := by
  intro φ
  let X := φ (fun i => (x i : ℂ))
  let Y := φ (fun i => (y i : ℂ))
  let Z := φ (fun i => (z i : ℂ))
  change modular f X Y Z = _
  have term (a b : ℝ) :
      (f (a / b) : ℂ) • (QAlgorithms.spectralProjector X a * Z * QAlgorithms.spectralProjector Y b) =
      φ (fun i => if a = x i then if b = y i then (f (a / b) : ℂ) * (z i : ℂ) else 0 else 0) := by
    unfold X Y Z
    rw [projector_blocks, projector_blocks, ← map_mul, ← map_mul, ← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, indicator]
    by_cases hax : a = x i
    · by_cases hby : b = y i
      · simp [hax, hby]
      · simp [hax, hby, Ne.symm hby]
    · simp [hax, Ne.symm hax]
  unfold modular
  simp_rw [term, ← map_sum]
  change blockSum P _ = blockSum P _
  unfold blockSum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : P i = 0
  · simp [hi]
  have hx : x i ∈ spec X := coeff_mem_spec hP horth hsum x i hi
  have hy : y i ∈ spec Y := coeff_mem_spec hP horth hsum y i hi
  congr 1
  simp only [Finset.sum_apply, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    hx, hy, if_true, Complex.ofReal_mul]

omit [DecidableEq I] in
private theorem hs_trace (X Y : Mat I) : hs X Y = (Xᴴ * Y).trace := by
  rw [hs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Matrix.trace]
  simp only [res, WithLp.ofLp_toLp, Pi.star_apply, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

omit [DecidableEq I] in
private theorem tr_blocks (P : κ → Mat I) (x : κ → ℝ) :
    tr (blockSum P (fun i => (x i : ℂ))) = ∑ i, x i * tr (P i) := by
  simp only [tr, blockSum, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
    Complex.re_ofReal_mul]

omit [DecidableEq I] in
private theorem tr_pos_of_psd {P : Mat I} (hP : P.PosSemidef) (hp : P ≠ 0) : 0 < tr P := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hP.trace_nonneg
  refine lt_of_le_of_ne hre (fun h => hp (hP.trace_eq_zero_iff.mp ?_))
  exact Complex.ext h.symm him.symm

private def realBlocks (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x : κ → ℝ) : Mat I :=
  φ (fun i => (x i : ℂ))

omit [Fintype κ] in
private theorem realBlocks_mul (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x y : κ → ℝ) :
    realBlocks φ x * realBlocks φ y = realBlocks φ (fun i => x i * y i) := by
  rw [realBlocks, realBlocks, realBlocks, ← map_mul]
  congr 1
  funext i
  simp

omit [Fintype κ] in
private theorem realBlocks_hermitian (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x : κ → ℝ) :
    (realBlocks φ x).IsHermitian := by
  have hx : IsSelfAdjoint (fun i => (x i : ℂ)) := by ext i; simp
  exact hx.map φ

omit [Fintype κ] in
private theorem supports_blocks (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x y : κ → ℝ)
    (hsupp : ∀ i, y i = 0 → x i = 0) : Supports (realBlocks φ x) (realBlocks φ y) := by
  have hxy : realBlocks φ (fun i => x i / y i) * realBlocks φ y = realBlocks φ x := by
    rw [realBlocks_mul]
    congr 1
    funext i
    by_cases hy : y i = 0
    · simp [hy, hsupp i hy]
    · exact div_mul_cancel₀ _ hy
  intro v hv
  rw [← hxy, ← mulVec_mulVec, hv, mulVec_zero]

private theorem power_blocks (φ : (κ → ℂ) →⋆ₐ[ℂ] Mat I) (x : κ → ℝ) (s : ℝ) :
    supportPower (realBlocks φ x) s = realBlocks φ (fun i => supportScalarPower s (x i)) :=
  cfc_blocks φ _ x

private theorem div_blocks {P : κ → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hsum : ∑ i, P i = 1)
    (f : ℝ → ℝ) (x y : κ → ℝ) (hy : ∀ i, 0 ≤ y i) (hsupp : ∀ i, y i = 0 → x i = 0) :
    let φ := blockHom P hP horth hsum
    div f (realBlocks φ x) (realBlocks φ y) =
      ((∑ i, (y i * f (x i / y i)) * tr (P i)) : ℝ) := by
  intro φ
  have hsup := supports_blocks φ x y hsupp
  simp only [div, hsup, if_true, quasi, power_blocks, EReal.coe_eq_coe_iff]
  let z i := supportScalarPower (1 / 2) (y i)
  change (hs (realBlocks φ z) (modular f (realBlocks φ x) (realBlocks φ y) (realBlocks φ z))).re = _
  have hmod : modular f (realBlocks φ x) (realBlocks φ y) (realBlocks φ z) =
      realBlocks φ (fun i => f (x i / y i) * z i) := modular_blocks hP horth hsum f x y z
  rw [hmod, hs_trace, (realBlocks_hermitian φ z).eq, realBlocks_mul]
  change tr (blockSum P (fun i => ((z i * (f (x i / y i) * z i) : ℝ) : ℂ))) = _
  rw [tr_blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : z i * z i = y i := by
    by_cases h : y i = 0
    · simp [z, supportScalarPower, h]
    · simp only [z, supportScalarPower, if_neg h]
      change y i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) = y i
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hy i)]
  rw [show z i * (f (x i / y i) * z i) = (z i * z i) * f (x i / y i) by ring, hz]

private def pad (P : Fin 3 → Mat I) : Option (Fin 3) → Mat I
  | none => 1 - ∑ i, P i
  | some i => P i

omit [DecidableEq I] in
private theorem orthogonal_sum_proj (P : Fin 3 → Mat I) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    IsStarProjection (∑ i, P i) ∧ (∀ i, (∑ j, P j) * P i = P i) ∧
      (∀ i, P i * (∑ j, P j) = P i) := by
  have hleft (i : Fin 3) : (∑ j, P j) * P i = P i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (hP i).isIdempotentElem.eq
    · exact fun j _ hj => horth j i hj
    · simp
  have hright (i : Fin 3) : P i * (∑ j, P j) = P i := by
    simpa only [star_mul, star_sum, (hP _).isSelfAdjoint.star_eq] using congrArg star (hleft i)
  refine ⟨⟨?_, ?_⟩, hleft, hright⟩
  · change (∑ j, P j) * (∑ j, P j) = ∑ j, P j
    rw [Finset.mul_sum]
    simp only [hleft]
  · change star (∑ j, P j) = ∑ j, P j
    simp only [star_sum, (hP _).isSelfAdjoint.star_eq]

private theorem pad_proj {P : Fin 3 → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (i : Option (Fin 3)) : IsStarProjection (pad P i) :=
  match i with
  | none => (orthogonal_sum_proj P hP horth).1.one_sub
  | some j => hP j

private theorem pad_orth {P : Fin 3 → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (i j : Option (Fin 3)) (hij : i ≠ j) :
    pad P i * pad P j = 0 := by
  obtain ⟨_, hleft, hright⟩ := orthogonal_sum_proj P hP horth
  cases i <;> cases j
  · exact (hij rfl).elim
  · simp [pad, sub_mul, hleft]
  · simp [pad, mul_sub, hright]
  · exact horth _ _ (fun h => hij (congrArg some h))

omit [Fintype I] in
private theorem pad_sum (P : Fin 3 → Mat I) : ∑ i, pad P i = 1 := by
  rw [Fintype.sum_option]
  simp [pad]

private def padHom (P : Fin 3 → Mat I) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) : (Option (Fin 3) → ℂ) →⋆ₐ[ℂ] Mat I :=
  blockHom (pad P) (pad_proj hP horth) (pad_orth hP horth) (pad_sum P)

private def coefficients (P : Fin 3 → Mat I) (p : Fin 3 → ℝ) : Option (Fin 3) → ℝ
  | none => 0
  | some i => p i / tr (P i)

private def density (P : Fin 3 → Mat I) (p : Fin 3 → ℝ) : Mat I :=
  blockSum (pad P) (fun i => (coefficients P p i : ℂ))

private theorem density_expansion (P : Fin 3 → Mat I) (p : Fin 3 → ℝ) :
    density P p = ∑ i, (p i / tr (P i)) • P i := by
  simp [density, blockSum, Fintype.sum_option, pad, coefficients]

private theorem isDensity (A : Alg I) {P : Fin 3 → Mat I} (hmem : ∀ i, P i ∈ A)
    (hP : ∀ i, IsStarProjection (P i)) (htr : ∀ i, 0 < tr (P i))
    {p : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : AlgebraDensity A (density P p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [density_expansion]
    exact sum_mem (fun i _ => A.smul_mem (hmem i) ((p i / tr (P i) : ℝ) : ℂ))
  · rw [density_expansion]
    exact posSemidef_sum _ fun i _ => (hP i).nonneg.posSemidef.smul (div_nonneg (hp i) (htr i).le)
  · rw [density, tr_blocks, Fintype.sum_option]
    simpa [coefficients, pad, div_mul_cancel₀ _ (htr _).ne'] using hp1

private theorem classicalDiv {P : Fin 3 → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (htr : ∀ i, 0 < tr (P i))
    (f : ℝ → ℝ) {p q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    div f (density P p) (density P q) = ((∑ i, q i * f (p i / q i)) : ℝ) := by
  let φ := padHom P hP horth
  change div f (realBlocks φ (coefficients P p)) (realBlocks φ (coefficients P q)) = _
  have hy (i : Option (Fin 3)) : 0 ≤ coefficients P q i := by
    cases i with
    | none => exact le_rfl
    | some i => exact div_nonneg (hq i) (htr i).le
  have hs (i : Option (Fin 3)) : coefficients P q i = 0 → coefficients P p i = 0 := by
    cases i with
    | none => intro _; rfl
    | some i =>
      simp only [coefficients, div_eq_zero_iff, (htr i).ne', or_false]
      exact hsupp i
  have hf := div_blocks (pad_proj hP horth) (pad_orth hP horth) (pad_sum P)
    f (coefficients P p) (coefficients P q) hy hs
  change div f (realBlocks φ (coefficients P p)) (realBlocks φ (coefficients P q)) = _ at hf
  rw [hf, Fintype.sum_option]
  simp only [coefficients, zero_mul, zero_add, pad]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_div_div_cancel_right₀ (htr i).ne', mul_right_comm, div_mul_cancel₀ _ (htr i).ne']

/-- Normalizing each projection cancels its multiplicity in the overlap. -/
private theorem classicalOverlap {P : Fin 3 → Mat I} (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (htr : ∀ i, 0 < tr (P i))
    {p q : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ) :
    tr (supportPower (density P p) s * supportPower (density P q) (1 - s)) =
      ∑ i, if p i = 0 ∨ q i = 0 then 0 else q i * (p i / q i) ^ s := by
  let φ := padHom P hP horth
  change tr (supportPower (realBlocks φ (coefficients P p)) s *
    supportPower (realBlocks φ (coefficients P q)) (1 - s)) = _
  rw [power_blocks, power_blocks, realBlocks_mul]
  change tr (blockSum (pad P) (fun i => ((supportScalarPower s (coefficients P p i) *
    supportScalarPower (1 - s) (coefficients P q i) : ℝ) : ℂ))) = _
  rw [tr_blocks, Fintype.sum_option]
  simp only [coefficients, pad, supportScalarPower, if_true, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := htr i
  simp only [div_eq_zero_iff, ht.ne', or_false]
  by_cases hp0 : p i = 0
  · simp [hp0]
  by_cases hq0 : q i = 0
  · simp [hq0]
  simp only [hp0, hq0, or_self, if_false]
  have hqpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hq0)
  change (p i / tr (P i)) ^ s * (q i / tr (P i)) ^ (1 - s) * tr (P i) = _
  rw [Real.rpow_sub (div_pos hqpos ht), Real.rpow_one,
    Real.div_rpow (hp i) ht.le, Real.div_rpow (hq i) ht.le,
    Real.div_rpow (hp i) (hq i)]
  field_simp [(Real.rpow_pos_of_pos ht s).ne', (Real.rpow_pos_of_pos hqpos s).ne']

private theorem chernoff_eq_min {X Y : Mat I} {m : ℝ} (hm : 0 < m)
    (hmin : ∀ s : ℝ, 0 ≤ s → s < 1 → m ≤ tr (supportPower X s * supportPower Y (1 - s)))
    (heq : tr (supportPower X 0 * supportPower Y (1 - 0)) = m) :
    chernoff X Y = -logNonnegativeExtended m := by
  unfold chernoff
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨s, hs, hs1, rfl⟩
    have h := hmin s hs hs1
    simp only [EReal.neg_le_neg_iff, logOverlap, logNonnegativeExtended, if_pos (hm.trans_le h),
      if_pos hm, EReal.coe_le_coe_iff]
    exact Real.log_le_log hm h
  · apply le_sSup
    exact ⟨0, le_rfl, zero_lt_one, by rw [logOverlap, heq]⟩

private theorem scalarJensen {f : ℝ → ℝ} (hf : SemidefiniteOperatorConvex f)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y := by
  let A : Mat (Fin 1) := (x : ℂ) • 1
  let B : Mat (Fin 1) := (y : ℂ) • 1
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul (α := ℝ) hx
  have hB : B.PosSemidef := Matrix.PosSemidef.one.smul (α := ℝ) hy
  have h := hf 1 A B hA hB t ht
  have he : (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B = ((t * x + (1 - t) * y : ℝ) : ℂ) • 1 := by
    simp only [A, B, smul_smul, Complex.ofReal_add, Complex.ofReal_mul, add_smul]
  have hc (u : ℝ) : cfc f ((u : ℂ) • (1 : Mat (Fin 1))) = (f u : ℂ) • 1 := by
    simpa only [IsScalarTower.algebraMap_apply ℝ ℂ (Mat (Fin 1)),
      Algebra.algebraMap_eq_smul_one (R := ℂ), Complex.coe_algebraMap] using
      cfc_algebraMap (A := Mat (Fin 1)) u f
  unfold QAlgorithms.Papers.Independent.Dependency50.P28.LE at h
  rw [he] at h
  dsimp only [A, B] at h
  simp only [hc] at h
  have hd := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
  simpa [sub_nonneg] using hd

/-- The paper's merge construction with reciprocal likelihood ratios on its first two blocks. -/
private def splitRho : Fin 3 → ℝ := ![1 / 17, 16 / 17, 0]
private def splitSigma : Fin 3 → ℝ := ![4 / 17, 4 / 17, 9 / 17]
private def mergedRho : Fin 3 → ℝ := ![1, 0, 0]
private def mergedSigma : Fin 3 → ℝ := ![8 / 17, 0, 9 / 17]
private def testRho : Fin 3 → ℝ := ![1 / 5, 4 / 5, 0]
private def testSigma : Fin 3 → ℝ := ![4 / 5, 1 / 5, 0]

private def Overlap (p q : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i, if p i = 0 ∨ q i = 0 then 0 else q i * (p i / q i) ^ s

private theorem splitOverlap (s : ℝ) :
    Overlap splitRho splitSigma s = (4 / 17 : ℝ) * ((1 / 4 : ℝ) ^ s + (4 : ℝ) ^ s) := by
  norm_num [Overlap, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, splitRho, splitSigma]
  ring

private theorem mergedOverlap (s : ℝ) :
    Overlap mergedRho mergedSigma s = (8 / 17 : ℝ) * (17 / 8 : ℝ) ^ s := by
  norm_num [Overlap, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, mergedRho, mergedSigma]

private theorem splitOverlap_lower (s : ℝ) : (8 / 17 : ℝ) ≤ Overlap splitRho splitSigma s := by
  rw [splitOverlap, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4),
    Real.one_rpow, one_div]
  let z := (4 : ℝ) ^ s
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have ht : 0 ≤ (z - 1)^2 / z := div_nonneg (sq_nonneg _) hz.le
  have he : (z - 1)^2 / z = z + z⁻¹ - 2 := by field_simp; ring
  rw [he] at ht
  change (8 / 17 : ℝ) ≤ 4 / 17 * (z⁻¹ + z)
  linarith

private theorem testOverlap_half : Overlap testRho testSigma (1 / 2) = 4 / 5 := by
  have h4 : √(4 : ℝ) = 2 := by norm_num
  have hquarter : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, h4]
  norm_num [Overlap, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, testRho, testSigma, ← Real.sqrt_eq_rpow, h4, hquarter]

private theorem equalOverlap (s : ℝ) : Overlap testSigma testSigma s = 1 := by
  norm_num [Overlap, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, testSigma, Real.one_rpow]

private theorem chordAtOne {f : ℝ → ℝ} (hf : SemidefiniteOperatorConvex f)
    (hmid : f (17 / 8) = (f (1 / 4) + f 4) / 2) :
    f 1 = (4 / 5 : ℝ) * f (1 / 4) + (1 / 5 : ℝ) * f 4 := by
  have h1 := scalarJensen hf (x := 1 / 4) (y := 4) (t := 4 / 5) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)
  have h2 := scalarJensen hf (x := 1) (y := 4) (t := 5 / 8) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)
  rw [show (4 / 5 : ℝ) * (1 / 4) + (1 - 4 / 5) * 4 = 1 by norm_num] at h1
  rw [show (5 / 8 : ℝ) * 1 + (1 - 5 / 8) * 4 = 17 / 8 by norm_num, hmid] at h2
  linarith

end ChernoffRepresentation

open ChernoffRepresentation

theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Alg I)
    (ha : ∃ P : Fin 3 → Mat I, (∀ i, P i ∈ A ∧ (P i).IsHermitian ∧ P i * P i = P i ∧ P i ≠ 0) ∧
      ∀ i j, i ≠ j → P i * P j = 0) :
    ¬ ∃ f, DivergenceGenerator f ∧ SemidefiniteOperatorConvex f ∧ Rich f 6 ∧ MonotoneRepresentation A chernoff f := by
  rintro ⟨f, _, hf, _, hrepr⟩
  obtain ⟨P, hP, horth⟩ := ha
  let X := density P
  have hproj (i : Fin 3) : IsStarProjection (P i) := ⟨(hP i).2.2.1, (hP i).2.1.isSelfAdjoint⟩
  have htr (i : Fin 3) : 0 < tr (P i) := tr_pos_of_psd (hproj i).nonneg.posSemidef (hP i).2.2.2
  have hstate {p : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : AlgebraDensity A (X p) :=
    isDensity A (fun i => (hP i).1) hproj htr hp hs
  have hsplitR : ∀ i, 0 ≤ splitRho i := by intro i; fin_cases i <;> norm_num [splitRho, Matrix.cons_val_two]
  have hsplitS : ∀ i, 0 ≤ splitSigma i := by intro i; fin_cases i <;> norm_num [splitSigma, Matrix.cons_val_two]
  have hmergedR : ∀ i, 0 ≤ mergedRho i := by intro i; fin_cases i <;> norm_num [mergedRho, Matrix.cons_val_two]
  have hmergedS : ∀ i, 0 ≤ mergedSigma i := by intro i; fin_cases i <;> norm_num [mergedSigma, Matrix.cons_val_two]
  have htestR : ∀ i, 0 ≤ testRho i := by intro i; fin_cases i <;> norm_num [testRho, Matrix.cons_val_two]
  have htestS : ∀ i, 0 ≤ testSigma i := by intro i; fin_cases i <;> norm_num [testSigma, Matrix.cons_val_two]
  have hsr := hstate hsplitR (by norm_num [Fin.sum_univ_three, splitRho, Matrix.cons_val_two])
  have hss := hstate hsplitS (by norm_num [Fin.sum_univ_three, splitSigma, Matrix.cons_val_two])
  have hmr := hstate hmergedR (by norm_num [Fin.sum_univ_three, mergedRho, Matrix.cons_val_two])
  have hms := hstate hmergedS (by norm_num [Fin.sum_univ_three, mergedSigma, Matrix.cons_val_two])
  have hqr := hstate htestR (by norm_num [Fin.sum_univ_three, testRho, Matrix.cons_val_two])
  have hqs := hstate htestS (by norm_num [Fin.sum_univ_three, testSigma, Matrix.cons_val_two])
  have hoverlap {p q : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ) :
      tr (supportPower (X p) s * supportPower (X q) (1 - s)) = Overlap p q s :=
    classicalOverlap hproj horth htr hp hq s
  have hdiv {p q : Fin 3 → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, q i = 0 → p i = 0) :
      div f (X p) (X q) = ((∑ i, q i * f (p i / q i)) : ℝ) :=
    classicalDiv hproj horth htr f hq hs
  obtain ⟨g, hg, hrep⟩ := hrepr
  have hcompare {p q p' q' : Fin 3 → ℝ}
      (hp : AlgebraDensity A (X p)) (hq : AlgebraDensity A (X q))
      (hp' : AlgebraDensity A (X p')) (hq' : AlgebraDensity A (X q')) :
      chernoff (X p) (X q) = chernoff (X p') (X q') ↔ div f (X p) (X q) = div f (X p') (X q') := by
    rw [hrep _ _ hp hq, hrep _ _ hp' hq', hg.injective.eq_iff]
    exact Subtype.ext_iff
  have hchernoffSplit : chernoff (X splitRho) (X splitSigma) = -logNonnegativeExtended (8 / 17) := by
    refine chernoff_eq_min (by norm_num) (fun s _ _ => ?_) ?_
    · rw [hoverlap hsplitR hsplitS]
      exact splitOverlap_lower s
    · rw [hoverlap hsplitR hsplitS, splitOverlap]
      norm_num
  have hchernoffMerged : chernoff (X mergedRho) (X mergedSigma) = -logNonnegativeExtended (8 / 17) := by
    refine chernoff_eq_min (by norm_num) (fun s hs _ => ?_) ?_
    · rw [hoverlap hmergedR hmergedS, mergedOverlap]
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 17 / 8) hs)
        (by norm_num : (0 : ℝ) ≤ 8 / 17)
    · rw [hoverlap hmergedR hmergedS, mergedOverlap]
      norm_num
  have hdSplit := hdiv (p := splitRho) hsplitS (by
    intro i; fin_cases i <;> norm_num [splitRho, splitSigma, Matrix.cons_val_two])
  have hdMerged := hdiv (p := mergedRho) hmergedS (by
    intro i; fin_cases i <;> norm_num [mergedRho, mergedSigma, Matrix.cons_val_two])
  have hmerge := (hcompare hsr hss hmr hms).mp (hchernoffSplit.trans hchernoffMerged.symm)
  rw [hdSplit, hdMerged, EReal.coe_eq_coe_iff] at hmerge
  norm_num [Fin.sum_univ_three, splitRho, splitSigma, mergedRho, mergedSigma, Matrix.cons_val_two] at hmerge
  have hmid : f (17 / 8) = (f (1 / 4) + f 4) / 2 := by linarith
  have hchord := chordAtOne hf hmid
  have hdTest := hdiv (p := testRho) htestS (by
    intro i; fin_cases i <;> norm_num [testRho, testSigma, Matrix.cons_val_two])
  have hdEqual := hdiv (p := testSigma) htestS (fun _ h => h)
  have heq : div f (X testRho) (X testSigma) = div f (X testSigma) (X testSigma) := by
    rw [hdTest, hdEqual, EReal.coe_eq_coe_iff]
    norm_num [Fin.sum_univ_three, testRho, testSigma, Matrix.cons_val_two]
    linarith
  have hceq := (hcompare hqr hqs hqs hqs).mpr heq
  have hdiag : chernoff (X testSigma) (X testSigma) = -logNonnegativeExtended 1 := by
    refine chernoff_eq_min zero_lt_one (fun s _ _ => ?_) ?_
    · rw [hoverlap htestS htestS, equalOverlap]
    · rw [hoverlap htestS htestS, equalOverlap]
  have htest : -logNonnegativeExtended (4 / 5) ≤ chernoff (X testRho) (X testSigma) := by
    apply le_sSup
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [logOverlap, hoverlap htestR htestS, testOverlap_half]
  rw [hceq, hdiag] at htest
  simp only [EReal.neg_le_neg_iff, logNonnegativeExtended, if_pos (by norm_num : 0 < (4 / 5 : ℝ)),
    if_pos (zero_lt_one : 0 < (1 : ℝ)), EReal.coe_le_coe_iff] at htest
  exact (not_le_of_gt (Real.log_lt_log (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1))) htest
