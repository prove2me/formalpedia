-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P12.corollary_7_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:09:01.663842+00:00
-- url     : https://prove2.me/submissions/00db78f4-2b42-4db3-b02c-d8e375e48c1c

import Definitions.hex_f9.hex_f1.Def_QAlgorithms_Papers_Independent_Support50_P12

noncomputable section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr)
open QAlgorithms.Papers.Independent.Frontier18.P17 (hs)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Next46.P23 (Supports)
open QAlgorithms.Papers.Independent.Support50.P12

namespace TraceNormObstruction

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem continuousOn_spectrum (H : Mat I) (hH : H.IsHermitian) (g : ℝ → ℝ) :
    ContinuousOn g (spectrum ℝ H) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn _

private theorem real_smul_mem (A : Alg I) {X : Mat I} (hX : X ∈ A) (r : ℝ) : r • X ∈ A :=
  A.smul_mem hX (r : ℂ)

private theorem cfc_mem_algebra (A : Alg I) {H : Mat I} (h : H ∈ A) (g : ℝ → ℝ) :
    cfc g H ∈ A := by
  have : IsClosed (A : Set (Mat I)) := A.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  exact cfc_mem (𝕜' := ℂ) g h

private def indicator (a x : ℝ) : ℝ := if x = a then 1 else 0

private theorem indicator_projection (H : Mat I) (hH : H.IsHermitian) (a : ℝ) :
    IsStarProjection (cfc (indicator a) H) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  change cfc (indicator a) H * cfc (indicator a) H = cfc (indicator a) H
  rw [← cfc_mul _ _ _ (continuousOn_spectrum H hH _) (continuousOn_spectrum H hH _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = a <;> simp [indicator, hx]

/-- A noncommuting matrix algebra has a nonzero off-diagonal element. -/
private theorem exists_square_zero (A : Alg I) (hA : Noncommutative A) :
    ∃ X : Mat I, X ∈ A ∧ X ≠ 0 ∧ X * X = 0 := by
  classical
  obtain ⟨X, hX, Y, hY, hXY⟩ := hA
  by_contra! hn
  have hproj (P : Mat I) (hp : P ∈ A) (hP : IsStarProjection P) : Commute P Y := by
    have hzero (E : Mat I) (he : E ∈ A) (hE : IsStarProjection E) : E * Y * (1 - E) = 0 := by
      by_contra hne
      apply hn _ (A.mul_mem (A.mul_mem he hY) (A.sub_mem A.one_mem he)) hne
      have horth : (1 - E) * E = 0 := by simp [sub_mul, hE.isIdempotentElem.eq]
      calc
        E * Y * (1 - E) * (E * Y * (1 - E)) = E * Y * ((1 - E) * E) * Y * (1 - E) := by
          noncomm_ring
        _ = 0 := by simp [horth]
    have h₁ := hzero P hp hP
    have h₂ := hzero (1 - P) (A.sub_mem A.one_mem hp) hP.one_sub
    rw [sub_sub_cancel] at h₂
    change P * Y = Y * P
    rw [mul_sub, mul_one, sub_eq_zero] at h₁
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h₂
    exact h₁.trans h₂.symm
  have hherm (H : Mat I) (hH : H.IsHermitian) (hh : H ∈ A) : Commute H Y := by
    let s : Finset ℝ := Finset.univ.image hH.eigenvalues
    have hdecomp : H = ∑ a ∈ s, cfc (fun x => a * indicator a x) H := by
      rw [← cfc_sum (fun a x => a * indicator a x) H s
        (fun _ _ => continuousOn_spectrum H hH _)]
      conv_lhs => rw [← cfc_id' ℝ H hH.isSelfAdjoint]
      apply cfc_congr
      intro x hx
      have hxs : x ∈ s := by
        rw [hH.spectrum_real_eq_range_eigenvalues] at hx
        simpa [s] using hx
      simp [indicator, mul_ite, hxs]
    rw [hdecomp]
    apply Commute.sum_left
    intro a _
    rw [cfc_const_mul a (indicator a) H (continuousOn_spectrum H hH _)]
    exact (hproj _ (cfc_mem_algebra A hh _) (indicator_projection H hH a)).smul_left a
  let R : Mat I := (realPart X : Mat I)
  let J : Mat I := (imaginaryPart X : Mat I)
  have hR : R ∈ A := by
    exact A.smul_mem (A.add_mem hX (A.star_mem' hX)) _
  have hJ : J ∈ A := by
    change (imaginaryPart X : Mat I) ∈ A
    rw [imaginaryPart_apply_coe]
    exact A.smul_mem (real_smul_mem A (A.sub_mem hX (A.star_mem' hX)) (2 : ℝ)⁻¹) _
  have hR' := hherm R (isHermitian_iff_isSelfAdjoint.mpr (realPart X).property) hR
  have hJ' := hherm J (isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart X).property) hJ
  exact hXY ((realPart_add_I_smul_imaginaryPart X) ▸ hR'.add_left (hJ'.smul_left Complex.I)).eq

/-- Normalize a nonzero square-zero element on a positive eigenspace of its Gram matrix. -/
private theorem exists_square_zero_partial_isometry (A : Alg I) (hA : Noncommutative A) :
    ∃ V : Mat I, V ∈ A ∧ V * V = 0 ∧ IsStarProjection (Vᴴ * V) ∧
      Vᴴ * V ≠ 0 ∧ V * (Vᴴ * V) = V := by
  obtain ⟨X, hXmem, hX, hXX⟩ := exists_square_zero A hA
  let T := Xᴴ * X
  have hT : T.PosSemidef := posSemidef_conjTranspose_mul_self X
  have hTne : T ≠ 0 := mt conjTranspose_mul_self_eq_zero.mp hX
  obtain ⟨i, hi⟩ : ∃ i : I, hT.1.eigenvalues i ≠ 0 := by
    by_contra! hn
    exact hTne (hT.1.eigenvalues_eq_zero_iff.mp (funext hn))
  let a := hT.1.eigenvalues i
  have ha : 0 < a := lt_of_le_of_ne (hT.eigenvalues_nonneg i) hi.symm
  let E := cfc (indicator a) T
  have hE : IsStarProjection E := indicator_projection T hT.1 a
  have hEne : E ≠ 0 := by
    intro hz
    have he := eqOn_of_cfc_eq_cfc (a := T) (f := indicator a) (g := fun _ => 0)
      (show cfc (indicator a) T = cfc (fun _ => 0) T by simpa using hz)
      (hf := continuousOn_spectrum T hT.1 _) (ha := hT.1.isSelfAdjoint)
    have hv := he (hT.1.eigenvalues_mem_spectrum_real i)
    simp [a, indicator] at hv
  have hEmem : E ∈ A := cfc_mem_algebra A (A.mul_mem (A.star_mem' hXmem) hXmem) _
  have hET : E * T = a • E := by
    change cfc (indicator a) T * T = _
    conv_lhs => arg 2; rw [← cfc_id' ℝ T hT.1.isSelfAdjoint]
    rw [← cfc_mul _ _ _ (continuousOn_spectrum T hT.1 _) (continuousOn_spectrum T hT.1 _)]
    rw [← cfc_const_mul a (indicator a) T (continuousOn_spectrum T hT.1 _)]
    apply cfc_congr
    intro x _
    by_cases hx : x = a <;> simp [indicator, hx]
  have hEX : E * X = 0 := by
    have ht : T * X = 0 := by simp [T, mul_assoc, hXX]
    have h : a • (E * X) = 0 := by rw [← Matrix.smul_mul, ← hET, mul_assoc, ht, mul_zero]
    exact (smul_eq_zero.mp h).resolve_left ha.ne'
  let c := (Real.sqrt a)⁻¹
  have hc : c * c * a = 1 := by
    dsimp [c]
    field_simp [Real.sqrt_ne_zero'.mpr ha]
    nlinarith [Real.sq_sqrt ha.le]
  let V := c • (X * E)
  have hVE : V * E = V := by simp [V, mul_assoc, hE.isIdempotentElem.eq]
  have hV : Vᴴ * V = E := by
    change (star (c • (X * E))) * (c • (X * E)) = E
    rw [star_smul, star_trivial, star_mul, hE.isSelfAdjoint.star_eq,
      Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, ← Matrix.mul_assoc (E * star X) X E,
      mul_assoc E (star X) X]
    change (c * c) • ((E * T) * E) = E
    rw [hET, Matrix.smul_mul, hE.isIdempotentElem.eq, smul_smul, hc, one_smul]
  refine ⟨V, real_smul_mem A (A.mul_mem hXmem hEmem) c, ?_, hV ▸ hE, hV ▸ hEne, hV ▸ hVE⟩
  simp [V, mul_assoc, ← mul_assoc E X E, hEX]


private def shifted (r : ℝ) (E : Mat I) : Mat I := r • (1 + E)

omit [DecidableEq I] in
private theorem projection_congr {K L : Submodule ℂ (EuclideanSpace ℂ I)}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.starProjection = L.starProjection := by
  subst L
  rfl

private theorem spectralProjector_of_complement (H E : Mat I) (hE : IsStarProjection E)
    (a : ℝ) (c : ℂ) (hc : c ≠ 0) (h : H - (a : ℂ) • 1 = c • (1 - E)) :
    QAlgorithms.spectralProjector H a = E := by
  let M := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hid : M E * M E = M E := by rw [← map_mul, hE.isIdempotentElem.eq]
  have hproj : IsStarProjection (M E) := ⟨hid, hE.isSelfAdjoint.map M⟩
  have heig : Module.End.eigenspace (M H : _ →ₗ[ℂ] _) (a : ℂ) = (M E).range := by
    ext v
    rw [Module.End.mem_eigenspace_iff]
    change M H v = (a : ℂ) • v ↔ ∃ w, M E w = v
    have hval : M H v - (a : ℂ) • v = c • (v - M E v) := by
      have he := congrArg (fun X => M X v) h
      simpa only [map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self] using he
    have hfixed : M H v = (a : ℂ) • v ↔ M E v = v := by
      constructor
      · intro hv
        have hz : c • (v - M E v) = 0 := by rw [← hval, hv, sub_self]
        exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hc)).symm
      · intro hv
        exact sub_eq_zero.mp (by rw [hval, hv, sub_self, smul_zero])
    rw [hfixed]
    constructor
    · intro hv
      exact ⟨v, hv⟩
    · rintro ⟨w, rfl⟩
      exact congrArg (fun f : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I => f w) hid
  obtain ⟨_, hM⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  apply Matrix.toEuclideanLin.injective
  unfold QAlgorithms.spectralProjector QAlgorithms.eigenProjection
  simp only [LinearEquiv.apply_symm_apply, iSup_singleton]
  change (((Module.End.eigenspace (M H : _ →ₗ[ℂ] _) (a : ℂ)).starProjection :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) : _ →ₗ[ℂ] _) = Matrix.toEuclideanLin E
  rw [projection_congr heig, ← hM]
  rfl

private theorem shifted_projectors {E : Mat I} (hE : IsStarProjection E) {r : ℝ} (hr : 0 < r) :
    QAlgorithms.spectralProjector (shifted r E) r = 1 - E ∧
    QAlgorithms.spectralProjector (shifted r E) (2 * r) = E := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor
  · apply spectralProjector_of_complement _ _ hE.one_sub _ (r : ℂ) hr'
    change r • (1 + E) - r • (1 : Mat I) = r • (1 - (1 - E))
    rw [sub_sub_cancel, smul_add, add_sub_cancel_left]
  · apply spectralProjector_of_complement _ _ hE _ (-(r : ℂ)) (neg_ne_zero.mpr hr')
    change r • (1 + E) - ((2 * r : ℝ) : ℂ) • (1 : Mat I) = -(r : ℂ) • (1 - E)
    rw [← Complex.ofReal_neg]
    change r • (1 + E) - (2 * r) • (1 : Mat I) = (-r) • (1 - E)
    module

private theorem shifted_spec {E : Mat I} (hE : IsStarProjection E) (hE0 : E ≠ 0)
    (hE1 : E ≠ 1) (r : ℝ) : spec (shifted r E) = {r, 2 * r} := by
  have hEs : spectrum ℝ E = {0, 1} := by
    have hs := (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hE).1
    refine Set.Subset.antisymm hs ?_
    intro a ha
    have hidd := cfc_id' ℝ E hE.isSelfAdjoint
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · by_contra h0
      have h := calc
        E = cfc (fun x : ℝ => x) E := hidd.symm
        _ = cfc (fun _ : ℝ => 1) E := cfc_congr fun x hx => by
          rcases Set.mem_insert_iff.mp (hs hx) with rfl | hx1
          · exact (h0 hx).elim
          · exact hx1
        _ = 1 := cfc_one ℝ E hE.isSelfAdjoint
      exact hE1 h
    · rcases Set.mem_singleton_iff.mp ha with rfl
      by_contra h1
      have h := calc
        E = cfc (fun x : ℝ => x) E := hidd.symm
        _ = cfc (fun _ : ℝ => 0) E := cfc_congr fun x hx => by
          rcases Set.mem_insert_iff.mp (hs hx) with hx0 | hx1
          · exact hx0
          · exact (h1 (Set.mem_singleton_iff.mp hx1 ▸ hx)).elim
        _ = 0 := cfc_zero ℝ E
      exact hE0 h
  have heq : cfc (fun x : ℝ => r * x + r) E = shifted r E := by
    rw [cfc_add_const r (fun x : ℝ => r * x) E (continuousOn_spectrum E hE.isSelfAdjoint _) hE.isSelfAdjoint,
      show cfc (fun x : ℝ => r * x) E = r • E from cfc_smul_id r E hE.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, shifted, smul_add, add_comm]
  have hps : (shifted r E).IsHermitian := heq ▸ IsSelfAdjoint.cfc
  have hs : spectrum ℝ (shifted r E) = {r, 2 * r} := by
    rw [← heq, cfc_map_spectrum _ E hE.isSelfAdjoint (continuousOn_spectrum E hE.isSelfAdjoint _), hEs]
    simp [Set.image_insert_eq, two_mul, add_comm]
  ext a
  have hspec := hps.spectrum_real_eq_range_eigenvalues
  simp only [spec, dif_pos hps, Finset.mem_image, Finset.mem_univ, true_and]
  simpa only [hs, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] using Iff.symm (Set.ext_iff.mp hspec a)

/-- With the second argument fixed, the two-point spectral formula is affine in the projection. -/
private def projectionTerm (f : ℝ → ℝ) (a : ℝ) (B E : Mat I) : ℝ :=
  (hs (supportPower B (1 / 2)) (∑ b ∈ spec B,
    (f (a / b) : ℂ) • (E * supportPower B (1 / 2) * QAlgorithms.spectralProjector B b))).re

omit [DecidableEq I] in
private theorem hs_re_add (Z X Y : Mat I) : (hs Z (X + Y)).re = (hs Z X).re + (hs Z Y).re := by
  have h : QAlgorithms.Papers.Independent.Frontier18.P17.res (X + Y) =
      QAlgorithms.Papers.Independent.Frontier18.P17.res X +
      QAlgorithms.Papers.Independent.Frontier18.P17.res Y := rfl
  simp only [hs, h, inner_add_right, Complex.add_re]

private theorem projectionTerm_add (f : ℝ → ℝ) (a : ℝ) (B E F : Mat I) :
    projectionTerm f a B (E + F) = projectionTerm f a B E + projectionTerm f a B F := by
  simp [projectionTerm, add_mul, smul_add, Finset.sum_add_distrib, hs_re_add]

private theorem quasi_shifted {E : Mat I} (hE : IsStarProjection E) (hE0 : E ≠ 0)
    (hE1 : E ≠ 1) {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (B : Mat I) :
    quasi f (shifted r E) B = projectionTerm f r B (1 - E) + projectionTerm f (2 * r) B E := by
  have hne : r ≠ 2 * r := by linarith
  obtain ⟨hlo, hhi⟩ := shifted_projectors hE hr
  simp [quasi, modular, shifted_spec hE hE0 hE1 r, Finset.sum_pair hne, hlo, hhi,
    projectionTerm, hs_re_add]

omit [DecidableEq I] in
private theorem tr_add (X Y : Mat I) : tr (X + Y) = tr X + tr Y := by
  simp only [tr, Matrix.trace_add, Complex.add_re]

omit [DecidableEq I] in
private theorem tr_rsmul (r : ℝ) (X : Mat I) : tr (r • X) = r * tr X := by
  simp only [tr, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

omit [DecidableEq I] in
private theorem tr_pos {E : Mat I} (hE : E.PosSemidef) (hne : E ≠ 0) : 0 < tr E := by
  obtain ⟨hRe, hIm⟩ := Complex.nonneg_iff.mp hE.trace_nonneg
  refine lt_of_le_of_ne hRe (fun hz => hne (hE.trace_eq_zero_iff.mp ?_))
  exact Complex.ext (by simpa [tr] using hz.symm) (by simpa using hIm.symm)

private theorem shifted_posDef {E : Mat I} (hE : IsStarProjection E) {r : ℝ} (hr : 0 < r) :
    (shifted r E).PosDef :=
  (Matrix.PosDef.one.add_posSemidef hE.nonneg.posSemidef).smul hr

omit [DecidableEq I] in
private theorem supports_posDef (X : Mat I) {B : Mat I} (hB : B.PosDef) : Supports X B := by
  intro v hv
  have hz : v = 0 := by
    by_contra hne
    simpa [hv] using hB.dotProduct_mulVec_pos hne
  simp [hz]

private theorem traceNorm_of_square {D E : Mat I} (hD : D.IsHermitian)
    (hE : IsStarProjection E) (a : ℝ) (ha : D * D = a • E) :
    QAlgorithms.traceNorm D = Real.sqrt a * tr E := by
  change tr (cfc Real.sqrt (Dᴴ * D)) = _
  rw [hD.eq, ha, ← cfc_comp_smul a Real.sqrt E
    (Real.continuous_sqrt.continuousOn) hE.isSelfAdjoint, ← tr_rsmul]
  congr 1
  rw [← cfc_smul_id (R := ℝ) (Real.sqrt a) E hE.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  rcases Set.mem_insert_iff.mp ((isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hE).1 hx)
    with rfl | hx
  · simp
  · rw [Set.mem_singleton_iff.mp hx]
    simp

private theorem contradiction_of_representation [Nonempty I] (A : Alg I) (hA : Noncommutative A)
    (f : ℝ → ℝ)
    (hf : RepresentsStateDivergence A (fun ρ σ => (QAlgorithms.traceNorm (ρ - σ) : EReal)) f) :
    False := by
  obtain ⟨V, hVA, hVV, hQ, hQ0, hVQ⟩ := exists_square_zero_partial_isometry A hA
  let P := V * Vᴴ
  let Q := Vᴴ * V
  change IsStarProjection Q at hQ
  change Q ≠ 0 at hQ0
  change V * Q = V at hVQ
  have hVP : V * P = 0 := by simp [P, ← mul_assoc, hVV]
  have hQV : Q * V = 0 := by simp [Q, mul_assoc, hVV]
  have hPV : P * V = V := by
    change (V * Vᴴ) * V = V
    rwa [mul_assoc]
  have hVtVt : Vᴴ * Vᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hVV
  have hPsa : Pᴴ = P := by simp [P]
  have hQsa : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
  have hPVt : P * Vᴴ = 0 := by simpa [hPsa] using congrArg Matrix.conjTranspose hVP
  have hVtQ : Vᴴ * Q = 0 := by simpa [hQsa] using congrArg Matrix.conjTranspose hQV
  have hVtP : Vᴴ * P = Vᴴ := by simpa [hPsa] using congrArg Matrix.conjTranspose hPV
  have hQVt : Q * Vᴴ = Vᴴ := by simpa [hQsa] using congrArg Matrix.conjTranspose hVQ
  have hPQ : P * Q = 0 := by
    change (V * Vᴴ) * Q = 0
    rw [mul_assoc, hVtQ, mul_zero]
  have hQP : Q * P = 0 := by
    change (Vᴴ * V) * P = 0
    rw [mul_assoc, hVP, mul_zero]
  have hPP : P * P = P := by rw [show P = V * Vᴴ from rfl, ← mul_assoc, hPV]
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have hP : IsStarProjection P := ⟨hPP, hPsa⟩
  have hPA : P ∈ A := A.mul_mem hVA (A.star_mem' hVA)
  have hQA : Q ∈ A := A.mul_mem (A.star_mem' hVA) hVA
  have hPtr : tr P = tr Q := by simp only [tr, P, Q, Matrix.trace_mul_comm V Vᴴ]
  have hQtr : 0 < tr Q := tr_pos hQ.nonneg.posSemidef hQ0
  have hPtrpos : 0 < tr P := hPtr ▸ hQtr
  have hP1 : P ≠ 1 := by
    intro hep
    rw [hep, one_mul] at hPQ
    exact hQ0 hPQ
  have hPtr1 : tr P ≠ tr (1 : Mat I) := by
    intro hn
    have hne : 1 - P ≠ 0 := fun hz => hP1 (sub_eq_zero.mp hz).symm
    have hp := tr_pos hP.one_sub.nonneg.posSemidef hne
    simp [tr, Matrix.trace_sub, Complex.sub_re, show P.trace.re = (1 : Mat I).trace.re from hn] at hp
  -- The partial isometry supplies the diagonal and off-diagonal generators of the corner.
  let T := P + Q
  let W := V + Vᴴ
  let D := Q - P
  have hTsa : IsSelfAdjoint T := hP.isSelfAdjoint.add hQ.isSelfAdjoint
  have hWsa : IsSelfAdjoint W := by
    change (V + Vᴴ)ᴴ = V + Vᴴ
    simp [add_comm]
  have hDsa : IsSelfAdjoint D := hQ.isSelfAdjoint.sub hP.isSelfAdjoint
  have hTT : T * T = T := by simp [T, add_mul, mul_add, hPP, hQQ, hPQ, hQP]
  have hWW : W * W = T := by
    simp only [T, W, add_mul, mul_add, hVV, hVtVt, zero_add, add_zero]
    exact add_comm Q P
  have hTW : T * W = W := by simp [T, W, add_mul, mul_add, hPV, hPVt, hQV, hQVt]
  have hWT : W * T = W := by simp [T, W, add_mul, mul_add, hVP, hVQ, hVtP, hVtQ, add_comm]
  have hDD : D * D = T := by simp [D, T, sub_mul, mul_sub, hPP, hQQ, hPQ, hQP, add_comm]
  have hDW : D * W + W * D = 0 := by
    simp only [D, W, sub_mul, mul_sub, add_mul, mul_add, hQV, hQVt, hPV, hPVt, hVQ, hVtQ,
      hVP, hVtP, zero_add, add_zero]
    abel
  have hT : IsStarProjection T := ⟨hTT, hTsa⟩
  have hTtr : tr T = 2 * tr P := by
    change tr (P + Q) = _
    rw [tr_add, ← hPtr]
    ring
  have hTtrpos : 0 < tr T := by rw [hTtr]; positivity
  have hVtr : V.trace = 0 := calc
    V.trace = (P * V).trace := by rw [hPV]
    _ = (V * P).trace := Matrix.trace_mul_comm _ _
    _ = 0 := by rw [hVP, trace_zero]
  have hWtr : tr W = 0 := by simp [tr, W, Matrix.trace_add, Matrix.trace_conjTranspose, hVtr]
  let R := fun s : ℝ => (1 / 2 : ℝ) • (T + s • W)
  have hRA (s : ℝ) : R s ∈ A :=
    real_smul_mem A (A.add_mem (A.add_mem hPA hQA)
      (real_smul_mem A (A.add_mem hVA (A.star_mem' hVA)) s)) _
  have hRsa (s : ℝ) : IsSelfAdjoint (R s) :=
    (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (hTsa.add ((IsSelfAdjoint.all s).smul hWsa))
  have hR (s : ℝ) (hsq : s * s = 1) : IsStarProjection (R s) := by
    refine ⟨?_, hRsa s⟩
    change R s * R s = R s
    have hprod : (T + s • W) * (T + s • W) = (2 : ℝ) • (T + s • W) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hTT, hTW, hWT, hWW, hsq, one_smul, two_smul]
      abel
    dsimp only [R]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, smul_smul]
    norm_num
  have hRtr (s : ℝ) : tr (R s) = tr P := by
    dsimp only [R]
    rw [tr_rsmul, tr_add, tr_rsmul, hWtr, hTtr]
    ring
  have hRsum : R 1 + R (-1) = P + Q := by
    change R 1 + R (-1) = T
    dsimp only [R]
    module
  have hQ1 : Q ≠ 1 := by intro he; exact hPtr1 (by rw [hPtr, he])
  have hP0 : P ≠ 0 := by intro hz; simp [hz, tr] at hPtrpos
  have hR0 (s : ℝ) : R s ≠ 0 := by
    intro hz
    have h := hRtr s
    rw [hz, show tr (0 : Mat I) = 0 by simp [tr]] at h
    exact hPtrpos.ne' h.symm
  have hR1 (s : ℝ) : R s ≠ 1 := by intro he; exact hPtr1 (by rw [← hRtr s, he])
  -- The common scalar makes the four shifted projections full-rank states.
  let r := (tr (1 : Mat I) + tr P)⁻¹
  have hden : 0 < tr (1 : Mat I) + tr P := by
    have hn : 0 < tr (1 : Mat I) := by
      simpa [tr] using (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card I)
    exact add_pos hn hPtrpos
  have hr : 0 < r := inv_pos.mpr hden
  let B := shifted r P
  have hB : B.PosDef := shifted_posDef hP hr
  have hstate (E : Mat I) (hE : IsStarProjection E) (hEA : E ∈ A) (htr : tr E = tr P) :
      AlgebraDensity A (shifted r E) := by
    refine ⟨real_smul_mem A (A.add_mem A.one_mem hEA) r, (shifted_posDef hE hr).posSemidef, ?_⟩
    rw [shifted, tr_rsmul, tr_add, htr]
    exact inv_mul_cancel₀ hden.ne'
  have hrep (E : Mat I) (hE : IsStarProjection E) (hEA : E ∈ A) (htr : tr E = tr P) :
      QAlgorithms.traceNorm (shifted r E - B) = quasi f (shifted r E) B := by
    have h := hf.2 _ _ (hstate E hE hEA htr) (hstate P hP hPA rfl)
    have hsupport : Supports (shifted r E) (shifted r P) := supports_posDef _ hB
    exact EReal.coe_injective (by simpa only [div, if_pos hsupport] using h)
  have hrepR (s : ℝ) (hsq : s * s = 1) := hrep (R s) (hR s hsq) (hRA s) (hRtr s)
  -- Equal sums of projections give equal sums of divergences.
  have hsum : quasi f (shifted r (R 1)) B + quasi f (shifted r (R (-1))) B =
      quasi f (shifted r P) B + quasi f (shifted r Q) B := by
    rw [quasi_shifted (hR 1 (by norm_num)) (hR0 1) (hR1 1) hr,
      quasi_shifted (hR (-1) (by norm_num)) (hR0 (-1)) (hR1 (-1)) hr,
      quasi_shifted hP hP0 hP1 hr, quasi_shifted hQ hQ0 hQ1 hr]
    have hcomp : (1 - R 1) + (1 - R (-1)) = (1 - P) + (1 - Q) := by
      calc
        _ = 1 + 1 - (R 1 + R (-1)) := by abel
        _ = _ := by rw [hRsum]; abel
    have h₁ := congrArg (projectionTerm f r B) hcomp
    have h₂ := congrArg (projectionTerm f (2 * r) B) hRsum
    simp only [projectionTerm_add] at h₁ h₂
    linarith
  rw [← hrepR 1 (by norm_num), ← hrepR (-1) (by norm_num), ← hrep P hP hPA rfl,
    ← hrep Q hQ hQA hPtr.symm] at hsum
  -- The squares of the state differences are scalar multiples of T.
  have hnormP : QAlgorithms.traceNorm (shifted r P - B) = 0 := by
    change QAlgorithms.traceNorm (B - B) = 0
    simp [QAlgorithms.traceNorm]
  have hnormQ : QAlgorithms.traceNorm (shifted r Q - B) = r * tr T := by
    have heq : shifted r Q - B = r • D := by
      dsimp only [shifted, B, D]
      module
    rw [heq, traceNorm_of_square (isHermitian_iff_isSelfAdjoint.mpr ((IsSelfAdjoint.all r).smul hDsa)) hT
      (r * r) (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hDD]), Real.sqrt_mul_self hr.le]
  have hnormR (s : ℝ) (hsq : s * s = 1) : QAlgorithms.traceNorm (shifted r (R s) - B) =
      Real.sqrt (r * r / 2) * tr T := by
    have heq : shifted r (R s) - B = (r / 2) • (D + s • W) := by
      dsimp only [shifted, B, R, D, T]
      module
    have hSq : (D + s • W) * (D + s • W) = (2 : ℝ) • T := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hDD, hWW, hsq,
        one_smul]
      have hz := congrArg (fun X => s • X) hDW
      simp only [smul_add, smul_zero] at hz
      calc
        _ = T + T + (s • (D * W) + s • (W * D)) := by abel
        _ = _ := by rw [hz, add_zero, two_smul]
    have hSq' : ((r / 2) • (D + s • W)) * ((r / 2) • (D + s • W)) = (r * r / 2) • T := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSq, smul_smul]
      congr 1
      ring
    have hsa := (IsSelfAdjoint.all (r / 2)).smul (hDsa.add ((IsSelfAdjoint.all s).smul hWsa))
    rw [heq]
    exact traceNorm_of_square (isHermitian_iff_isSelfAdjoint.mpr hsa) hT _ hSq'
  rw [hnormR 1 (by norm_num), hnormR (-1) (by norm_num), hnormP, hnormQ] at hsum
  have hnum : 2 * Real.sqrt (r * r / 2) = r := by
    apply mul_right_cancel₀ hTtrpos.ne'
    linarith
  have hsquare := Real.sq_sqrt (show 0 ≤ r * r / 2 by positivity)
  have hnum' := congrArg (fun x : ℝ => x ^ 2) hnum
  nlinarith [sq_pos_of_pos hr]

end TraceNormObstruction

/-- The full trace-norm distance is never a Petz f-divergence on a noncommutative algebra. -/
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Alg I) (ha : Noncommutative A) :
    ¬ ∃ f, RepresentsStateDivergence A (fun ρ σ => (QAlgorithms.traceNorm (ρ - σ) : EReal)) f := by
  rintro ⟨f, hf⟩
  exact TraceNormObstruction.contradiction_of_representation A ha f hf
