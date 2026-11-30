-- Prove2me | solution 1 for RGGThreshold.rb_rep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:42.975503+00:00
-- url     : https://prove2.me/submissions/42f1df21-3043-44e3-b646-a8dd3b5b5d41

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_31.hex_f5.Def_RGGDetect_rggLaw

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem unifSphere_isProb (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (unifSphere d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  constructor
  unfold unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

/-- The action of a linear isometry on the sphere. -/
noncomputable def rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (y : Sph d) :
    Sph d :=
  ⟨A y, by simp⟩

theorem measurable_rotS {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measurable (rotS A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

theorem toSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (rotS A) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  ext s hs
  rw [Measure.map_apply (measurable_rotS A) hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (measurable_rotS A hs)]
  congr 1
  have h1 : ((↑) '' (rotS A ⁻¹' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' ((↑) '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rotS A y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hAx : ‖A x‖ = 1 := by rw [← hyx]; simp
      have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hAx
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : rotS A ⟨x, hx⟩ = y := by
        apply Subtype.ext; simp [rotS, hyx]
      show rotS A ⟨x, hx⟩ ∈ s
      rw [this]; exact hy
  have h2 : Set.Ioo (0 : ℝ) 1 • (A ⁻¹' ((↑) '' s) : Set (EuclideanSpace ℝ (Fin d))) =
      A ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage]
    constructor
    · rintro ⟨c, hc, z, hz, rfl⟩
      exact ⟨c, hc, A z, hz, by simp⟩
    · rintro ⟨c, hc, z, hz, hzx⟩
      refine ⟨c, hc, A.symm z, by simpa using hz, ?_⟩
      apply A.injective; simp [hzx]
  rw [h1, h2]
  exact (A.measurePreserving.measure_preimage_equiv (f := A.toMeasurableEquiv) _)

theorem unifSphere_rot {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (rotS A) (unifSphere d) (unifSphere d) := by
  refine ⟨measurable_rotS A, ?_⟩
  unfold unifSphere
  rw [Measure.map_smul, toSphere_rot]

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Normalization into the unit sphere of `ℝ^{m+1}` (with default `e₀` at `0`). -/
noncomputable def nrmF {m : ℕ} (z : V (m + 1)) : V (m + 1) :=
  if z = 0 then EuclideanSpace.single 0 1 else ‖z‖⁻¹ • z

theorem norm_nrmF {m : ℕ} (z : V (m + 1)) : ‖nrmF z‖ = 1 := by
  unfold nrmF
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

noncomputable def nrm {m : ℕ} (z : V (m + 1)) : Sph (m + 1) :=
  ⟨nrmF z, by simpa using norm_nrmF z⟩

theorem measurable_nrm (m : ℕ) : Measurable (nrm : V (m + 1) → Sph (m + 1)) := by
  apply Measurable.subtype_mk
  unfold nrmF
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_norm.inv).smul measurable_id

/-- The tail `(x₁, …, x_{m+1})` of `x ∈ ℝ^{m+2}`. -/
noncomputable def tl {m : ℕ} (x : V (m + 2)) : V (m + 1) :=
  WithLp.toLp 2 (fun j : Fin (m + 1) => x j.succ)

theorem measurable_tl (m : ℕ) : Measurable (tl : V (m + 2) → V (m + 1)) := by
  unfold tl
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp (PiLp.continuous_ofLp 2 _).measurable)

/-- Splitting `ℝ^{m+2} = ℝ × ℝ^{m+1}`. -/
noncomputable def Xi {m : ℕ} (x : V (m + 2)) : ℝ × V (m + 1) := (x 0, tl x)

theorem Xi_mp (m : ℕ) : MeasurePreserving (Xi (m := m)) volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 2))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin (m + 1) → ℝ)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (V (m + 1)))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin (m + 1)))
  have := h3.comp (h2.comp h1)
  convert this using 1
  · rfl
  · funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Xi, tl]
    rfl

/-- Polar slice: volume of `{z ≠ 0, ‖z‖ ∈ R, z/‖z‖ ∈ B}` factorizes. -/
theorem polar_slice (m : ℕ) {B : Set (Sph (m + 1))} (hB : MeasurableSet B) {R : Set ℝ}
    (hR : MeasurableSet R) :
    (volume : Measure (V (m + 1))) {z | z ≠ 0 ∧ ‖z‖ ∈ R ∧ nrm z ∈ B} =
      (volume : Measure (V (m + 1))).toSphere B *
        Measure.volumeIoiPow (Module.finrank ℝ (V (m + 1)) - 1) (Subtype.val ⁻¹' R) := by
  set H := homeomorphUnitSphereProd (V (m + 1))
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (V (m + 1)))
  have hX : MeasurableSet (B ×ˢ (Subtype.val ⁻¹' R : Set (Set.Ioi (0 : ℝ)))) :=
    hB.prod (measurable_subtype_coe hR)
  rw [← Measure.prod_prod, ← hmp.measure_preimage hX.nullMeasurableSet,
    comap_subtype_coe_apply (measurableSet_singleton _).compl]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod]
  constructor
  · rintro ⟨hz, hzR, hzB⟩
    refine ⟨⟨z, hz⟩, ⟨?_, ?_⟩, rfl⟩
    · have : (H ⟨z, hz⟩).1 = nrm z := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hz, homeomorphUnitSphereProd]
      rw [this]; exact hzB
    · simpa [H, homeomorphUnitSphereProd] using hzR
  · rintro ⟨⟨w, hw⟩, ⟨h1, h2⟩, rfl⟩
    have hw' : w ≠ 0 := hw
    refine ⟨hw', ?_, ?_⟩
    · simpa [H, homeomorphUnitSphereProd] using h2
    · have : (H ⟨w, hw⟩).1 = nrm w := by
        apply Subtype.ext
        simp [H, nrm, nrmF, hw', homeomorphUnitSphereProd]
      rw [← this]; exact h1

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

theorem measurable_firstCoord (k : ℕ) : Measurable (firstCoord : Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [h, dite_true]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, h⟩ : Fin k)).continuous.comp
      continuous_subtype_val).measurable
  · simp only [h, dite_false]; exact measurable_const

theorem firstCoord_eq_inner {d : ℕ} (hd : 0 < d) (y : Sph d) :
    firstCoord y = inner ℝ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
      (y : EuclideanSpace ℝ (Fin d)) := by
  simp [firstCoord, hd, EuclideanSpace.inner_single_left]

theorem cap_slice {d : ℕ} (hd : 0 < d) (x : Sph d) (τ : ℝ) :
    unifSphere d {y | τ ≤ ip x y} = unifSphere d {y | τ ≤ firstCoord y} := by
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hn : ‖(x : EuclideanSpace ℝ (Fin d))‖ = ‖e0‖ := by simp [e0]
  set A := Submodule.reflection (ℝ ∙ ((x : EuclideanSpace ℝ (Fin d)) - e0))ᗮ
  have hA : A x = e0 := Submodule.reflection_sub hn
  have hset : {y | τ ≤ ip x y} = rotS A ⁻¹' {z | τ ≤ firstCoord z} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [firstCoord_eq_inner hd]
    have : inner ℝ e0 ((rotS A y : Sph d) : EuclideanSpace ℝ (Fin d)) = ip x y := by
      simp only [rotS, ip]
      rw [← hA, LinearIsometryEquiv.inner_map_map]
    rw [this]
  rw [hset]
  exact (unifSphere_rot A).measure_preimage
    (measurableSet_le measurable_const (measurable_firstCoord d)).nullMeasurableSet

end RGGThreshold.RBB

open RGGThreshold RGGThreshold.RBB RGGDetect in
theorem rbb_cap (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) :
    RGGDetect.capProb d τ = (sphMarg d).real (Set.Ici τ) := by
  have hd0 : 0 < d := by omega
  have := unifSphere_isProb d (by omega)
  have hS : MeasurableSet {q : Sph d × Sph d | τ ≤ ip q.1 q.2} := by
    apply measurableSet_le measurable_const
    exact (continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable
  unfold capProb sphMarg
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS,
    Measure.map_apply (measurable_firstCoord d) measurableSet_Ici]
  have : ∀ x : Sph d, unifSphere d (Prod.mk x ⁻¹' {q : Sph d × Sph d | τ ≤ ip q.1 q.2}) =
      unifSphere d (firstCoord ⁻¹' Set.Ici τ) := fun x => cap_slice hd0 x τ
  simp_rw [this, lintegral_const, measure_univ, mul_one]

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

/-- cone over a subset of the sphere given by a predicate. -/
theorem cone_pred {d : ℕ} (P : V d → Prop) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph d | P (y : V d)} : Set (V d)) =
      {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ P (‖x‖⁻¹ • x)} := by
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, ⟨hc0, hc1⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hy1 : ‖(y : V d)‖ = 1 := by simp
    have hn : ‖c • (y : V d)‖ = c := by rw [norm_smul, hy1, Real.norm_eq_abs, abs_of_pos hc0, mul_one]
    refine ⟨by rw [hn]; exact hc0, by rw [hn]; exact hc1, ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]; exact hy
  · rintro ⟨h0, h1, hP⟩
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, hP, rfl⟩, ?_⟩
    · simp [norm_smul, h0.ne']
    · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

theorem nrm_smul_pos {m : ℕ} (z : V (m + 1)) {c : ℝ} (hc : 0 < c) : nrm (c • z) = nrm z := by
  apply Subtype.ext
  simp only [nrm, nrmF]
  by_cases hz : z = 0
  · simp [hz]
  · have : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [if_neg this, if_neg hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem tl_smul {m : ℕ} (c : ℝ) (x : V (m + 2)) : tl (c • x) = c • tl x := by
  ext j; simp [tl]

theorem norm_sq_split {m : ℕ} (x : V (m + 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖tl x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [tl]

theorem firstCoord_val {m : ℕ} (y : Sph (m + 2)) : firstCoord y = (y : V (m + 2)) 0 := by
  simp [firstCoord]

/-- The radial set for the slice at first coordinate `a`. -/
def radSet (A : Set ℝ) (a : ℝ) : Set ℝ :=
  {r | 0 < a ^ 2 + r ^ 2 ∧ a ^ 2 + r ^ 2 < 1 ∧ a / Real.sqrt (a ^ 2 + r ^ 2) ∈ A}

theorem measurableSet_radSet {A : Set ℝ} (hA : MeasurableSet A) (a : ℝ) :
    MeasurableSet (radSet A a) := by
  unfold radSet
  have hm : Measurable fun r : ℝ => a ^ 2 + r ^ 2 := by fun_prop
  refine (measurableSet_lt measurable_const hm).inter ((measurableSet_lt hm measurable_const).inter ?_)
  exact hA.preimage (by fun_prop)

noncomputable def PhiA (m : ℕ) (A : Set ℝ) : ENNReal :=
  ∫⁻ a, Measure.volumeIoiPow (Module.finrank ℝ (V (m + 1)) - 1) (Subtype.val ⁻¹' radSet A a)

theorem key_cone (m : ℕ) {A : Set ℝ} (hA : MeasurableSet A) {B : Set (Sph (m + 1))}
    (hB : MeasurableSet B) :
    (volume : Measure (V (m + 2))).toSphere {y | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} =
      (m + 2 : ℕ) * ((volume : Measure (V (m + 1))).toSphere B * PhiA m A) := by
  have hS : MeasurableSet {y : Sph (m + 2) | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} :=
    ((measurable_firstCoord _) hA).inter
      ((measurable_nrm m).comp ((measurable_tl m).comp measurable_subtype_coe) hB)
  rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin]
  congr 1
  -- rewrite the set via a predicate on vectors
  have hset : {y : Sph (m + 2) | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} =
      {y : Sph (m + 2) | (y : V (m + 2)) 0 ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} := by
    ext y; simp [firstCoord_val]
  rw [hset, cone_pred (d := m + 2) (fun v : V (m + 2) => v 0 ∈ A ∧ nrm (tl v) ∈ B)]
  set C' : Set (ℝ × V (m + 1)) :=
    {p | 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧
      p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) ∈ A ∧ nrm p.2 ∈ B} with hC'
  have hpre : {x : V (m + 2) | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧
      ((‖x‖⁻¹ • x) 0 ∈ A ∧ nrm (tl (‖x‖⁻¹ • x)) ∈ B)} = Xi ⁻¹' C' := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hC', Xi]
    have hsq := norm_sq_split x
    have hnx : Real.sqrt (x 0 ^ 2 + ‖tl x‖ ^ 2) = ‖x‖ := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnx, ← hsq]
    constructor
    · rintro ⟨h0, h1, hA', hB'⟩
      refine ⟨by positivity, by nlinarith [norm_nonneg x], ?_, ?_⟩
      · simpa [div_eq_inv_mul] using hA'
      · rwa [tl_smul, nrm_smul_pos _ (inv_pos.mpr h0)] at hB'
    · rintro ⟨h0, h1, hA', hB'⟩
      have hx0 : 0 < ‖x‖ := by
        rcases (norm_nonneg x).lt_or_eq with h | h
        · exact h
        · rw [← h] at h0; simp at h0
      refine ⟨hx0, by nlinarith [norm_nonneg x], ?_, ?_⟩
      · simpa [div_eq_inv_mul] using hA'
      · rwa [tl_smul, nrm_smul_pos _ (inv_pos.mpr hx0)]
  have hC'm : MeasurableSet C' := by
    have hq : Measurable fun p : ℝ × V (m + 1) => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
    refine (measurableSet_lt measurable_const hq).inter ((measurableSet_lt hq measurable_const).inter
      ((hA.preimage ?_).inter ((measurable_nrm m).comp measurable_snd hB)))
    exact measurable_fst.div (Real.continuous_sqrt.measurable.comp hq)
  rw [hpre, (Xi_mp m).measure_preimage hC'm.nullMeasurableSet, Measure.prod_apply hC'm, PhiA,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  · congr 1
    funext a
    have hslice : Prod.mk a ⁻¹' C' =ᵐ[volume] {z : V (m + 1) | z ≠ 0 ∧ ‖z‖ ∈ radSet A a ∧ nrm z ∈ B} := by
      have h0 : (volume : Measure (V (m + 1))) {0} = 0 := measure_singleton 0
      have : ∀ᵐ z ∂(volume : Measure (V (m + 1))), z ≠ 0 := by
        rw [ae_iff]; simpa using h0
      filter_upwards [this] with z hz
      simp only [Set.mem_preimage, hC', Set.mem_setOf_eq, radSet, eq_iff_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨hz, ⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨_, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    rw [measure_congr hslice, polar_slice m hB (measurableSet_radSet hA a)]

theorem ks (m : ℕ) :
    (unifSphere (m + 2)).map (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) =
      (sphMarg (m + 2)).prod (unifSphere (m + 1)) := by
  have hπ : Measurable (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) :=
    (measurable_firstCoord _).prodMk ((measurable_nrm m).comp ((measurable_tl m).comp
      measurable_subtype_coe))
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply hπ (hA.prod hB)]
  have hpre : (fun y : Sph (m + 2) => (firstCoord y, nrm (tl (y : V (m + 2))))) ⁻¹' (A ×ˢ B) =
      {y | firstCoord y ∈ A ∧ nrm (tl (y : V (m + 2))) ∈ B} := by
    ext y; simp
  have hA' : firstCoord ⁻¹' A = {y : Sph (m + 2) | firstCoord y ∈ A ∧
      nrm (tl (y : V (m + 2))) ∈ (Set.univ : Set (Sph (m + 1)))} := by
    ext y; simp
  rw [hpre, sphMarg, Measure.map_apply (measurable_firstCoord _) hA, hA']
  unfold unifSphere
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [key_cone m hA hB, key_cone m hA MeasurableSet.univ]
  set σ1 := (volume : Measure (V (m + 1))).toSphere
  have hne0 : σ1 Set.univ ≠ 0 := fun h =>
    (Measure.toSphere_ne_zero (volume : Measure (V (m + 1)))) (Measure.measure_univ_eq_zero.mp h)
  have hnt : σ1 Set.univ ≠ ⊤ := measure_ne_top _ _
  have hc : σ1 Set.univ * (σ1 Set.univ)⁻¹ = 1 := ENNReal.mul_inv_cancel hne0 hnt
  calc _ = (volume.toSphere Set.univ)⁻¹ * (↑(m + 2) * (σ1 B * PhiA m A)) *
        (σ1 Set.univ * (σ1 Set.univ)⁻¹) := by rw [hc, mul_one]
    _ = _ := by ring

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

/-- The inverse `t`-recursion: `t_k(y) = y_k / √(1 - ∑_{l<k} y_l²)`. -/
noncomputable def tc {D : ℕ} (y : V D) (k : ℕ) : ℝ :=
  (if h : k < D then y ⟨k, h⟩ else 0) /
    Real.sqrt (1 - ∑ l : Fin D, if l.val < k then y l ^ 2 else 0)

theorem measurable_tc (D k : ℕ) : Measurable fun v : V D => tc v k := by
  unfold tc
  have hc : ∀ l : Fin D, Measurable fun v : V D => v l :=
    fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable
  refine Measurable.div ?_ (Real.continuous_sqrt.measurable.comp
    (measurable_const.sub (Finset.measurable_sum _ fun l _ => ?_)))
  · by_cases h : k < D
    · simp only [h, dite_true]; exact hc _
    · simp only [h, dite_false]; exact measurable_const
  · by_cases h : l.val < k
    · simp only [h, if_true]; exact (hc l).pow_const 2
    · simp only [h, if_false]; exact measurable_const

theorem tc_zero {D : ℕ} (hD : 0 < D) (y : V D) : tc y 0 = y ⟨0, hD⟩ := by
  simp [tc, hD]

theorem tc_succ {m : ℕ} (y : V (m + 2)) (hy : ‖y‖ = 1) (hz : tl y ≠ 0) (k : ℕ) :
    tc y (k + 1) = tc (nrmF (tl y)) k := by
  set s := ‖tl y‖ with hs
  have hs0 : 0 < s := norm_pos_iff.mpr hz
  have hsq : s ^ 2 = 1 - y 0 ^ 2 := by
    have := norm_sq_split y; rw [hy] at this; linarith
  have hn : nrmF (tl y) = s⁻¹ • tl y := by simp [nrmF, hz, hs]
  rw [hn]
  simp only [tc]
  set T := ∑ l : Fin (m + 1), (if l.val < k then (y l.succ) ^ 2 else 0) with hT
  have hsum1 : (∑ l : Fin (m + 2), if l.val < k + 1 then y l ^ 2 else 0) = y 0 ^ 2 + T := by
    rw [Fin.sum_univ_succ]
    simp [hT, Fin.val_succ]
  have hsum2 : (∑ l : Fin (m + 1), if l.val < k then ((s⁻¹ • tl y) l) ^ 2 else 0) = s⁻¹ ^ 2 * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [tl, mul_pow]
  rw [hsum1, hsum2]
  have hnum : (if h : k < m + 1 then (s⁻¹ • tl y) ⟨k, h⟩ else 0) =
      s⁻¹ * (if h : k + 1 < m + 2 then y ⟨k + 1, h⟩ else 0) := by
    by_cases h : k < m + 1
    · have h' : k + 1 < m + 2 := by omega
      simp only [h, h', dite_true]
      simp [tl]
    · have h' : ¬ k + 1 < m + 2 := by omega
      simp [h, h']
  rw [hnum]
  have h1 : 1 - s⁻¹ ^ 2 * T = s⁻¹ ^ 2 * (1 - y 0 ^ 2 - T) := by
    rw [← hsq]; field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_div_mul_left _ _
    (inv_ne_zero hs0.ne'), sub_sub]

theorem tl_eq_zero_iff_mem_span {m : ℕ} (x : V (m + 2)) (hx : tl x = 0) :
    x = x 0 • (EuclideanSpace.single 0 1 : V (m + 2)) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · have : x i.succ = tl x i := by simp [tl]
    rw [this, hx]; simp

theorem null_tl_zero (m : ℕ) : unifSphere (m + 2) {y | tl (y : V (m + 2)) = 0} = 0 := by
  have hS : MeasurableSet {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} :=
    (measurableSet_singleton 0).preimage ((measurable_tl m).comp measurable_subtype_coe)
  unfold unifSphere
  rw [Measure.smul_apply, Measure.toSphere_apply' _ hS]
  set W : Submodule ℝ (V (m + 2)) := ℝ ∙ (EuclideanSpace.single 0 1 : V (m + 2))
  have hW : W ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single 1 1 : V (m + 2)) ∈ W := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have := congrArg (fun v : V (m + 2) => v 1) hc
    simp at this
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} : Set (V (m + 2)))
      ⊆ (W : Set (V (m + 2))) := by
    have := cone_pred (d := m + 2) (fun v => tl v = 0)
    rw [this]
    rintro x ⟨h0, _, hx⟩
    rw [tl_smul, smul_eq_zero] at hx
    rcases hx with hx | hx
    · exact absurd hx (inv_ne_zero h0.ne')
    · rw [tl_eq_zero_iff_mem_span x hx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have : (volume : Measure (V (m + 2))) (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {y : Sph (m + 2) | tl (y : V (m + 2)) = 0} : Set (V (m + 2)))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule _ W hW)
  rw [this]; simp

/-- Sequential decomposition of the uniform measure. -/
theorem seq_decomp : ∀ (j m : ℕ), j ≤ m →
    (unifSphere (m + 1)).map (fun y : Sph (m + 1) => fun k : Fin j => tc (y : V (m + 1)) k) =
      Measure.pi (fun k : Fin j => sphMarg (m + 1 - k)) := by
  intro j
  induction j with
  | zero =>
    intro m _
    have := unifSphere_isProb (m + 1) (by omega)
    ext s hs
    rw [Measure.map_apply (measurable_pi_iff.2 fun k => k.elim0) hs]
    rcases s.eq_empty_or_nonempty with h | ⟨f, hf⟩
    · simp [h]
    · have : s = Set.univ := by
        ext g; simp only [Set.mem_univ, iff_true]
        have : g = f := funext fun k => k.elim0
        rw [this]; exact hf
      subst this
      simp [Measure.pi_univ]
  | succ j ih =>
    intro m hjm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hP := unifSphere_isProb (m' + 2) (by omega)
    set π : Sph (m' + 2) → ℝ × Sph (m' + 1) := fun y => (firstCoord y, nrm (tl (y : V (m' + 2))))
    have hπ : Measurable π :=
      (measurable_firstCoord _).prodMk ((measurable_nrm m').comp ((measurable_tl m').comp
        measurable_subtype_coe))
    set Fj : Sph (m' + 1) → (Fin j → ℝ) := fun w k => tc (w : V (m' + 1)) k
    have hFj : Measurable Fj := measurable_pi_iff.2 fun k =>
      (measurable_tc _ _).comp measurable_subtype_coe
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
    set G : ℝ × Sph (m' + 1) → (Fin (j + 1) → ℝ) := fun p => e.symm (p.1, Fj p.2)
    have hG : Measurable G := e.symm.measurable.comp (measurable_fst.prodMk (hFj.comp measurable_snd))
    have hae : (fun y : Sph (m' + 2) => fun k : Fin (j + 1) => tc (y : V (m' + 2)) k)
        =ᵐ[unifSphere (m' + 2)] G ∘ π := by
      have : ∀ᵐ y ∂(unifSphere (m' + 2)), tl ((y : Sph (m' + 2)) : V (m' + 2)) ≠ 0 := by
        rw [ae_iff]; simpa using null_tl_zero m'
      filter_upwards [this] with y hy
      funext k
      simp only [Function.comp_apply, G, π, Fj, e]
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, tc_zero, firstCoord]
      · simp only [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, MeasurableEquiv.symm_mk,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm_symm, Fin.insertNth_zero',
          Fin.cons_succ, Fin.val_succ]
        exact tc_succ _ (by simp) hy i
    rw [Measure.map_congr hae, ← Measure.map_map hG hπ]
    have hks := ks m'
    rw [hks]
    have h2 : ((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map G =
        ((sphMarg (m' + 2)).prod ((unifSphere (m' + 1)).map Fj)).map e.symm := by
      calc ((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map G
          = (((sphMarg (m' + 2)).prod (unifSphere (m' + 1))).map (Prod.map id Fj)).map e.symm := by
            rw [Measure.map_map e.symm.measurable (measurable_id.prodMap hFj)]; rfl
        _ = _ := by rw [← Measure.map_prod_map _ _ measurable_id hFj, Measure.map_id]
    rw [h2, ih m' (by omega)]
    have hmp := (measurePreserving_piFinSuccAbove
      (fun k : Fin (j + 1) => sphMarg (m' + 1 + 1 - k)) 0).symm
    have h0 : sphMarg (m' + 1 + 1 - ((0 : Fin (j + 1)) : ℕ)) = sphMarg (m' + 2) := by simp
    have hs : (fun k : Fin j => sphMarg (m' + 1 + 1 - (((0 : Fin (j + 1)).succAbove k : Fin (j + 1)) : ℕ)))
        = fun k : Fin j => sphMarg (m' + 1 - (k : ℕ)) := by
      funext k
      simp only [Fin.succAbove_zero, Fin.val_succ]
      congr 1; omega
    rw [h0, hs] at hmp
    exact hmp.map_eq

end RGGThreshold.RBB

open MeasureTheory

namespace RGGThreshold.RBB

open RGGDetect

section Householder
variable {d : ℕ}

noncomputable def tailm (m : ℕ) (v : V d) : V d :=
  WithLp.toLp 2 (fun k : Fin d => if m ≤ k.val then v k else 0)

noncomputable def headm (m : ℕ) (v : V d) : V d :=
  WithLp.toLp 2 (fun k : Fin d => if k.val < m then v k else 0)

theorem head_add_tail (m : ℕ) (v : V d) : headm m v + tailm m v = v := by
  ext k; simp only [headm, tailm, PiLp.add_apply]
  by_cases h : k.val < m
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

noncomputable def hvec (m : Fin d) (v : V d) : V d :=
  tailm m v - ‖tailm m v‖ • EuclideanSpace.single m 1

noncomputable def Rm (m : Fin d) (v : V d) : V d ≃ₗᵢ[ℝ] V d :=
  Submodule.reflection (ℝ ∙ hvec m v)ᗮ

theorem Rm_apply (m : Fin d) (v x : V d) :
    Rm m v x = x - (2 * (inner ℝ (hvec m v) x / ‖hvec m v‖ ^ 2)) • hvec m v := by
  rw [Rm, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

theorem continuous_hvec (m : Fin d) : Continuous fun v : V d => hvec m v := by
  have ht : Continuous (tailm (d := d) m.val) := by
    unfold tailm
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases h : m.val ≤ k.val
    · simp only [h, if_true]; exact (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    · simp only [h, if_false]; exact continuous_const
  unfold hvec
  exact ht.sub (ht.norm.smul continuous_const)

theorem measurable_Rm' {X : Type*} [MeasurableSpace X] (c : Fin d) {f g : X → V d}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => Rm c (f x) (g x) := by
  simp_rw [Rm_apply]
  have h1 : Measurable fun x => hvec c (f x) := (continuous_hvec c).measurable.comp hf
  exact hg.sub ((measurable_const.mul ((h1.inner hg).div (h1.norm.pow_const 2))).smul h1)

theorem inner_hvec_eq_zero (m : Fin d) (v x : V d) (hx : ∀ k : Fin d, m.val ≤ k.val → x k = 0) :
    inner ℝ (hvec m v) x = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : m.val ≤ k.val
  · simp [hx k h]
  · have hk : k ≠ m := fun e => h (e ▸ le_refl _)
    have h' : ¬ m ≤ k := h
    simp [hvec, tailm, h', EuclideanSpace.single_apply, hk]

theorem Rm_fix (m : Fin d) (v x : V d) (hx : ∀ k : Fin d, m.val ≤ k.val → x k = 0) :
    Rm m v x = x := by
  rw [Rm_apply, inner_hvec_eq_zero m v x hx]; simp

noncomputable def canv (m : Fin d) (v : V d) : V d :=
  headm m v + ‖tailm m v‖ • EuclideanSpace.single m 1

theorem Rm_self (m : Fin d) (v : V d) : Rm m v v = canv m v := by
  rw [show Rm m v v = Rm m v (headm m v + tailm m v) by rw [head_add_tail]]
  rw [map_add, Rm_fix m v (headm m v) (fun k hk => by
    have h' : ¬ k < m := not_lt.mpr hk
    simp [headm, h'])]
  congr 1
  have hn : ‖tailm m v‖ = ‖‖tailm m v‖ • (EuclideanSpace.single m 1 : V d)‖ := by
    rw [norm_smul, norm_norm]; simp
  exact Submodule.reflection_sub hn

theorem canv_supp (m : Fin d) (v : V d) (k : Fin d) (hk : m.val < k.val) : canv m v k = 0 := by
  have : k ≠ m := fun e => by rw [e] at hk; exact lt_irrefl _ hk
  have h' : ¬ k < m := not_lt.mpr (le_of_lt hk)
  simp [canv, headm, h', EuclideanSpace.single_apply, this]

theorem norm_tailm_sq (m : ℕ) (v : V d) :
    ‖tailm m v‖ ^ 2 = ‖v‖ ^ 2 - ∑ k : Fin d, (if k.val < m then v k ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k.val < m
  · simp [tailm, h, not_le.mpr h]
  · simp [tailm, h, le_of_not_gt h]

theorem inner_canv (m : Fin d) (v w : V d) :
    inner ℝ (canv m v) w = ∑ k : Fin d, (if k.val < m.val then v k * w k else 0) +
      ‖tailm m v‖ * w m := by
  rw [canv, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, map_one, one_mul]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh : (headm m.val v) k = if k.val < m.val then v k else 0 := rfl
  rw [hh]
  split_ifs <;> simp [mul_comm]

end Householder

section Canon
variable {n d : ℕ}

def cI (hnd : n ≤ d) (i : Fin n) : Fin d := ⟨i.val, lt_of_lt_of_le i.2 hnd⟩

noncomputable def stepS (hnd : n ≤ d) (m : Fin n) (x : Config n d) : Config n d :=
  fun j => if m < j then rotS (Rm (cI hnd m) (x m)) (x j) else x j

theorem measurable_rot_pair (c : Fin d) :
    Measurable fun q : Sph d × Sph d => rotS (Rm c (q.1 : V d)) q.2 := by
  exact (measurable_Rm' c (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk

noncomputable def gS (hnd : n ≤ d) (m : Fin n) (a : ∀ j : {j : Fin n // j ≤ m}, Sph d)
    (b : ∀ j : {j : Fin n // ¬ j ≤ m}, Sph d) : ∀ j : {j : Fin n // ¬ j ≤ m}, Sph d :=
  fun j => rotS (Rm (cI hnd m) (a ⟨m, le_refl m⟩ : V d)) (b j)

theorem measurable_gS (hnd : n ≤ d) (m : Fin n) : Measurable (Function.uncurry (gS hnd m)) := by
  refine measurable_pi_lambda _ fun j => ?_
  have h1 : Measurable fun q : (∀ j : {j : Fin n // j ≤ m}, Sph d) × (∀ j : {j : Fin n // ¬ j ≤ m}, Sph d) =>
      ((q.1 ⟨m, le_refl m⟩ : Sph d) : V d) :=
    measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_fst)
  have h2 : Measurable fun q : (∀ j : {j : Fin n // j ≤ m}, Sph d) × (∀ j : {j : Fin n // ¬ j ≤ m}, Sph d) =>
      ((q.2 j : Sph d) : V d) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  have h3 : Measurable fun q : (∀ j : {j : Fin n // j ≤ m}, Sph d) × (∀ j : {j : Fin n // ¬ j ≤ m}, Sph d) =>
      rotS (Rm (cI hnd m) ((q.1 ⟨m, le_refl m⟩ : Sph d) : V d)) (q.2 j) :=
    (measurable_Rm' (cI hnd m) h1 h2).subtype_mk
  exact h3

theorem stepS_mp (hnd : n ≤ d) (m : Fin n) :
    MeasurePreserving (stepS hnd m) (prior n d) (prior n d) := by
  have hE := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => unifSphere d) (fun j => j ≤ m)
  have hT : MeasurePreserving (fun q : (∀ j : {j : Fin n // j ≤ m}, Sph d) ×
      (∀ j : {j : Fin n // ¬ j ≤ m}, Sph d) => (q.1, gS hnd m q.1 q.2))
      ((Measure.pi fun _ : {j : Fin n // j ≤ m} => unifSphere d).prod
        (Measure.pi fun _ : {j : Fin n // ¬ j ≤ m} => unifSphere d))
      ((Measure.pi fun _ : {j : Fin n // j ≤ m} => unifSphere d).prod
        (Measure.pi fun _ : {j : Fin n // ¬ j ≤ m} => unifSphere d)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) (measurable_gS hnd m)
      (Filter.Eventually.of_forall fun a =>
        (measurePreserving_pi _ _ fun _ => unifSphere_rot _).map_eq)
  have hc := hE.symm.comp (hT.comp hE)
  unfold prior
  convert hc using 1
  funext x j
  simp only [Function.comp_apply, stepS, gS, MeasurableEquiv.piEquivPiSubtypeProd,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_symm_apply,
    Equiv.piEquivPiSubtypeProd_apply]
  by_cases h : j ≤ m
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

noncomputable def canon (hnd : n ≤ d) : ℕ → Config n d → Config n d
  | 0 => id
  | k + 1 => fun x => if h : k < n then stepS hnd ⟨k, h⟩ (canon hnd k x) else canon hnd k x

theorem canon_mp (hnd : n ≤ d) (k : ℕ) : MeasurePreserving (canon hnd k) (prior n d) (prior n d) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    by_cases h : k < n
    · have : canon hnd (k + 1) = stepS hnd ⟨k, h⟩ ∘ canon hnd k := by
        funext x; simp [canon, h]
      rw [this]; exact (stepS_mp hnd _).comp ih
    · have : canon hnd (k + 1) = canon hnd k := by funext x; simp [canon, h]
      rw [this]; exact ih

theorem canon_succ_apply (hnd : n ≤ d) (k : ℕ) (hk : k < n) (x : Config n d) (j : Fin n) :
    canon hnd (k + 1) x j = if k < j.val then
      rotS (Rm (cI hnd ⟨k, hk⟩) (canon hnd k x ⟨k, hk⟩)) (canon hnd k x j) else canon hnd k x j := by
  simp only [canon, hk, dite_true, stepS]
  rfl

/-- F2: index `a` is frozen from step `a` on. -/
theorem canon_frozen (hnd : n ≤ d) (x : Config n d) (a : Fin n) :
    ∀ k, a.val ≤ k → canon hnd k x a = canon hnd a.val x a := by
  intro k hk
  induction k with
  | zero => have : a.val = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge a.val (k + 1) with h | h
    · by_cases hkn : k < n
      · rw [canon_succ_apply hnd k hkn x a, if_neg (by omega), ih (by omega)]
      · simp only [canon, hkn, dite_false]; exact ih (by omega)
    · have : a.val = k + 1 := by omega
      rw [this]

/-- F1: inner products among not-yet-frozen points are preserved. -/
theorem canon_inner (hnd : n ≤ d) (x : Config n d) (a b : Fin n) :
    ∀ k, k ≤ a.val → k ≤ b.val → ip (canon hnd k x a) (canon hnd k x b) = ip (x a) (x b) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro ha hb
    have hkn : k < n := by omega
    rw [canon_succ_apply hnd k hkn x a, canon_succ_apply hnd k hkn x b, if_pos (by omega),
      if_pos (by omega)]
    simp only [ip, rotS, LinearIsometryEquiv.inner_map_map]
    exact ih (by omega) (by omega)

noncomputable def cvec (hnd : n ≤ d) (x : Config n d) (a : Fin n) : V d :=
  canv (cI hnd a) (canon hnd a.val x a : V d)

theorem canon_cvec (hnd : n ≤ d) (x : Config n d) (a b : Fin n) (hab : a < b) :
    ∀ k, a.val < k → k ≤ b.val → inner ℝ (cvec hnd x a) (canon hnd k x b : V d) = ip (x a) (x b) := by
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k ih =>
    have hkn : k < n := by omega
    rw [canon_succ_apply hnd k hkn x b, if_pos (by omega)]
    rcases Nat.lt_or_ge a.val k with h | h
    · -- `cvec` is fixed by the reflection at step k
      have hfix : Rm (cI hnd ⟨k, hkn⟩) (canon hnd k x ⟨k, hkn⟩) (cvec hnd x a) = cvec hnd x a :=
        Rm_fix _ _ _ (fun c hc => canv_supp _ _ _ (by simp [cI] at hc ⊢; omega))
      simp only [rotS]
      rw [← hfix, LinearIsometryEquiv.inner_map_map]
      exact ih h (by omega)
    · have hka : k = a.val := by omega
      subst hka
      have hfa : (⟨a.val, hkn⟩ : Fin n) = a := rfl
      simp only [rotS, hfa, cvec]
      rw [← Rm_self, LinearIsometryEquiv.inner_map_map]
      exact canon_inner hnd x a b a.val le_rfl (by omega)

/-- The Gram formula in terms of canonical coordinates. -/
noncomputable def gramF (hnd : n ≤ d) (z : Config n d) (i j : Fin n) : ℝ :=
  ∑ k : Fin d, (if k.val < i.val then (z i : V d) k * (z j : V d) k else 0) +
    Real.sqrt (1 - ∑ k : Fin d, (if k.val < i.val then (z i : V d) k ^ 2 else 0)) * (z j : V d) (cI hnd i)

theorem gram_canon (hnd : n ≤ d) (x : Config n d) (i j : Fin n) (hij : i < j) :
    ip (x i) (x j) = gramF hnd (canon hnd n x) i j := by
  have h1 := canon_cvec hnd x i j hij j.val hij le_rfl
  rw [← h1, cvec, inner_canv]
  unfold gramF
  rw [canon_frozen hnd x i n (by omega), canon_frozen hnd x j n (by omega)]
  congr 2
  have hu : ‖(canon hnd i.val x i : V d)‖ = 1 := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), norm_tailm_sq, hu, one_pow]
  rfl

end Canon

end RGGThreshold.RBB

open MeasureTheory
open scoped Pointwise

namespace RGGThreshold.RBB

open RGGDetect

section Alg

/-- partial sums of squares -/
noncomputable def Ssum {D : ℕ} (y : V D) (k : ℕ) : ℝ := ∑ l : Fin D, if l.val < k then y l ^ 2 else 0

/-- coordinate with zero padding -/
noncomputable def co {D : ℕ} (y : V D) (k : ℕ) : ℝ := if h : k < D then y ⟨k, h⟩ else 0

theorem tc_eq {D : ℕ} (y : V D) (k : ℕ) : tc y k = co y k / Real.sqrt (1 - Ssum y k) := rfl

theorem Ssum_zero {D : ℕ} (y : V D) : Ssum y 0 = 0 := by simp [Ssum]

theorem Ssum_succ {D : ℕ} (y : V D) (k : ℕ) : Ssum y (k + 1) = Ssum y k + co y k ^ 2 := by
  unfold Ssum co
  by_cases h : k < D
  · have : ∀ l : Fin D, (if l.val < k + 1 then y l ^ 2 else 0) =
        (if l.val < k then y l ^ 2 else 0) + (if l = ⟨k, h⟩ then y l ^ 2 else 0) := by
      intro l
      by_cases h1 : l.val < k
      · have h2 : l ≠ ⟨k, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        rw [if_pos (by omega), if_pos h1, if_neg h2, add_zero]
      · by_cases h3 : l.val = k
        · have h2 : l = ⟨k, h⟩ := Fin.ext h3
          rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · have h2 : l ≠ ⟨k, h⟩ := fun e => h3 (by rw [e])
          rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [h]
  · rw [dif_neg h]
    have : ∀ l : Fin D, (if l.val < k + 1 then y l ^ 2 else 0) = (if l.val < k then y l ^ 2 else 0) := by
      intro l; rw [if_pos (by omega), if_pos (by omega)]
    rw [Finset.sum_congr rfl fun l _ => this l]; ring

theorem Ssum_le {D : ℕ} (y : V D) (hy : ‖y‖ = 1) (k : ℕ) : Ssum y k ≤ 1 := by
  have h1 : ‖y‖ ^ 2 = ∑ l : Fin D, y l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hy, one_pow] at h1
  rw [h1]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem Pp_eq {D : ℕ} (y : V D) (hy : ‖y‖ = 1) :
    ∀ k, ∏ l ∈ Finset.range k, Real.sqrt (1 - tc y l ^ 2) = Real.sqrt (1 - Ssum y k) := by
  intro k
  induction k with
  | zero => simp [Ssum_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Ssum_succ, tc_eq]
    have h1 := Ssum_le y hy k
    have hle := Ssum_le y hy (k + 1)
    rw [Ssum_succ] at hle
    have ha0 : 0 ≤ 1 - Ssum y k := sub_nonneg.mpr h1
    rcases ha0.lt_or_eq with hpos | hz
    · have hne : 1 - Ssum y k ≠ 0 := hpos.ne'
      rw [← Real.sqrt_mul ha0, div_pow, Real.sq_sqrt ha0]
      congr 1
      field_simp
      ring
    · have hS : Ssum y k = 1 := by linarith
      have hc : co y k = 0 := by
        have : co y k ^ 2 ≤ 0 := by linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
      rw [hS, hc]; simp

theorem tP {D : ℕ} (y : V D) (hy : ‖y‖ = 1) (k : ℕ) :
    tc y k * Real.sqrt (1 - Ssum y k) = co y k := by
  rw [tc_eq]
  have hle := Ssum_le y hy (k + 1)
  rw [Ssum_succ] at hle
  have ha0 : 0 ≤ 1 - Ssum y k := by have := Ssum_le y hy k; linarith
  rcases ha0.lt_or_eq with hpos | hz
  · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  · have hc : co y k = 0 := by
      have : co y k ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    rw [hc]; simp

theorem prod_fin_ite (n k : ℕ) (hk : k ≤ n) (g : ℕ → ℝ) :
    ∏ l : Fin n, (if l.val < k then g l.val else 1) = ∏ l ∈ Finset.range k, g l := by
  rw [Fin.prod_univ_eq_prod_range (fun l => if l < k then g l else 1), ← Finset.prod_filter]
  congr 1
  ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem sum_fin_ite (n k : ℕ) (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ l : Fin n, (if l.val < k then g l.val else 0) = ∑ l ∈ Finset.range k, g l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < k then g l else 0), ← Finset.sum_filter]
  congr 1
  ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega

end Alg

section Graph
variable {n d : ℕ}

/-- The `t`-array of a configuration (no canonicalization). -/
noncomputable def Y0 (x : Config n d) : Fin n → Fin n → ℝ :=
  fun i k => if k < i then tc (x i : V d) k.val else 0

theorem tW_lt (x : Config n d) (i k : Fin n) (hk : k < i) :
    tW (Y0 x) i k = co (x i : V d) k.val := by
  have hy : ‖(x i : V d)‖ = 1 := by simp
  unfold tW
  rw [if_pos hk]
  have hprod : (∏ l : Fin n, (if l < k then Real.sqrt (1 - Y0 x i l ^ 2) else 1)) =
      ∏ l : Fin n, (if l.val < k.val then (fun m => Real.sqrt (1 - tc (x i : V d) m ^ 2)) l.val
        else 1) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l < k
    · have hl' : l.val < k.val := hl
      rw [if_pos hl, if_pos hl']
      simp only [Y0, if_pos (lt_trans hl hk)]
    · have hl' : ¬ l.val < k.val := hl
      rw [if_neg hl, if_neg hl']
  rw [hprod, prod_fin_ite n k.val k.2.le (fun m => Real.sqrt (1 - tc (x i : V d) m ^ 2)), Pp_eq _ hy]
  simp only [Y0, if_pos hk]
  exact tP _ hy _

theorem tW_diag (x : Config n d) (i : Fin n) :
    tW (Y0 x) i i = Real.sqrt (1 - Ssum (x i : V d) i.val) := by
  have hy : ‖(x i : V d)‖ = 1 := by simp
  unfold tW
  rw [if_neg (lt_irrefl _), if_pos rfl]
  have hprod : (∏ l : Fin n, (if l < i then Real.sqrt (1 - Y0 x i l ^ 2) else 1)) =
      ∏ l : Fin n, (if l.val < i.val then (fun m => Real.sqrt (1 - tc (x i : V d) m ^ 2)) l.val
        else 1) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l < i
    · have hl' : l.val < i.val := hl
      rw [if_pos hl, if_pos hl']
      simp only [Y0, if_pos hl]
    · have hl' : ¬ l.val < i.val := hl
      rw [if_neg hl, if_neg hl']
  rw [hprod, prod_fin_ite n i.val i.2.le (fun m => Real.sqrt (1 - tc (x i : V d) m ^ 2)), Pp_eq _ hy]

theorem tW_gt (x : Config n d) (i k : Fin n) (hk : i < k) : tW (Y0 x) i k = 0 := by
  unfold tW
  rw [if_neg (not_lt.mpr hk.le), if_neg hk.ne']

theorem tW_sum (hnd : n ≤ d) (x : Config n d) (i j : Fin n) (hij : i < j) :
    ∑ k, tW (Y0 x) i k * tW (Y0 x) j k = gramF hnd x i j := by
  have hterm : ∀ k : Fin n, tW (Y0 x) i k * tW (Y0 x) j k =
      (if k.val < i.val then (fun m => co (x i : V d) m * co (x j : V d) m) k.val else 0) +
        (if k = i then Real.sqrt (1 - Ssum (x i : V d) i.val) * co (x j : V d) i.val else 0) := by
    intro k
    rcases lt_trichotomy k i with h | h | h
    · have h' : k.val < i.val := h
      rw [if_pos h', if_neg h.ne, add_zero, tW_lt x i k h, tW_lt x j k (lt_trans h hij)]
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, tW_diag, tW_lt x j k hij]
    · have h' : ¬ k.val < i.val := fun e => absurd (show k < i from e) (not_lt.mpr h.le)
      rw [if_neg h', if_neg h.ne', add_zero, tW_gt x i k h, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _),
    sum_fin_ite n i.val i.2.le (fun m => co (x i : V d) m * co (x j : V d) m)]
  unfold gramF
  have hd : ∀ k : Fin d, (if k.val < i.val then (x i : V d) k * (x j : V d) k else 0) =
      (if k.val < i.val then (fun m => co (x i : V d) m * co (x j : V d) m) k.val else 0) := by
    intro k
    simp only [co, dif_pos k.2]
  rw [Finset.sum_congr rfl fun k _ => hd k,
    sum_fin_ite d i.val (by have := i.2; omega) (fun m => co (x i : V d) m * co (x j : V d) m)]
  congr 1
  have hc : (x j : V d) (cI hnd i) = co (x j : V d) i.val := by
    simp only [co, cI, dif_pos (lt_of_lt_of_le i.2 hnd)]
  rw [hc]
  rfl

theorem gram_sym (t : Fin n → Fin n → ℝ) (i j : Fin n) :
    ∑ k, tW t i k * tW t j k = ∑ k, tW t j k * tW t i k :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem tGraph_canon (hnd : n ≤ d) (τ : ℝ) (x : Config n d) :
    tGraph τ (Y0 (canon hnd n x)) = rggGraph τ x := by
  ext i j
  show (i ≠ j ∧ τ ≤ ∑ k, tW (Y0 (canon hnd n x)) i k * tW (Y0 (canon hnd n x)) j k) ↔
    (i ≠ j ∧ τ ≤ ip (x i) (x j))
  refine and_congr_right fun hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · rw [tW_sum hnd _ i j h, ← gram_canon hnd x i j h]
  · rw [gram_sym, tW_sum hnd _ j i h, ← gram_canon hnd x j i h]
    unfold ip
    rw [real_inner_comm]

end Graph

section Law
variable {n d : ℕ}

theorem zext (i n : ℕ) (hi : i ≤ n) (μ : ℕ → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)] :
    (Measure.pi fun k : Fin i => μ k).map
        (fun u : Fin i → ℝ => fun k : Fin n => if h : k.val < i then u ⟨k.val, h⟩ else 0) =
      Measure.pi fun k : Fin n => if k.val < i then μ k else Measure.dirac 0 := by
  set Z : (Fin i → ℝ) → (Fin n → ℝ) :=
    fun u k => if h : k.val < i then u ⟨k.val, h⟩ else 0 with hZdef
  have hZ : Measurable Z := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases h : k.val < i
    · simp only [hZdef, h, dite_true]; exact measurable_pi_apply _
    · simp only [hZdef, h, dite_false]; exact measurable_const
  haveI : ∀ k : Fin n, SigmaFinite (if k.val < i then μ k else Measure.dirac (0 : ℝ)) := by
    intro k; split_ifs <;> infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hZ (MeasurableSet.univ_pi hs)]
  have hR : ∀ k : Fin n, (if k.val < i then μ k else Measure.dirac (0 : ℝ)) (s k) =
      if k.val < i then μ k (s k) else (s k).indicator 1 (0 : ℝ) := by
    intro k; split_ifs
    · rfl
    · exact Measure.dirac_apply' _ (hs k)
  rw [Finset.prod_congr rfl fun k _ => hR k]
  by_cases P : ∀ k : Fin n, ¬ k.val < i → (0 : ℝ) ∈ s k
  · have hpre : Z ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin i => s ⟨k.val, by omega⟩) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h k
        have := h ⟨k.val, by omega⟩
        simpa only [hZdef, k.2, dite_true] using this
      · intro h k
        by_cases hk : k.val < i
        · simp only [hZdef, hk, dite_true]; exact h ⟨k.val, hk⟩
        · simp only [hZdef, hk, dite_false]; exact P k hk
    rw [hpre, Measure.pi_pi]
    set g : ℕ → ENNReal := fun k => if h : k < n then μ k (s ⟨k, h⟩) else 1 with hg
    have e1 : (∏ k : Fin i, μ k (s ⟨k.val, by omega⟩)) = ∏ k ∈ Finset.range i, g k := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [hg, dif_pos (show k.val < n by omega)]
    have e2 : (∏ k : Fin n, if k.val < i then μ k (s k) else (s k).indicator 1 (0 : ℝ)) =
        ∏ k ∈ Finset.range n, if k < i then g k else 1 := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => if k < i then g k else 1)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k.val < i
      · simp only [hk, if_true, hg, dif_pos k.2]
      · simp only [hk, if_false]; rw [Set.indicator_of_mem (P k hk)]; rfl
    rw [e1, e2, ← Finset.prod_filter]
    congr 1
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · push_neg at P
    obtain ⟨k, hk, h0⟩ := P
    have hpre : Z ⁻¹' Set.univ.pi s = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨k, ?_⟩
      simp only [hZdef]
      rw [dif_neg (not_lt.mpr hk)]
      exact h0
    rw [hpre, measure_empty]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [not_lt.mpr hk, h0]

theorem sphMarg_isProb (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (sphMarg m) := by
  haveI := unifSphere_isProb m hm
  unfold sphMarg
  exact Measure.isProbabilityMeasure_map (measurable_firstCoord _).aemeasurable

/-- the row map -/
noncomputable def rowF (i : Fin n) (y : Sph d) : Fin n → ℝ :=
  fun k => if k < i then tc (y : V d) k.val else 0

theorem measurable_rowF (i : Fin n) : Measurable (rowF (n := n) (d := d) i) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases h : k < i
  · simp only [rowF, h, if_true]; exact (measurable_tc _ _).comp measurable_subtype_coe
  · simp only [rowF, h, if_false]; exact measurable_const

theorem row_law (hnd : n ≤ d) (i : Fin n) :
    (unifSphere d).map (rowF i) = Measure.pi (fun k => tComp n d i k) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := i.2; omega⟩
  have hsd := seq_decomp i.val m (by have := i.2; omega)
  have hF : Measurable fun y : Sph (m + 1) => fun k : Fin i.val => tc (y : V (m + 1)) k :=
    measurable_pi_iff.2 fun k => (measurable_tc _ _).comp measurable_subtype_coe
  have hfun : rowF (n := n) (d := m + 1) i =
      (fun u : Fin i.val → ℝ => fun k : Fin n => if h : k.val < i.val then u ⟨k.val, h⟩ else 0) ∘
        (fun y : Sph (m + 1) => fun k : Fin i.val => tc (y : V (m + 1)) k) := by
    funext y k
    simp only [rowF, Function.comp_apply]
    by_cases h : k < i
    · have h' : k.val < i.val := h
      rw [if_pos h, dif_pos h']
    · have h' : ¬ k.val < i.val := h
      rw [if_neg h, dif_neg h']
  haveI : ∀ k, IsFiniteMeasure (sphMarg (m + 1 - k)) := fun k => inferInstance
  have hZ : Measurable fun u : Fin i.val → ℝ => fun k : Fin n =>
      if h : k.val < i.val then u ⟨k.val, h⟩ else 0 := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases h : k.val < i.val
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  rw [hfun, ← Measure.map_map hZ hF, hsd,
    zext i.val n i.2.le (fun k => sphMarg (m + 1 - k))]
  congr 1

theorem Y0_eq (x : Config n d) : Y0 x = fun i => rowF i (x i) := rfl

theorem measurable_Y0 : Measurable (Y0 (n := n) (d := d)) := by
  rw [show (Y0 (n := n) (d := d)) = fun x i => rowF i (x i) from rfl]
  exact measurable_pi_lambda _ fun i => (measurable_rowF i).comp (measurable_pi_apply i)

theorem prior_map_Y0 (hnd : n ≤ d) : (prior n d).map Y0 = tLaw n d := by
  unfold prior tLaw
  rw [show (Y0 (n := n) (d := d)) = fun x i => rowF i (x i) from rfl]
  haveI : ∀ i : Fin n, SigmaFinite ((unifSphere d).map (rowF (n := n) (d := d) i)) := by
    intro i; rw [row_law hnd i]; infer_instance
  rw [Measure.pi_map_pi (fun i => (measurable_rowF i).aemeasurable)]
  congr 1
  funext i
  exact row_law hnd i

theorem measurable_tW (i k : Fin n) : Measurable fun t : Fin n → Fin n → ℝ => tW t i k := by
  have hc : ∀ a b : Fin n, Measurable fun t : Fin n → Fin n → ℝ => t a b :=
    fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hp : ∀ c : Fin n, Measurable fun t : Fin n → Fin n → ℝ =>
      ∏ l : Fin n, (if l < c then Real.sqrt (1 - t i l ^ 2) else 1) := by
    intro c
    refine Finset.measurable_prod _ fun l _ => ?_
    by_cases h : l < c
    · simp only [h, if_true]
      exact Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hc i l).pow_const 2))
    · simp only [h, if_false]; exact measurable_const
  unfold tW
  by_cases h1 : k < i
  · simp only [h1, if_true]; exact (hc i k).mul (hp k)
  · by_cases h2 : k = i
    · subst h2; simp only [lt_irrefl, if_false, if_true]; exact hp k
    · simp only [h1, h2, if_false]; exact measurable_const

theorem measurableSet_tGraph (τ : ℝ) (H : SimpleGraph (Fin n)) :
    MeasurableSet {t : Fin n → Fin n → ℝ | tGraph τ t = H} := by
  have hset : {t : Fin n → Fin n → ℝ | tGraph τ t = H} =
      ⋂ i, ⋂ j, {t | (i ≠ j ∧ τ ≤ ∑ k, tW t i k * tW t j k) ↔ H.Adj i j} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro rfl i j; exact Iff.rfl
    · intro h; ext i j; exact h i j
  rw [hset]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hf : Measurable fun t : Fin n → Fin n → ℝ => ∑ k, tW t i k * tW t j k :=
    Finset.measurable_sum _ fun k _ => (measurable_tW i k).mul (measurable_tW j k)
  have hA : MeasurableSet {t : Fin n → Fin n → ℝ | i ≠ j ∧ τ ≤ ∑ k, tW t i k * tW t j k} :=
    (MeasurableSet.const (i ≠ j)).inter (measurableSet_le measurable_const hf)
  by_cases hH : H.Adj i j
  · simp only [hH, iff_true]; exact hA
  · simp only [hH, iff_false]; exact hA.compl

theorem rggLaw_real (n d : ℕ) (τ : ℝ) (H : SimpleGraph (Fin n)) :
    (rggLaw n d τ).real {H} = (prior n d).real {x | rggGraph τ x = H} := by
  rw [measureReal_def, measureReal_def]
  congr 1
  rw [rggLaw, Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single H]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton H)]
    simp
  · intro G _ hG
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton H)]
    simp [hG]
  · intro h; exact absurd (Finset.mem_univ H) h

end Law

end RGGThreshold.RBB

open RGGThreshold RGGThreshold.RBB RGGDetect in
theorem solution (n d : ℕ) (hnd : n ≤ d) (τ : ℝ) (H : SimpleGraph (Fin n)) :
    (RGGDetect.rggLaw n d τ).real {H} = (tLaw n d).real {t | tGraph τ t = H} := by
  rw [rggLaw_real]
  have hc := canon_mp hnd n
  have hmap : (prior n d).map (fun x => Y0 (canon hnd n x)) = tLaw n d := by
    rw [show (fun x => Y0 (canon hnd n x)) = Y0 ∘ canon hnd n from rfl,
      ← Measure.map_map measurable_Y0 hc.measurable, hc.map_eq, prior_map_Y0 hnd]
  rw [← hmap, measureReal_def, measureReal_def,
    Measure.map_apply (f := fun x => Y0 (canon hnd n x)) (measurable_Y0.comp hc.measurable)
      (measurableSet_tGraph τ H)]
  congr 2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_preimage, tGraph_canon hnd τ x]


