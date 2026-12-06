-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.not_shortGenerators_geo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:35:30.841917+00:00
-- url     : https://prove2.me/submissions/100d0ed4-433c-45c4-9822-522689e20fbc

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
omit G
theorem solution [IsTotallyComplex F] {M : ℕ} (hM : 1 ≤ M) : ¬ (Proj.geo F hM).ShortGenerators := by
  intro h
  have key (a : 𝓞 F) : ∃ z : ℤ, (a : F) = z := by
    have hm : a • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) F).col 0 ∈ (Proj.geo F hM).lattice :=
      (Proj.geo F hM).lattice.smul_mem a (Submodule.subset_span ⟨(0 : Fin (M + 1)), rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h.int _ hm)
    have : (∑ i : Fin (M + 1), c i • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) F).col i) 0 =
      (a • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) F).col 0) 0 := congrFun hc (0 : Fin (M + 1))
    exact ⟨c (0 : Fin (M + 1)), by simpa [Matrix.one_apply, Algebra.smul_def] using this.symm⟩
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine IsTotallyComplex.complexEmbedding_not_isReal σ (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  obtain ⟨p, hp⟩ := key a
  obtain ⟨q, hq⟩ := key b
  rw [show algebraMap (𝓞 F) F a = p from hp, show algebraMap (𝓞 F) F b = q from hq]
  simp
