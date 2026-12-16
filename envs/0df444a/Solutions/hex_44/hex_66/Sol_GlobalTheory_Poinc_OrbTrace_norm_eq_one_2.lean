-- Prove2me | solution 2 for GlobalTheory.Poinc.OrbTrace.norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:36:52.59322+00:00
-- url     : https://prove2.me/submissions/f90a50f0-baf0-4ae1-b1a7-d016a6fd484a

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem _root_.solution (𝔷 : Ideal B) (hz : 𝔷.IsMaximal) (φ : B →+* K) (hφ : ∀ b, ‖φ b‖ ≤ 1) (hφ' : ∀ b ∈ 𝔷, ‖φ b‖ < 1)
    (s : B) (hs : s ∉ 𝔷) : ‖φ s‖ = 1 := by
  obtain ⟨b, c, hc, hsb⟩ := hz.exists_inv hs
  refine le_antisymm (hφ s) (le_of_not_gt fun hlt => ?_)
  have h1 : ‖φ (b * s)‖ < 1 := by
    rw [map_mul, norm_mul]
    calc ‖φ b‖ * ‖φ s‖ ≤ 1 * ‖φ s‖ := mul_le_mul_of_nonneg_right (hφ b) (norm_nonneg _)
      _ < 1 := by simpa using hlt
  have h2 : ‖φ c‖ < 1 := hφ' c hc
  have h3 : ‖φ (b * s + c)‖ ≤ max ‖φ (b * s)‖ ‖φ c‖ := by
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  rw [hsb, map_one, norm_one] at h3
  exact absurd h3 (not_le.mpr (max_lt h1 h2))
