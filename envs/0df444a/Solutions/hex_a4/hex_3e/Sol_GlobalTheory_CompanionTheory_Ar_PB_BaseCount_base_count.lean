-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseCount.base_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:47.318605+00:00
-- url     : https://prove2.me/submissions/117d5cfe-33de-48a8-b3c9-4656bc14c537

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5c.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogProdInt
import Definitions.hex_1c.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsNormalise
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
import Definitions.hex_0b.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_POrbitCompNonvanish
import Definitions.hex_10.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Imports
import Definitions.hex_8e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPts
import Definitions.hex_01.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartSpecCount
import Definitions.hex_a5.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartPrimElt
import Definitions.hex_04.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocAwaySpec
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_55.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCoordRatioDeg
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_e1.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MCoordIdealCompLeImageZ
import Definitions.hex_8e.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourth
import Theorems.hex_96.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_mCoordIdeal_map
import Theorems.hex_eb.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_count_of_nonempty
import Theorems.hex_16.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_count_of_isEmpty
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_generic_points_good_for_intersection
import Theorems.hex_0b.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_genFibreChartDeg
import Theorems.hex_63.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Targets_FibreCurve_x_ne_1d15c2be2ae8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {K' : Type} [Fintype K']
  {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseCount
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 2) → IsArithVar (mCoordIdeal y') (d + 2) → ∃ (D : MRing (baseIdx ι M.blk)) (a : NonPluckerBlocks M.blk → ℕ), IsMultiHomog D a ∧ D ∉ mCoordIdeal M.x ∧ ∀ zb ∈ mcPts (mCoordIdeal M.x), eval zb (map (Int.castRingHom ℂ) D) ≠ 0 → (GroundTheory.Heights₂.Heights.Inter.ptsOverPt (mCoordIdeal M'.x) Cv.v zb).ncard = Cv.deg := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv d _ _
  have hb : mCoordIdeal (M'.x ∘ Cv.v) = mCoordIdeal M.x := by
    have : M'.x ∘ Cv.v = fun q => Cv.φ (M.x q) := funext Cv.x_eq
    rw [this, mCoordIdeal_map]
  rw [← hb]
  rcases isEmpty_or_nonempty (NonPluckerBlocks M.blk) with h | h
  · exact count_of_isEmpty generic_points_good_for_intersection genFibreChartDeg M'.x M'.x_ne Cv.deg_pos
  · exact count_of_nonempty generic_points_good_for_intersection genFibreChartDeg Cv.block M'.x M'.x_ne
      Cv.deg_pos
end GlobalTheory.CompanionTheory.Ar.PB.BaseCount
