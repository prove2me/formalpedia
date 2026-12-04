-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.integrable_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:49.000838+00:00
-- url     : https://prove2.me/submissions/5a639dd7-93d6-4c84-8b40-488b6d6bf424

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_pow
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (H : Set G) (π : G → (V →L[ℂ] V)) (μ : Measure G) [IsFiniteMeasure μ]
    (hc : μ Hᶜ = 0) (hu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hs : ∀ x, AEStronglyMeasurable (fun g => π g x) μ) (w ξ : V) :
    Integrable (fun g => ‖⟪π g w, ξ⟫_ℂ‖ ^ 2) μ := by
  have hae : ∀ᵐ g ∂μ, g ∈ H := by rw [ae_iff]; exact hc
  refine Integrable.of_bound (((hs w).inner aestronglyMeasurable_const).norm.pow 2) ((‖w‖ * ‖ξ‖) ^ 2) ?_
  filter_upwards [hae] with g hg
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_inner_le_norm (𝕜 := ℂ) (π g w) ξ
  rw [show ‖π g w‖ = ‖w‖ by rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hu g hg]] at this
  gcongr
end Formalism.L2.SG.TermOp.IdBlocks
