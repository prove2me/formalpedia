-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.avg_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:49:28.324345+00:00
-- url     : https://prove2.me/submissions/cfb4c586-42a9-4170-9122-fd6bb4835c2d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_f5.hex_80.Thm_GlobalTheory_CompanionTheory_RSPlane_exists_K_shell
import Theorems.hex_b4.hex_fe.Thm_GlobalTheory_CompanionTheory_RSPlane_avg_act
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution (m : Measure (integralGL F 2)) [m.IsHaarMeasure] (f : (Fin 2 → F) → ℝ≥0∞)
    {n : ℤ} {r : Fin 2 → F} (hr : r ∈ shell F n) : avg m f r = avg m f ![0, (tt F n : F)] := by
  obtain ⟨κ, hκ, rfl⟩ := exists_K_shell hr
  exact avg_act m f _ ⟨κ, hκ⟩
end GlobalTheory.CompanionTheory.RSPlane
