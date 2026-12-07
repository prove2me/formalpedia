-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_region_measure_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:17.542662+00:00
-- url     : https://prove2.me/submissions/15a84434-0e21-40ab-a6c5-2402b3fad5b0

import Mathlib
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_3f.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBoundStatement
import Theorems.hex_58.hex_77.Thm_GlobalTheory_CompanionTheory_IwasawaShell_shell_open_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (μ : Measure (GL (Fin 2) F)) [μ.IsMulLeftInvariant] (m n L : ℤ), IsOpen {g : GL (Fin 2) F | ∃ x : F, (modulus x : ℝ) ≤ (residueCard F : ℝ) ^ (L - m) ∧ ∃ κ ∈ GLnLocal.integralGL F 2, g = Ad3.uni2 x * Ad3.dg2 (unifUnit F ^ m) (unifUnit F ^ n) * κ} ∧ (n ≤ L → μ {g : GL (Fin 2) F | ∃ x : F, (modulus x : ℝ) ≤ (residueCard F : ℝ) ^ (L - m) ∧ ∃ κ ∈ GLnLocal.integralGL F 2, g = Ad3.uni2 x * Ad3.dg2 (unifUnit F ^ m) (unifUnit F ^ n) * κ} ≤ ENNReal.ofReal ((residueCard F : ℝ) ^ (L - n)) * μ (GLnLocal.integralGL F 2 : Set (GL (Fin 2) F))) := by
  first | exact @GlobalTheory.CompanionTheory.IwasawaShell.shell_open_volume | exact GlobalTheory.CompanionTheory.IwasawaShell.shell_open_volume | (intros; apply GlobalTheory.CompanionTheory.IwasawaShell.shell_open_volume <;> assumption)
end _root_.GlobalTheory.T
