-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTor.norm_mp_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:40.787484+00:00
-- url     : https://prove2.me/submissions/1b3e46b7-b804-442e-9050-57c45b0eb782

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTor
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFTor
theorem _root_.solution (x : Fˣ) :
    ‖mp x (1 / 2)‖ = (modulus (x : F) : ℝ) ^ (1 / 2 : ℝ) := by
  have ht : 0 < (modulus (x : F) : ℝ) := by
    exact_mod_cast GroundTheory.LocalField.modulus_pos x.ne_zero
  unfold mp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  norm_num
end GlobalTheory.CompanionTheory.LFTor
