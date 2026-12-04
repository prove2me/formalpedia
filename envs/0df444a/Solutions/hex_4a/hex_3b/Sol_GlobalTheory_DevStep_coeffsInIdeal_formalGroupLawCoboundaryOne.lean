-- Prove2me | solution 1 for GlobalTheory.DevStep.coeffsInIdeal_formalGroupLawCoboundaryOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:22.02651+00:00
-- url     : https://prove2.me/submissions/bac0869b-0368-4742-9cea-76f6e7592267

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
import Theorems.hex_fb.hex_61.Thm_GlobalTheory_DevStep_in_sub
import Theorems.hex_0e.hex_1e.Thm_GlobalTheory_DevStep_in_subst
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DevStep
namespace GlobalTheory.DevStep
theorem _root_.solution {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ} {N : Ideal B}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : ∀ i, constantCoeff (μ i) = 0)
    {f : MvPowerSeries (Fin d) Q} (hf : In N f) : In N (cob1 (up Q μ) f) := by
  unfold cob1 inL inR
  have hl : (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) Q)) =
      fun i => map (algebraMap B Q) (X (Sum.inl i)) := by funext i; rw [map_X]
  have hr : (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) Q)) =
      fun i => map (algebraMap B Q) (X (Sum.inr i)) := by funext i; rw [map_X]
  rw [hl, hr]
  exact in_sub (in_sub (in_subst hμ hf) (in_subst (fun _ => constantCoeff_X _) hf))
    (in_subst (fun _ => constantCoeff_X _) hf)
end GlobalTheory.DevStep
