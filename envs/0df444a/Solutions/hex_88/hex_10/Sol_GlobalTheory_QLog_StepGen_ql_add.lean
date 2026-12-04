-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.ql_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:17:41.054494+00:00
-- url     : https://prove2.me/submissions/5d20d885-4fe1-46fd-80c0-9483c1241fb0

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_0e.hex_30.Thm_GlobalTheory_QLog_StepGen_cc_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ}
  {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
namespace GlobalTheory.QLog.StepGen
theorem _root_.solution (h : ∀ i, constantCoeff (μ i) = 0) {f g : MvPowerSeries (Fin d) Q}
    (hf : QL μ ⊤ f) (hg : QL μ ⊤ g) : QL μ ⊤ (f + g) := by
  refine ⟨by rw [map_add, hf.1, hg.1, add_zero], fun i => ?_, fun α => ?_⟩
  · obtain ⟨a, -, ha⟩ := hf.2.1 i
    obtain ⟨b, -, hb⟩ := hg.2.1 i
    exact ⟨a + b, trivial, by rw [map_add, ← ha, ← hb]; exact map_add _ _ _⟩
  · obtain ⟨a, -, ha⟩ := hf.2.2 α
    obtain ⟨b, -, hb⟩ := hg.2.2 α
    exact ⟨a + b, trivial, by rw [formalCoboundary_add (cc_up h), map_add, ha, hb, map_add]⟩
end GlobalTheory.QLog.StepGen
