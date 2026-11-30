-- Prove2me | solution 1 for GlobalTheory.FlatSourceStable.om_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T10:50:49.562651+00:00
-- url     : https://prove2.me/submissions/d84a8174-2e2d-4da7-aedc-45aa376ac3cc

import Mathlib
import Definitions.hex_d0.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NormalRepresentationLattice
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_3b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SecondCountableLocal
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompBlocks
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatNeZeroOfMemR
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_SplitWeil_Model_om_one
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_SplitWeil_om_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.NormalRepresentationLattice
open GlobalTheory GlobalTheory.FlatSourceStable
namespace GlobalTheory.FlatSourceStable
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ : kˣ →* ℂˣ)
    (g : GL a k) (h : GL b k) {Φ : Matrix b a k → ℂ} (hΦ : Φ ≠ 0) : om μ g h Φ ≠ 0 := by
  intro h0
  apply hΦ
  have h1 := om_mul μ g⁻¹ g h⁻¹ h Φ
  rw [inv_mul_cancel, inv_mul_cancel, om_one, h0] at h1
  rw [h1]
  funext x
  simp [om]
end GlobalTheory.FlatSourceStable
