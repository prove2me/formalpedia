-- Prove2me | solution 1 for GlobalTheory.ChainTw.Check.isStep_trivialTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:09.502221+00:00
-- url     : https://prove2.me/submissions/5f1be1f7-e7bb-42d4-b5b6-2c8352473497

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_bf.hex_98.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStageTrivialTwist
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChainTw.Check
theorem _root_.solution {c : Com D} {j : ℕ} {s s' : PiLocalization₂ D} {p : Step c s s'} (hp : p.Is j) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) :
    IsStep (tw0 c ξ) j p := by
  obtain ⟨ξ', f₀, h⟩ := hp.vec
  exact ⟨hp.weil, ⟨f₀, h⟩, hp.theta, hp.it, hp.io⟩
end GlobalTheory.ChainTw.Check
