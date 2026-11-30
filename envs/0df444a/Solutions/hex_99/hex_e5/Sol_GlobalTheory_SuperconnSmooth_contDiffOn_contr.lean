-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_contr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:24.861908+00:00
-- url     : https://prove2.me/submissions/44129343-811e-4157-8156-99676c45941c

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [SMulCommClass ℝ ℂ W]
  {f : V → W} {U : Set V} {p v : X → V} {s : Set X}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution {m : ℕ} (i : Fin m) {w : X → Ext m} (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun x => contr i (w x)) s :=
  ((contrL i).restrictScalars ℝ).contDiff.comp_contDiffOn hw
end GlobalTheory.SuperconnSmooth
