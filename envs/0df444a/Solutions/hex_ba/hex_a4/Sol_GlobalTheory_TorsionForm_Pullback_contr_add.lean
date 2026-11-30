-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.contr_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:32:02.505088+00:00
-- url     : https://prove2.me/submissions/5e644b5f-76bb-4001-85a6-ec4525ba2b2e

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution {m : ℕ} (i : Fin m) (w w' : Ext m) : contr i (w + w') = contr i w + contr i w' := by
  funext S; simp only [contr, Pi.add_apply]; split_ifs <;> ring
end GlobalTheory.TorsionForm.Pullback
