-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:53.198467+00:00
-- url     : https://prove2.me/submissions/f7f97153-61b3-4431-853f-fa131786ab2a

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add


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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution {m : ℕ} {ι : Type} (s : Finset ι) (i : Fin m) (f : ι → Ext m) :
    wedge i (∑ x ∈ s, f x) = ∑ x ∈ s, wedge i (f x) :=
  map_sum (AddMonoidHom.mk' (wedge i) (wedge_add i)) f s
end GlobalTheory.TorsionForm.Pullback.Tensorial
