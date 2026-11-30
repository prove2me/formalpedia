-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dz_wedge_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:35.991854+00:00
-- url     : https://prove2.me/submissions/1ed027e6-b7d4-4711-b05a-e4019e6d1b06

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_82.hex_cf.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_clinear_map_comm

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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} (i : Fin m) {F : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P) (v : V) :
    d10 (fun Q => wedge i (F Q)) P v = wedge i (d10 F P v) :=
  dz_clinear_map_comm (wedgeR i) (wedge_smul i) hF v
end GlobalTheory.TorsionForm.FlatAcyc
