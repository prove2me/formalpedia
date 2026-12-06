-- Prove2me | solution 1 for PositivityTheory.LocInh.fil_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:44.056419+00:00
-- url     : https://prove2.me/submissions/8529cd38-aef3-4567-a9f6-9f57e5d75324

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_e1.hex_77.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_algebraMap_mem_fil_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (b : Per6.BdRp l) (n : ℕ) :
    algebraMap (Per6.BdRp l) (Per6.BdR l) b ∈ Per6.FilD l n ↔ b ∈ RingHom.ker (Per6.θD l) ^ n := by
  rw [Per6.θD, ← IsPerfectoidField.maximalIdeal_bDeRhamPlus]
  exact IsPerfectoidField.algebraMap_mem_fil_iff b n
end PositivityTheory.LocInh
