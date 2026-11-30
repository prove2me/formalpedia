-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.E_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:29.698496+00:00
-- url     : https://prove2.me/submissions/ed5f5cc0-95c7-4c19-af43-b1ce4ad5b503

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_NatCoh_val_ch
import Theorems.hex_a2.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_ch_congr
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_exists_ch
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_face_ch
import Theorems.hex_fa.hex_15.Thm_GlobalTheory_CompanionTheory_NatCoh_E_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {n : ℕ} (s : Ch (n + 1)) : E (len s) (face (Fin.last (n + 1)) s) = s := by
  obtain ⟨c, hc, rfl⟩ := exists_ch s
  have hl : len (ch c hc) = c (Fin.last _) - c (Fin.last n).castSucc := by
    unfold len toLast
    rw [val_ch]
    simp
  rw [hl, face_ch, E_ch]
  refine ch_congr _ _ (funext fun x => ?_)
  induction x using Fin.lastCases with
  | last =>
    have := hc (Fin.le_last (Fin.last n).castSucc)
    simp
    omega
  | cast x => simp
end GlobalTheory.CompanionTheory.NatCoh
