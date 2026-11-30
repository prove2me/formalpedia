-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.ch_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:50.293599+00:00
-- url     : https://prove2.me/submissions/5cbc8ea8-3ca7-4394-914d-b3619084592a

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_NatCoh_val_ch
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_NatCoh_chain_ext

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
theorem _root_.solution {n : ℕ} (s : Ch n) : s = ch (ht s) (ht_mono s) := by
  refine chain_ext fun i j φ => ?_
  have h := leOfHom φ
  rw [val_ch, ht_add s h]
  have : φ = homOfLE h := Subsingleton.elim _ _
  rw [this]; omega
end GlobalTheory.CompanionTheory.NatCoh
