-- Prove2me | solution 1 for CrystallineSemistableComparison.CechClassBoundaries.kill_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:19.274813+00:00
-- url     : https://prove2.me/submissions/bc542c89-4bc2-49da-b2fe-3f89c71fa2b9

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_6d.hex_01.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.CechClassBoundaries
theorem _root_.solution {K : Cx.{w} R} (s : R) (n : ℕ) :
    ExactUpTo s (K.d n) (K.d (n + 1)) ↔ ∀ z : K.H (n + 1), s • z = 0 := by
  constructor
  · intro h z
    obtain ⟨y, hy, rfl⟩ := clsSurj z
    obtain ⟨x, hx⟩ := h y hy
    rw [← cls_smul (h := by rw [map_smul, hy, smul_zero]), cls_eq_zero, mem_Bs]
    exact ⟨x, hx⟩
  · intro h y hy
    have := h (K.cls y hy)
    rw [← cls_smul (h := by rw [map_smul, hy, smul_zero]), cls_eq_zero, mem_Bs] at this
    exact this
end CrystallineSemistableComparison.CechClassBoundaries
