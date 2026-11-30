-- Prove2me | solution 1 for P2M_LateralTheory_E_ChainTower_V___02ff70c779a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:10:58.382607+00:00
-- url     : https://prove2.me/submissions/856294fa-9b95-4e60-84d7-0ee444c41434

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_f7.hex_65.Thm_P2M_LateralTheory_E_ChainTower___top_1909ede9c266

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution {A M : CochainComplex C ℤ} {m n : ℤ} (hm : m + 1 = n) (s : ℤ) (z : Cochain A M m) (hz : V s z) :
    V s (δ m n z) := by
  intro p q h hp
  rw [δ_top hm z p (p + m) q rfl h (fun _ _ => Or.inl (hz _ _ _ (by omega))), hz _ _ _ hp, zero_comp]
end LateralTheory.E.ChainTower
