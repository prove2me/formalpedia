-- Prove2me | solution 1 for LateralTheory.E.ChainTower.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:09:38.61607+00:00
-- url     : https://prove2.me/submissions/6f04ccfc-f2c4-4ded-9ae9-e9bf58138076

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (hM : ∀ q < 0, IsZero (M.X q))
    (k m n s : ℤ) (hm : m + 1 = n) (hs : s + n < 0) : Rs φ M k m n s := by
  intro α β vα vβ _ _
  have hα : α = 0 := Cochain.ext _ _ (fun p q hpq => by
    rcases lt_or_ge s p with h | h
    · exact vα p q hpq h
    · exact (hM q (by omega)).eq_of_tgt _ _)
  have hβ : β = 0 := Cochain.ext _ _ (fun p q hpq => by
    rcases lt_or_ge s p with h | h
    · exact vβ p q hpq h
    · exact (hM q (by omega)).eq_of_tgt _ _)
  exact ⟨0, 0, by simp [hβ], by simp [hα]⟩
end LateralTheory.E.ChainTower
