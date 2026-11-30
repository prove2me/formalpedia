-- Prove2me | solution 1 for LateralTheory.E.ChainTower.tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:15:07.598214+00:00
-- url     : https://prove2.me/submissions/2f711133-7742-483f-9d64-7771d1739f71

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_1b.hex_88.Thm_LateralTheory_E_ChainTower_step
import Theorems.hex_49.hex_b1.Thm_LateralTheory_E_ChainTower_base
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
    (hA : ∀ q, 0 < q → IsZero (A.X q)) (hB : ∀ q, 0 < q → IsZero (B.X q)) (k m n : ℤ) (hk : k + 1 = m) (hm : m + 1 = n)
    (hE : ∀ p : ℕ, El (φ.f (-(p : ℤ))) M (-(p : ℤ) + k) (-(p : ℤ) + m) (-(p : ℤ) + n)) : Rl φ M k m n := by
  have ind : ∀ j p : ℕ, n < p + j → Rs φ M k m n (-(p : ℤ)) := by
    intro j
    induction j with
    | zero => intro p hp; exact base φ M hM k m n _ hm (by push_cast at hp; omega)
    | succ j ih =>
      intro p hp
      have h2 := ih (p + 1) (by push_cast at hp ⊢; omega)
      have e : (-((p + 1 : ℕ) : ℤ)) = -(p : ℤ) - 1 := by push_cast; ring
      rw [e] at h2
      exact step φ M k m n _ hk hm (hE p) h2
  intro α β
  exact ind (n.toNat + 1) 0 (by omega) α β (fun p q _ hp => (hA p (by simpa using hp)).eq_of_src _ _)
    (fun p q _ hp => (hB p (by simpa using hp)).eq_of_src _ _)
end LateralTheory.E.ChainTower
