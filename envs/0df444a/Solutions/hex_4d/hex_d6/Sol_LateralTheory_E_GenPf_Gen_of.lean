-- Prove2me | solution 1 for LateralTheory.E.GenPf.Gen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:23.150364+00:00
-- url     : https://prove2.me/submissions/7d13d1fe-80a3-41c4-95b0-11e0490abacd

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_81.hex_9c.Thm_LateralTheory_E_GenPf_Good_uniq
import Theorems.hex_e9.hex_d8.Thm_LateralTheory_E_GenPf_locSieve_mem
import Theorems.hex_b3.hex_44.Thm_LateralTheory_E_GenPf_rel_ex
import Theorems.hex_1d.hex_04.Thm_LateralTheory_E_GenPf_Rel_res
import Theorems.hex_ee.hex_b1.Thm_LateralTheory_E_GenPf_Rel_uniq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution (hR : RootPow) : LateralTheory.E.MulPf.Gen := by
  intro q
  choose m hm using fun (j k l : ℤ) (h : j + k = l) (X : Scheme.{0}) (y : Sec (tw q k) X) (x : Sec (tw q j) X) => rel_ex hR h y x
  refine ⟨fun j k l h X y => AddMonoidHom.mk' (m j k l h X y) (fun x x' => ?_), ?_, ?_⟩
  · refine sep _ (locSieve_mem hR l y x x') _ _ ?_
    rintro Y f ⟨t, t', h1, h2, h3⟩
    rw [hm j k l h X y _ f _ h3, ← hm j k l h X y _ f _ h1, ← hm j k l h X y _ f _ h2]
    exact (map_add _ _ _).symm
  · intro j k l h X Y f y x
    exact ((hm j k l h X y x).res f).uniq hR (hm j k l h Y _ _)
  · intro j k l h X ζ
    refine sep ⊤ (Scheme.etaleTopology.top_mem _) _ _ (fun Y f _ => ?_)
    refine hm j k l h X _ _ f _ (Good.res (Or.inr ⟨ζ, 1, 1, ?_, ?_, ?_⟩) f) <;> simp only [mul_one, one_smul]
end LateralTheory.E.GenPf
