-- Prove2me | solution 1 for LateralTheory.E.GenPf.wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:58:32.965761+00:00
-- url     : https://prove2.me/submissions/b264d029-7312-4ca0-9ce0-7e6a7e3fb0bc

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_eb.hex_9e.Thm_LateralTheory_E_GenPf_ann2
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep
import Theorems.hex_fc.hex_b4.Thm_LateralTheory_E_MulPf_twGen_pow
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
theorem _root_.solution (hR : RootPow) {q : ℕ} {j k l : ℤ} (h : j + k = l) {X : Scheme.{0}} (ζ ξ : Prim q Γ(X, ⊤))
    (c d c' d' : ULift.{1} (ZMod q)) (h1 : c • twGen j ζ = c' • twGen j ξ) (h2 : d • twGen k ζ = d' • twGen k ξ) :
    (c * d) • twGen l ζ = (c' * d') • twGen l ξ := by
  obtain ⟨S, hS, hp⟩ := hR q X ζ {ξ}
  refine sep S hS _ _ (fun Y f hf => ?_)
  obtain ⟨a, ha⟩ := hp f hf ξ (Finset.mem_singleton_self _)
  have e1 := congrArg (Sec.res f) h1
  have e2 := congrArg (Sec.res f) h2
  rw [res_smul_gen, res_smul_gen] at e1 e2 ⊢
  rw [twGen_pow _ _ _ a ha, smul_smul] at e1 e2 ⊢
  have f1 := ann2 _ l _ _ _ e1
  have f2 := ann2 _ l _ _ _ e2
  rw [mul_smul, f2, smul_smul, mul_comm c, mul_smul, f1, smul_smul]
  congr 1
  subst h
  rw [zpow_add]
  apply ULift.ext
  simp only [ULift.mul_down, Units.val_mul]
  ring
end LateralTheory.E.GenPf
