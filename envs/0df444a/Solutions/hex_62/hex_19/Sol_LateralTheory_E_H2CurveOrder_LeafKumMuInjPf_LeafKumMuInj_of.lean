-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.LeafKumMuInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:36:06.782881+00:00
-- url     : https://prove2.me/submissions/f72c18c6-73b7-4947-8b91-3e0c681ff80b

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Theorems.hex_a6.hex_64.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_shfSep
import Theorems.hex_fb.hex_ab.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_kerGen_of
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
theorem _root_.solution (hL : TwLocGen) (hG : GmSep) (hA : CycPow) (hE : EmptySec) :
    LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuInj := by
  have hS := shfSep
  have hK := kerGen_of hG hA hE
  intro q _ B _ _ κ hg U _
  refine (injective_iff_map_eq_zero (κ.hom.app (op U)).hom).2 fun y hy => ?_
  apply hS _ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)) U y
  obtain ⟨S, hSc, hP⟩ := hL q U y
  refine ⟨S, hSc, fun V g hg' => ?_⟩
  rcases hP V g hg' with h | ⟨ζ, c, h⟩
  · exact h
  · have hn : Sec.map κ (U := V) (Sec.res g y) = 0 := by
      have := congrArg (fun f => f.hom y) (κ.hom.naturality g.op)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
      change (κ.hom.app (op V)).hom (((restr (Int.castRingHom (ZMod q))).obj (tw q 1)).obj.map g.op |>.hom y) = 0
      rw [this]
      change (Gm.obj.map g.op).hom ((κ.hom.app (op U)).hom y) = 0
      rw [hy, map_zero]
    change Sec.res (F := tw q 1) g y = 0
    change Sec.map κ (U := V) (Sec.res (F := tw q 1) g y) = 0 at hn
    rw [h] at hn ⊢
    exact hK q κ hg V ζ c hn
end LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
