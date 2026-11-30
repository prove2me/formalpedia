-- Prove2me | solution 1 for UpperTheory.P2.gch_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:55:06.519362+00:00
-- url     : https://prove2.me/submissions/7a3aab63-ec10-4297-8b74-c07dfccea34f

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_16.hex_4d.Thm_UpperTheory_P2_line_spec
import Theorems.hex_4d.hex_1a.Thm_UpperTheory_P2_wc_val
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
namespace UpperTheory.P2
theorem _root_.solution (b : Fin 2) : IsTrivBy ((gch (E := E) b ≫ prod.snd) ≫ Dv.line 2) wc := by
  refine ⟨fun {T' T} g x => Units.ext ?_, fun T x => Units.ext ?_⟩
  · change cu pc (x.res g) 0 = g.appTop.hom (cu pc x 0)
    exact cu_res pc g x 0
  · have h := congrFun (line_spec (gch (E := E) b ≫ prod.snd) x) b
    have e0 : (vx (x.map (gch b ≫ prod.snd)) 0).1 b = cu pc x 0 := vx_gch_self b x 0
    have e1 : (vx (x.map (gch b ≫ prod.snd)) 1).1 b = cu pc x 1 := vx_gch_self b x 1
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [e0, e1] at h
    rw [Units.val_mul, wc_val, wc_val]
    have c1 : cu pc (x.face 1) 0 = cu pc x 0 := cu_along pc x (SimplexCategory.δ 1) 0
    have c0 : cu pc (x.face 0) 0 = cu pc x 1 := cu_along pc x (SimplexCategory.δ 0) 0
    rw [c1, c0, h]
end UpperTheory.P2
