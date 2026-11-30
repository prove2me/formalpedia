-- Prove2me | solution 1 for UpperTheory.P2.over_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:57:12.867133+00:00
-- url     : https://prove2.me/submissions/5ffdb537-5e24-476e-84d3-ad272d5a7a40

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_5a.hex_51.Thm_UpperTheory_P2_mkW_ps
import Theorems.hex_8d.hex_35.Thm_UpperTheory_P2_mkW_pe
import Theorems.hex_a5.hex_73.Thm_UpperTheory_P2_mkW_pc
import Theorems.hex_c8.hex_fe.Thm_UpperTheory_P2_pe_cA
import Theorems.hex_1b.hex_b1.Thm_UpperTheory_P2_pe_cB
import Theorems.hex_82.hex_d8.Thm_UpperTheory_P2_a_cA
import Theorems.hex_b6.hex_0b.Thm_UpperTheory_P2_a_cB
import Theorems.hex_36.hex_42.Thm_UpperTheory_P2_cu_cA
import Theorems.hex_19.hex_43.Thm_UpperTheory_P2_cu_cB
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_cf.Thm_UpperTheory_P2_prod_sx_ext
import Theorems.hex_91.hex_6c.Thm_UpperTheory_P2_spc_hom_ext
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


attribute [local simp] UpperTheory.P2.mkW_ps
attribute [local simp] UpperTheory.P2.mkW_pe
attribute [local simp] UpperTheory.P2.mkW_pc

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
variable (q : ℕ) [NeZero q]
variable {q}
variable {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E (Gq q)) p T)
namespace UpperTheory.P2
theorem _root_.solution : cA (E := E) q ≫ gch 0 = cB q ≫ gch 1 := by
  refine spc_hom_ext fun p T x => ?_
  change (x.map (cA q)).map (gch 0) = (x.map (cB q)).map (gch 1)
  refine prod_sx_ext ?_ (vx_ext fun k => Subtype.ext (funext fun i => ?_))
  · rw [gch_pe, gch_pe, pe_cA, pe_cB]
  · fin_cases i
    · change (vx (((x.map (cA q)).map (gch 0)).map prod.snd) k).1 0 = (vx (((x.map (cB q)).map (gch 1)).map prod.snd) k).1 0
      rw [vx_gch_self, vx_gch_other 1 0 (by decide), a_cB, cu_cA, cu_cB]
    · change (vx (((x.map (cA q)).map (gch 0)).map prod.snd) k).1 1 = (vx (((x.map (cB q)).map (gch 1)).map prod.snd) k).1 1
      rw [vx_gch_self, vx_gch_other 0 1 (by decide), a_cA, cu_cA, cu_cB, ← mul_assoc, Units.inv_mul, one_mul]
end UpperTheory.P2
