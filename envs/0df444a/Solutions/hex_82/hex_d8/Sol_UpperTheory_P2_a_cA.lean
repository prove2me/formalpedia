-- Prove2me | solution 1 for UpperTheory.P2.a_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:53:37.012426+00:00
-- url     : https://prove2.me/submissions/06e0afc7-2b37-4961-9e7c-5d76c6e01ec9

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_d3.hex_eb.Thm_UpperTheory_P2_affineLineMorphismOfSection_coordinate
import Theorems.hex_5a.hex_51.Thm_UpperTheory_P2_mkW_ps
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


attribute [local simp] UpperTheory.P2.mkW_ps

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
variable (q : ℕ) [NeZero q]
variable {q}
variable {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E (Gq q)) p T)
namespace UpperTheory.P2
theorem _root_.solution : (pt ps (y.map (cA q))).appTop.hom tA = ((tv q y)⁻¹ : (Γ(T, ⊤))ˣ) := by
  have e : pt ps (y.map (cA q)) = pt ps y ≫ jB q := by
    change y.map (cA q ≫ ps) = _
    rw [cA, mkW_ps]
    rfl
  rw [e, Scheme.Hom.comp_appTop]
  change (pt ps y).appTop.hom ((jB q).appTop.hom tA) = _
  rw [jB, affineLineMorphismOfSection_coordinate]
  rfl
end UpperTheory.P2
