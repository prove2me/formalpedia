-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensTriFamPf.B_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:38.596134+00:00
-- url     : https://prove2.me/submissions/ab0fb12e-c486-45ef-bb57-39137ea09df7

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_e0.hex_f1.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductFamilyOfGluing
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensTriFamPf
variable {R : Type} [CommRing R]
variable {I J K T M L : Cx R}
namespace LateralTheory.EtaleFoundations.TensTriFamPf
theorem _root_.solution (μ' : Pair J K M) (ν' : Pair I M L) (V : Scheme.{0}) (s t st u w : ℤ) (h1 : s + t = st)
    (h2 : st + u = w) (a : Sec (I.X s) V) (b : Sec (J.X t) V) (c : Sec (K.X u) V) :
    B μ' ν' V st u w h2 (DirectSum.of _ (⟨(s, t), h1⟩ : {p : ℤ × ℤ // p.1 + p.2 = st}) (a ⊗ₜ[ULift.{1} R] b)) c =
      ν'.mul V s (t + u) w (by omega) a (μ'.mul V t u (t + u) rfl b c) := by
  rw [← DirectSum.lof_eq_of (ULift.{1} R)]
  simp only [B, Bp, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply]
end LateralTheory.EtaleFoundations.TensTriFamPf
