-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.Pulls.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:56:37.404986+00:00
-- url     : https://prove2.me/submissions/dacfae2c-5662-4d2c-8d76-7d5f6789391f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_95.hex_7c.Thm_GlobalTheory_RigidGeneric_mem_ch
import Theorems.hex_01.hex_ef.Thm_GlobalTheory_RigidGeneric_sw_zero
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_RigidGeneric_app_eq_zero
import Theorems.hex_be.hex_1c.Thm_P2M_GlobalTheory_RigidGeneric_fn_ext__071035ba3e9c
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {F : X' ⟶ X} {F' : X'' ⟶ X'} {k n m : ℕ}
namespace GlobalTheory.RigidGeneric
namespace Pulls
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hL : L.IsLB) (hL' : L'.IsLB) {s : H0 L k} {a : H0 L' k}
    (h : Pulls w s a) (hF : ∀ W, Function.Injective (F.app W).hom) : fn a = 0 ↔ fn s = 0 := by
  refine ⟨fun e => funext fun J => hF _ ((app_eq_zero F (fun x j hj => ?_) J).trans (map_zero _).symm),
    fun e => fn_ext' fun x i hi => ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart hL' x
    have := h _ (𝟙 X') x j i hj hi
    rwa [Category.id_comp, sw_zero e (𝟙 X') x hi, mul_zero] at this
  · obtain ⟨j, hj⟩ := exists_chart hL (F x)
    have := h _ (𝟙 X') x j i hj hi
    rw [sw_zero e (𝟙 X' ≫ F) x hj, eq_comm, Units.mul_right_eq_zero] at this
    exact this.trans (LBGerm.gs_zero (𝟙 X') x _ (mem_ch hi)).symm
end Pulls
end GlobalTheory.RigidGeneric
