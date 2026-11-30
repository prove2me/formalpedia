-- Prove2me | solution 1 for GlobalTheory.AlphaPair.PairOne.precomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:40.932568+00:00
-- url     : https://prove2.me/submissions/949a1bfa-880d-4d9e-bb38-0962ae9fe2db

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Definitions.hex_63.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SemiAbelianAxisTangent
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
import Theorems.hex_3d.hex_73.Thm_GlobalTheory_AlphaPair_PairOne_cubWeil
import Theorems.hex_59.hex_13.Thm_GlobalTheory_AlphaPair_PairOne_of_cubWeil
import Theorems.hex_0a.hex_d4.Thm_GlobalTheory_UU_BiTriv_cubWeil
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlphaPair
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {L : RigLB G} {c : CubicalStr G L} {N : ℕ} {T : Over S} {x y : T ⟶ G}
namespace GlobalTheory.AlphaPair
namespace PairOne
theorem _root_.solution (h : PairOne c N x y) (hx : x ^ N = 1) (hy : y ^ N = 1) {T' : Over S} (σ : T' ⟶ T) :
    PairOne c N (σ ≫ x) (σ ≫ y) :=
  PairOne.of_cubWeil (by simpa only [map_one] using (h.cubWeil hx hy).comp σ)
end PairOne
end GlobalTheory.AlphaPair
