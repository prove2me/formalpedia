-- Prove2me | solution 1 for GlobalTheory.Vanishing.vanishesAlong_cutIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:27.312536+00:00
-- url     : https://prove2.me/submissions/a1681ec7-bd1e-4e7b-b67b-b1d2e31da298

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_Vanishing_ker_stalkMap
import Theorems.hex_4f.hex_b0.Thm_GlobalTheory_Vanishing_stalkId_cutIdeal
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable (I : Y.IdealSheafData)
variable {L : LB Y} (hL : L.IsLB) {ι : Type} (s : ι → L.Sec)
namespace GlobalTheory.Vanishing
theorem _root_.solution (i : ι) : VanishesAlong (s i) (cutIdeal hL s).subschemeι :=
  fun j => fun_ext_ger fun z hz => by
    have : ger (U := L.U j) ((cutIdeal hL s).subschemeι z) hz ((s i).f j) ∈ RingHom.ker ((cutIdeal hL s).subschemeι.stalkMap z).hom := by
      rw [ker_stalkMap, stalkId_cutIdeal hL s j _ hz]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact (Scheme.Hom.germ_stalkMap_apply _ _ z hz _).symm.trans (this.trans (map_zero _).symm)
end GlobalTheory.Vanishing
