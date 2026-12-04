-- Prove2me | solution 1 for GlobalTheory.Vanishing.isUnit_ger_jacFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:43.36156+00:00
-- url     : https://prove2.me/submissions/57723ee7-6e81-440c-af4c-c09b58d67cfd

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Theorems.hex_e8.hex_cb.Thm_GlobalTheory_Vanishing_exists_affine
import Theorems.hex_23.hex_6c.Thm_P2M_GlobalTheory_Vanishing_exists___eq_875eefb8a5e3
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_Vanishing_ker_stalkMap
import Theorems.hex_4f.hex_b0.Thm_GlobalTheory_Vanishing_stalkId_cutIdeal
import Theorems.hex_ba.hex_b2.Thm_GlobalTheory_Vanishing_formallyUnramified_quotient
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_f9.hex_4c.Thm_GlobalTheory_CanonLB_isUnit_map_jacobian
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
variable {p : Y ⟶ Sp k}
variable {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) (s : Fin D → L.Sec)
namespace GlobalTheory.Vanishing
theorem _root_.solution (h : FormallyUnramified ((cutIdeal hL s).subschemeι ≫ p)) {y : Y}
    (hy : y ∈ (cutIdeal hL s).support) (i : K.bundle.ι) (j : L.ι)
    (hij : y ∈ K.bundle.U i ⊓ L.U j) : IsUnit (ger y hij (K.jacFun s i j)) := by
  obtain ⟨z, rfl⟩ := exists_ι_eq hy
  obtain ⟨W, hW, hle⟩ := exists_affine hij
  have hu := formallyUnramified_quotient _ h W
  rw [ideal_cutIdeal hL s W j (hle.trans inf_le_right)] at hu
  have := K.isUnit_map_jacobian i W.2 (hle.trans inf_le_left) _ hu
    (((cutIdeal hL s).subschemeι.stalkMap z).hom.comp (ger _ hW)) fun a => by
      rw [RingHom.comp_apply, ger_resG, ← RingHom.mem_ker, ker_stalkMap,
        stalkId_cutIdeal hL s j _ hij.2]
      exact Ideal.subset_span ⟨a, rfl⟩
  rw [← K.resG_jacFun s i j hle, RingHom.comp_apply, ger_resG] at this
  exact IsUnit.of_map _ _ this
end GlobalTheory.Vanishing
