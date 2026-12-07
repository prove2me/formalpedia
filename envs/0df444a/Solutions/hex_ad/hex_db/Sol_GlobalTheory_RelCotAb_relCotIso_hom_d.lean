-- Prove2me | solution 1 for GlobalTheory.RelCotAb.relCotIso_hom_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:26:50.847557+00:00
-- url     : https://prove2.me/submissions/5dd82bf8-84b6-4ef3-8bd3-0215c630b654

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_Conormal_baseMap_d
import Theorems.hex_0a.hex_d2.Thm_GlobalTheory_Conormal_map_d
import Theorems.hex_27.hex_69.Thm_GlobalTheory_MulUnramified_le_preimage_of_comp
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_PrimeSection_appLE_appLE
import Theorems.hex_67.hex_fc.Thm_GlobalTheory_SameZeroScheme_appLE_appLE
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LieVB (omega unitSec dUnit sec sec_hom)
open GlobalTheory.CxForm (relCot dRel)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.RelCotAb
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] [QuasiSeparated A.hom]
namespace GlobalTheory.RelCotAb
theorem _root_.solution {V : S.Opens} {W : A.left.Opens} (hU : V ≤ unitSec A ⁻¹ᵁ W) {T : A.left.Opens}
    (hT : T ≤ A.hom ⁻¹ᵁ V) {W' : (pullback A.hom A.hom).Opens} (hW' : T ≤ pullback.diagonal A.hom ⁻¹ᵁ W')
    (k : W' ≤ divMap A ⁻¹ᵁ W) (a : Γ(A.left, W)) :
    (relCotIso A).hom.app T (pullbackSections A.hom (omega A) hT (dUnit A hU a)) =
      Conormal.d (pullback.diagonal_fst A.hom) hW' ((divMap A).appLE W W' k a) := by
  have h₁ : T ≤ (unitPair A).left ⁻¹ᵁ (pullback.snd A.hom A.hom ⁻¹ᵁ W) :=
    (Conormal.le_preimage_of_comp (unitPair_snd A)).2 (hT.trans (A.hom.preimage_mono hU))
  have k' : W' ≤ (shear A).left ⁻¹ᵁ (pullback.snd A.hom A.hom ⁻¹ᵁ W) := k
  change (shearIso A).hom.app T ((baseIso A).hom.app T _) = _
  erw [Conormal.baseMap_d (sec_hom η[A]) (unitPair_fst A) pullback.condition.symm (unitPair_snd A) hU hT h₁
    le_rfl a]
  erw [Conormal.map_d (unitPair_fst A) (pullback.diagonal_fst A.hom) (shear_left_fst A) (diag_shear_left A)
    h₁ hW' k']
  exact congrArg _ (Conormal.appLE_appLE rfl _ _ _ a)
end GlobalTheory.RelCotAb
