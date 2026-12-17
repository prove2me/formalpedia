-- Prove2me | solution 1 for GlobalTheory.T.torsionChar_extends_divisible_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:23:06.351279+00:00
-- url     : https://prove2.me/submissions/96d108c1-47c9-4f34-b6c5-610245846db2

import Mathlib
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevelStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_TorsCharExt_exists_extension
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X) (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [CharZero C] (x : Sp ↥(intO C) ⟶ X) (q q' : ℕ), q' ≠ 0 → q ∣ q' → ∀ c : TorsChar t x q, ∃ c' : TorsChar t x q', ∀ (B : Type) [CommRing B] [Algebra ↥(intO C) B] [Module.Finite ↥(intO C) B] (w : Over.mk (spMap (algebraMap ↥(intO C) B) ≫ x) ⟶ t.G), w ^ q = 1 → c'.χ B w = c.χ B w := by
  first | exact @GlobalTheory.TorsCharExt.exists_extension | exact GlobalTheory.TorsCharExt.exists_extension | (intros; apply GlobalTheory.TorsCharExt.exists_extension <;> assumption)
end _root_.GlobalTheory.T
