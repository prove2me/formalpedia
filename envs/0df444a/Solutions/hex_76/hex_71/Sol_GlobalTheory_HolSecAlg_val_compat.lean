-- Prove2me | solution 1 for GlobalTheory.HolSecAlg.val_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:20:18.558687+00:00
-- url     : https://prove2.me/submissions/bbff28de-2ced-4232-ab9c-85d355cbcfd0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
namespace GlobalTheory.HolSecAlg
theorem _root_.solution {X : Scheme.{0}} {M : LB X} (s : M.Sec) (x : Sp ℂ ⟶ X) (i j : M.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ (M.U i ⊓ M.U j)) :
    valAt' x (M.U i) (s.f i) = valAt' x (M.U i ⊓ M.U j) (M.g i j).val * valAt' x (M.U j) (s.f j) := by
  have := congrArg (valAt' x (M.U i ⊓ M.U j)) (s.compat i j)
  rwa [valAt'_mul, valAt'_map x _ _ h, valAt'_map x _ _ h] at this
end GlobalTheory.HolSecAlg
