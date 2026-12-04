-- Prove2me | solution 1 for GlobalTheory.RingActData.corr_of_val_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:14.03826+00:00
-- url     : https://prove2.me/submissions/3508e0c1-cd90-476d-8266-4b28cd252b48

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationDataStatement
import Definitions.hex_dc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculusStatement
import Definitions.hex_e3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinearStatement
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommuteStatement
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_db.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CorrOfGenericOfIsSeparated
import Definitions.hex_d8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionDegenerationLinearUniformisation
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_89.Thm_GlobalTheory_corr_of_corr_pullGen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.RingActData
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.RingActData
theorem _root_.solution (F : Type) [Field F] [Algebra (FractionRing R) F] {X : Scheme.{0}} {L : LB X} (hL : L.IsLB)
    {K K' : Type} [Fintype K] [Fintype K'] {φ : K → ((TK R).left ⟶ X)} {ε : K → ℤ} {φ' : K' → ((TK R).left ⟶ X)}
    {ε' : K' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    (h : ∀ (y : (TF (R := R) F).left) J, Good L y J →
      val t (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J = val t' (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J) :
    LB.Gen.Corr L φ ε φ' ε' t t' := by
  have hf : Flat (jFK (R := R) F) := Flat.SpecMap_iff.2 (by
    show (algebraMap (FractionRing R) F).Flat
    exact RingHom.flat_algebraMap_iff.2 inferInstance)
  have hs : Surjective (jFK (R := R) F) := ⟨fun x => ⟨(⊥ : PrimeSpectrum F),
    Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _⟩⟩
  have he : Epi (jFK (R := R) F) := Flat.epi_of_flat_of_surjective _
  refine GlobalTheory.corr_of_corr_pullGen L φ ε φ' ε' t t' (jFK (R := R) F) (fun U => GlobalTheory.FunDescent.app_injective _ U)
    (fun a b e => (cancel_epi _).1 e) (corr_of_val hL fun y J hJ => ?_)
  exact (val_pull hJ _ _ _).trans ((h y J hJ).trans (val_pull hJ _ _ _).symm)
end GlobalTheory.RingActData
