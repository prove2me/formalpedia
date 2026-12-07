-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_FieldsEx_finite_M__fa1b69cf11da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:38.967854+00:00
-- url     : https://prove2.me/submissions/212f765e-b1fd-4f82-898a-44afc121f7dd

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_3c.hex_c6.Thm_GlobalTheory_Mem_FieldsEx_finite_adjoin_roots
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_00.hex_9d.Thm_GlobalTheory_Published_IsGoodCMCurve_isElliptic
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField
import Theorems.hex_80.hex_13.Thm_GlobalTheory_Published_sqrtNegNat_sq
import Theorems.hex_eb.hex_ec.Thm_GlobalTheory_T_ellipticTorsionPointCoordinates_finite
import Theorems.hex_64.hex_7c.Thm_GlobalTheory_T_isAlgebraic_of_ellipticTorsionCoordinates_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {P : Pre} (D : FieldDat P) (C : Chars P)
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution : FiniteDimensional ℚ D.M' := by
  have := D.good.numberField
  have := D.good.isElliptic
  have : (D.curve.baseChange ℂ).IsElliptic := inferInstanceAs (D.curve.map (algebraMap D.jField ℂ)).IsElliptic
  have hfin := GlobalTheory.T.ellipticTorsionPointCoordinates_finite (D.curve.baseChange ℂ) 12 (by norm_num)
  have h1 : FiniteDimensional ℚ ℚ⟮sqrtNegNat P.host.d⟯ := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.of_pow two_pos (by rw [sqrtNegNat_sq]; exact (isIntegral_natCast _).neg))
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (torsionCoords (D.curve.baseChange ℂ) 12)) := by
    have := hfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz =>
      (GlobalTheory.T.isAlgebraic_of_ellipticTorsionCoordinates_finite D.jField D.curve 12 hfin z hz).isIntegral
  have h3 := finite_adjoin_roots (n := 12) (a := (D.curve.Δ : ℂ)) (by norm_num)
    ((Algebra.IsIntegral.isIntegral (R := ℚ) D.curve.Δ).map D.jField.val)
  unfold FieldDat.M' discField torsionField hilbertField
  infer_instance
end GlobalTheory.Mem.FieldsEx
