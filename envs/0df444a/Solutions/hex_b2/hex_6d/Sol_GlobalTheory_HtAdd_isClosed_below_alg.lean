-- Prove2me | solution 1 for GlobalTheory.HtAdd.isClosed_below_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:47:17.534011+00:00
-- url     : https://prove2.me/submissions/005a3af1-2de1-4619-adf4-f6e7a63f7426

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqnRatio
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundle
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetsOfParOf
import Definitions.hex_72.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunctionStatement
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFiniteStatement
import Definitions.hex_94.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquationRatioUnitLocalStatement
import Definitions.hex_a8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricNormDivisorSumStatement
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_ProjBlowup_Proportional_of_comp
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory AlgebraicGeometry IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtAdd
namespace GlobalTheory.HtAdd
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} (y : AlgPt Y) :
    IsClosed ({below y.1} : Set Y.X) := by
  have hint : IsIntegralHom (y.1 ≫ Y.str) := by
    rw [y.2]
    exact IsIntegralHom.SpecMap_iff.2 fun z => Algebra.IsIntegral.isIntegral z
  have hp : IsIntegralHom y.1 := IsIntegralHom.of_comp y.1 Y.str
  have hc : IsClosed ({IsLocalRing.closedPoint (AlgebraicClosure F)} : Set (Sp (AlgebraicClosure F))) :=
    IsLocalRing.isClosed_singleton_closedPoint _
  have := y.1.isClosedMap _ hc
  exact (Set.image_singleton (f := ⇑y.1) (a := IsLocalRing.closedPoint (AlgebraicClosure F))) ▸ this
end GlobalTheory.HtAdd
