-- Prove2me | solution 1 for P2M_GlobalTheory_CentreCusp_idem_mul_eq_zero_of_mul_eq_zero__3c0fcd7356f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:04.893594+00:00
-- url     : https://prove2.me/submissions/ddfdcf53-b5af-450c-a887-3802693a1708

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqOfGenericUniqueComplexPoint
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_2c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsComponentFiniteDimensionalAndSpanned
import Definitions.hex_a7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormPairQuotientHorizontalGeneratorStatement
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReadingStatement
import Definitions.hex_47.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSectionStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwSecOfConst
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinition
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCoverComponentExtendsToRankOneCuspData
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalCongruenceBackTriangularFrame
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_92.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPositivityPrincipalisation
import Theorems.hex_ca.hex_33.Thm_P2M_GlobalTheory_CentreCusp_genVal_ne_zero_of_mem_cuspOn__9466be044c14
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_11.hex_78.Thm_GlobalTheory_AllWt_mul_mem_secZ
import Theorems.hex_20.hex_d6.Thm_GlobalTheory_CompHt_genVal_apply
import Theorems.hex_20.hex_a9.Thm_GlobalTheory_CompHt_secZ_eq_zero_of_genVal
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CentreCusp
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.CompHt GlobalTheory.FlatCore
open Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
  {Z : Comp Xo c} {G : WTZ E} {f : Rul Xo c}
namespace GlobalTheory.CentreCusp
theorem _root_.solution (hf : f ∈ cuspOn U Z G) (hf0 : f ≠ 0) {e' : Ix Dw → ℤ} {s : Rul Xo c}
    (hs : s ∈ secZ Xo c e') (hsf : s * f = 0) : idem Z * s = 0 := by
  have hG : GenFrEx Xo c := (GlobalTheory.Reg.genFrEx_and_genFromTest E H Dw l Xo c).1
  have h1 : genVal Z s = 0 := by
    have h2 := congrArg (genVal Z) hsf
    rw [map_mul, map_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right (genVal_ne_zero_of_mem_cuspOn' hf hf0)
  refine secZ_eq_zero_of_genVal (mul_mem_secZ (idem_mem_secZ Z) hs) fun Z' => ?_
  rw [map_mul]
  by_cases hZ : Z' = Z
  · rw [hZ, h1, mul_zero]
  · rw [genVal_apply hG Z' (idem Z), evC_eq_zero hG hZ (idem_mem_suppOn Z), zero_mul]
end GlobalTheory.CentreCusp
