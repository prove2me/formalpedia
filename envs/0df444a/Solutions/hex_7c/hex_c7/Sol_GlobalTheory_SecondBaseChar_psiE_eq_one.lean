-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.psiE_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:28.935749+00:00
-- url     : https://prove2.me/submissions/6ae2c003-227a-4964-afa3-dffb88db10aa

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_f6.hex_45.Thm_Formalism_L2_NCov_chi_add
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_db.hex_de.Thm_GlobalTheory_FinPl_Conductor_chi_add
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_FinPl_Conductor_psiE_eq_chi
import Theorems.hex_93.hex_15.Thm_GlobalTheory_FunObj_Good_mem_intAE
import Theorems.hex_10.hex_49.Thm_GlobalTheory_IdeleAA_chi_dual
import Theorems.hex_84.hex_d1.Thm_GlobalTheory_IdeleAA_finPart_incA
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_LatVac_finPart_incA
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {t : AE D} (h0 : infPart D t = 0)
    (h : ∀ d ∈ (GlobalTheory.IdeleAA.Dual D)⁻¹, ∀ Q : HeightOneSpectrum (𝓞 D.host.E),
      Valued.v (cpt (D := D) Q (toEAf D (incA D d * t))) ≤ 1) : psiE ψ t = 1 := by
  have hne : GlobalTheory.IdeleAA.Dual D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have h1 : (1 : D.host.E) ∈ GlobalTheory.IdeleAA.Dual D * (GlobalTheory.IdeleAA.Dual D)⁻¹ := by
    rw [mul_inv_cancel₀ hne]; exact FractionalIdeal.one_mem_one _
  have key : GlobalTheory.FinPl.Conductor.chi ψ (finPart D (incA D 1 * t)) = 1 := by
    refine FractionalIdeal.mul_induction_on
      (C := fun x => GlobalTheory.FinPl.Conductor.chi ψ (finPart D (incA D x * t)) = 1) h1 ?_ ?_
    · intro i hi j hj
      have h2 := GlobalTheory.IdeleAA.chi_dual hψ (γ := 1) (fun v => by rw [map_one]; exact one_mem _) hi
        (Good.mem_intAE (h j hj))
      rw [RingHom.map_mul (incA D), mul_assoc, RingHom.map_mul (finPart D), GlobalTheory.LatVac.finPart_incA]
      exact h2
    · intro x y hx hy
      rw [RingHom.map_add, add_mul, RingHom.map_add, GlobalTheory.FinPl.Conductor.chi_add, hx, hy, one_mul]
  rw [GlobalTheory.FinPl.Conductor.psiE_eq_chi ψ h0]
  rwa [RingHom.map_one, one_mul] at key
end GlobalTheory.SecondBaseChar
