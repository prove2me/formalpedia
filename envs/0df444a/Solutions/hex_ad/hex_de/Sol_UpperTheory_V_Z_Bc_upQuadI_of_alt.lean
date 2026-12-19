-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.upQuadI_of_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T03:51:20.154915+00:00
-- url     : https://prove2.me/submissions/4a6e8432-97b8-49cc-ba54-c2ca3e04a0d5

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_3c.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadLiftRealToComplexOfBaseChange
import Definitions.hex_77.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicFormHyp
import Definitions.hex_09.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TSelfTwGal
import Definitions.hex_1c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TIsoOfFrob
import Definitions.hex_95.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ExistsPrimeIndex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_52.hex_71.Thm_GlobalTheory_LengthCommensurable_inf
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_d0.hex_ff.Thm_UpperTheory_Reformulated_B_H13_schur_twist_holds
import Theorems.hex_d7.hex_bc.Thm_UpperTheory_V_Af_iso_of_frobenius_of_printed_results
import Theorems.hex_0e.hex_e7.Thm_UpperTheory_V_Br_bcAtt0
import Theorems.hex_a6.hex_d3.Thm_UpperTheory_baseChange_noSelfTwist_of_frobenius_sign_irreducible
import Theorems.hex_6e.hex_f4.Thm_UpperTheory_exists_quadratic_sign_character
import Theorems.hex_1f.hex_06.Thm_UpperTheory_frobenius_eigenvalues_twist
import Theorems.hex_19.hex_86.Thm_UpperTheory_frobenius_sign_compatibility
import Theorems.hex_52.hex_18.Thm_UpperTheory_galoisRep_irreducibility_criterion
import Theorems.hex_84.hex_98.Thm_UpperTheory_schur_twist_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Base UpperTheory.V.Published UpperTheory.V.Sd Formalism.L2.Host.CT UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (hP : _root_.UpperTheory.V.Af.Hypotheses') (h : QuadLiftRealToComplexRankTwo) : UpQuadI := by
  intro F E Ω _ _ _ _ _ _ _ _ _ _ _ _ l _ ι hE r π hr hreg hatt hirr
  obtain ⟨P, hBC⟩ := (h F E hE π hreg).resolve_left fun ⟨η, hη, ht⟩ =>
    UpperTheory.baseChange_noSelfTwist_of_frobenius_sign_irreducible (_root_.UpperTheory.V.Af.iso_of_frobenius_of_printed_results hP) UpperTheory.frobenius_eigenvalues_twist UpperTheory.exists_quadratic_sign_character UpperTheory.frobenius_sign_compatibility UpperTheory.schur_twist_holds UpperTheory.galoisRep_irreducibility_criterion F E Ω l ι hE 2 r π hr hatt hirr η hη ht
  have h1 := UpperTheory.V.Br.bcAtt0 F E Ω l ι 2 r π P hBC
  exact ⟨P, h1.1 hreg, h1.2 hatt ((UpperTheory.galoisRep_irreducibility_criterion.1 _ Unit _ 2 _).2.1 hirr), hBC.inf⟩
end UpperTheory.V.Z.Bc
