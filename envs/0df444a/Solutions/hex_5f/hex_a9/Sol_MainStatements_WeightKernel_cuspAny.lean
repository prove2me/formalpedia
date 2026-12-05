-- Prove2me | solution 1 for MainStatements.WeightKernel.cuspAny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:31.098432+00:00
-- url     : https://prove2.me/submissions/cf138ea0-5fd2-40a4-b5a4-06c43a402ec3

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_3c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTerm
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_67.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PCuspAny
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_LocGL_idem_mem
import Theorems.hex_43.hex_7d.Thm_GlobalTheory_Orb_IsTestFin_isFinFamily
import Theorems.hex_dd.hex_c8.Thm_GlobalTheory_Orb_SplitAt_idem_mem
import Theorems.hex_95.hex_8c.Thm_GlobalTheory_Orb_conv_mem_SB
import Theorems.hex_b6.hex_e3.Thm_GlobalTheory_Proof_parabolic_and_constant_term_parabolicAtSplitPlaces
import Theorems.hex_4d.hex_66.Thm_GlobalTheory_T_typeHypothesis_forms_agree
import Theorems.hex_75.hex_19.Thm_GlobalTheory_T_typeIdempotent_unipotentIntegral_vanish_splitPlace
import Theorems.hex_e4.hex_44.Thm_GlobalTheory_T_unipotentIntegrals_pureTensor_vanish_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing GlobalTheory.Proof.parabolic_and_constant_term
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.WeightKernel
theorem _root_.solution : MainStatements.WeightKernel.CuspAny := by
  intro D V hodd T U hNoFixed μf hμf ff hff fa hA 𝔉 hP
  have := hμf
  have hH := (GlobalTheory.T.typeHypothesis_forms_agree D V T hNoFixed).1
  obtain ⟨a, ha0, ha2, hpar⟩ := parabolicAtSplitPlaces D V hodd T 𝔉 hP
  obtain ⟨v, hv⟩ := hH a ha0 (by omega)
  obtain ⟨h, hh, e⟩ := hff.2.1 v
  have hF := hff.isFinFamily
  have he := (T.frame v).idem_mem (μf v.1) (T.τ v)
  refine GlobalTheory.T.unipotentIntegrals_pureTensor_vanish_of_local D V 𝔉 fa ff hA hF v.1 fun ν _ x y => ?_
  exact (GlobalTheory.T.typeIdempotent_unipotentIntegral_vanish_splitPlace D V T v a ha0 (by omega) hv 𝔉 (hpar v).1 (μf v.1) _ (conv_mem_SB he hh) (ff v.1) (Or.inr e)
    ν x y).2
end MainStatements.WeightKernel
