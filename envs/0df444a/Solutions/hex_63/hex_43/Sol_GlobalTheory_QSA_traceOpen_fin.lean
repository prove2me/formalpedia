-- Prove2me | solution 1 for GlobalTheory.QSA.traceOpen_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:41.922133+00:00
-- url     : https://prove2.me/submissions/ffb13c3d-66a0-44db-b1d2-adc3a035f351

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_0d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOpen
import Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneReOpenNearOfIsUnitStatement
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuaternionNormOneNearReSqNeOneStatement
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZeroStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenProdStatement
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenPiStatement
import Definitions.hex_a3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenFiniteAdeleRingStatement
import Definitions.hex_83.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsQuaternionNormOneReEqStatement
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePlaceCompletionNhdsNEZeroNeBotStatement
import Definitions.hex_8a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneAdicCompletionNumberFieldStatement
import Definitions.hex_15.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenAdeles
import Theorems.hex_70.hex_98.Thm_GlobalTheory_QSA_traceOpen_field
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_0a.Thm_GlobalTheory_T_eventually_exists_quaternion_norm_one_re_eq
import Theorems.hex_e1.hex_5d.Thm_GlobalTheory_T_quaternionNormOneTraceOpen_finiteAdeleRing
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_T_squaringOpenAtOne_adicCompletion_numberField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA
namespace GlobalTheory.QSA
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    TraceOpen (FiniteAdeleRing (𝓞 F) F) (algebraMap F (FiniteAdeleRing (𝓞 F) F) a)
      (algebraMap F (FiniteAdeleRing (𝓞 F) F) b) := by
  refine GlobalTheory.T.quaternionNormOneTraceOpen_finiteAdeleRing F a b (fun v => ?_) (GlobalTheory.T.eventually_exists_quaternion_norm_one_re_eq F a b ha hb)
  have h2 : (2 : v.adicCompletion F) ≠ 0 := by
    have := (map_ne_zero (algebraMap F (v.adicCompletion F))).2 (two_ne_zero : (2 : F) ≠ 0)
    rwa [map_ofNat] at this
  exact traceOpen_field _ h2 (GlobalTheory.T.squaringOpenAtOne_adicCompletion_numberField F v).2 (GlobalTheory.T.squaringOpenAtOne_adicCompletion_numberField F v).1 _ _ ((map_ne_zero (algebraMap F _)).2 ha)
end GlobalTheory.QSA
