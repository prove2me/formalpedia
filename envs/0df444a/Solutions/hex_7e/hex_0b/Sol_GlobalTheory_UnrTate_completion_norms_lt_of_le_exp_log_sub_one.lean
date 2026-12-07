-- Prove2me | solution 1 for GlobalTheory.UnrTate.completion_norms.lt_of_le_exp_log_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:30.988074+00:00
-- url     : https://prove2.me/submissions/72bf6351-3b10-48f2-ba53-3b68f3b6dd12

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate GlobalTheory.UnrTate.completion_norms
namespace GlobalTheory.UnrTate.completion_norms
theorem _root_.solution {t s : WithZero (Multiplicative ℤ)} (ht : t ≠ 0)
    (hs : s ≤ WithZero.exp (WithZero.log t - 1)) : s < t := by
  refine lt_of_le_of_lt hs ?_
  conv_rhs => rw [← WithZero.exp_log ht]
  exact WithZero.exp_lt_exp.2 (by omega)
end GlobalTheory.UnrTate.completion_norms
