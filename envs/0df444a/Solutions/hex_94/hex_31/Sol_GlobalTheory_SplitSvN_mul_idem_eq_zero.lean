-- Prove2me | solution 1 for GlobalTheory.SplitSvN.mul_idem_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:06:11.027813+00:00
-- url     : https://prove2.me/submissions/e4acf3c0-567c-4fc2-97c1-bfb63ddad353

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_8f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuou
import Definitions.hex_32.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacter
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Theorems.hex_11.hex_e4.Thm_GlobalTheory_SplitSvN_evFin_idem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.SplitSvN
open MeasureTheory Matrix ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SplitSvN
theorem _root_.solution (S : Finset (Pl F)) (t : AF F) (h1 : evI F t = 0) (h2 : ∀ w ∈ S, evFin F w t = 0) :
    t * idem S = 0 := by
  classical
  have h3 : fstA F t = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact h1)
  refine Prod.ext ?_ (RestrictedProduct.ext _ _ fun w => ?_)
  · change fstA F (t * idem S) = 0
    rw [map_mul, h3, zero_mul]
  · change evFin F w (t * idem S) = 0
    rw [map_mul, evFin_idem]
    split_ifs with hw
    · rw [h2 w hw, zero_mul]
    · rw [mul_zero]
end GlobalTheory.SplitSvN
