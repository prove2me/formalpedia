-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.W1_retuple
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:22:20.36976+00:00
-- url     : https://prove2.me/submissions/b7de91bf-01af-4d5f-9b3c-82274e193486

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}
theorem solution (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (μ : HeightOneSpectrum (𝓞 K) → Bs.Tup)
    (Tw : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)) :
    (retuple X μ Tw).W1 cr N w ↔ X.W1 cr N w := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
