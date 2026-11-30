-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.length_tensor_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:57.484295+00:00
-- url     : https://prove2.me/submissions/3c1de2a4-31be-4fb4-a330-7c4721647c9f

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (O : Type*) [CommRing O] [IsLocalRing O] [Algebra A O] [Algebra (Localization.AtPrime P) O]
    [IsScalarTower A (Localization.AtPrime P) O] [IsLocalHom (algebraMap (Localization.AtPrime P) O)]
    [Module.Flat (Localization.AtPrime P) O] (Q : Type*) [AddCommGroup Q] [Module A Q] :
    Module.length O (O ⊗[A] Q) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl Q) *
        Module.length O (O ⧸ (maximalIdeal (Localization.AtPrime P)).map (algebraMap (Localization.AtPrime P) O)) := by
  rw [← IsLocalRing.length_baseChange (Localization.AtPrime P) O (LocalizedModule P.primeCompl Q)]
  have e1 : (Localization.AtPrime P) ⊗[A] Q ≃ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl Q :=
    (IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl Q)).equiv
  have e2 : O ⊗[Localization.AtPrime P] ((Localization.AtPrime P) ⊗[A] Q) ≃ₗ[O] O ⊗[A] Q :=
    AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime P) O O Q
  have e3 : O ⊗[Localization.AtPrime P] ((Localization.AtPrime P) ⊗[A] Q) ≃ₗ[O]
      O ⊗[Localization.AtPrime P] (LocalizedModule P.primeCompl Q) := e1.baseChange _ O _ _
  exact (e2.symm.trans e3).length_eq
end Formalism.BasicNotions.FBC
