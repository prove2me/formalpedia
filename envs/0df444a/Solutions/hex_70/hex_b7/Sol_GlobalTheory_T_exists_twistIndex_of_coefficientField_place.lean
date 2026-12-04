-- Prove2me | solution 1 for GlobalTheory.T.exists_twistIndex_of_coefficientField_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:35:58.592486+00:00
-- url     : https://prove2.me/submissions/a3df8943-62e4-4ffe-bdfa-a6154063ee5a

import Mathlib
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_ad.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlaceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c0.hex_36.Thm_GlobalTheory_HeightCounting_FormsStep_CoverPl_exists_setting_of_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cf : CharFrame D) (b0 b1 : Big D) (Sx : Finset (PlE D.host)) (T : TwR D.LL0 D.nd)
    (Sp : RingSpec D cf b0 b1 Sx T) (w : D.what₂.places.Pl), ∃ i, T.l i = D.what₂.places.resChar w ∧
      ∀ x : D.LL0, 0 ≤ D.what₂.places.val w (x : D.what₂.LL) ↔
        T.emb0 i x ∈ (algebraMap (T.O0 i) (FractionRing (T.O0 i))).range := by
  first | exact @GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_setting_of_place | exact GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_setting_of_place | (intros; apply GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_setting_of_place <;> assumption)
end _root_.GlobalTheory.T
