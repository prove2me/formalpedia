-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.valRuled_of_noPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:53:01.574129+00:00
-- url     : https://prove2.me/submissions/4563351f-aa66-43b2-927c-411cecc32e8e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {D}
namespace Formalism.MainNotions.PDVN
theorem _root_.solution (X : Formalism.MainNotions.ExistsIdealDenominator.Geo D) (h : ∀ i j, IsEmpty (D.nth.Pt i j))
    (e : ∀ i : D.ntw.Tw, 𝓞 D.host.E →+* ℂ_[D.ntw.l i]) : ValRuled X := by
  refine ⟨{
    Bx := fun _ _ => Unit
    Ex := fun _ _ => Unit
    lx := fun _ _ _ => ()
    le := fun _ _ _ => ()
    slx := fun i _ _ => e i
    rk := fun _ _ _ => 0
    rk_inj := fun _ _ _ _ _ => rfl
    ord := fun i j => ?_
    pt := fun i j y => (h i j).elim y }⟩
  unfold OrdRule
  exact List.pairwise_of_forall fun _ _ hne => (hne rfl).elim
end Formalism.MainNotions.PDVN
