-- Prove2me | solution 1 for GlobalTheory.LatModel.Eventually.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:10:20.790044+00:00
-- url     : https://prove2.me/submissions/24fa2a3b-fcaf-4ea5-8438-5594600615bf

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_LatModel_IsPlaceOver_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal
open GlobalTheory GlobalTheory.LatModel
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
namespace GlobalTheory.LatModel
namespace Eventually
theorem _root_.solution {P Q : Subring ℂ → Prop} (h₁ : Eventually l lam P) (h₂ : Eventually l lam Q) :
    Eventually l lam fun R ↦ P R ∧ Q R := by
  obtain ⟨k, hk, H⟩ := h₁
  obtain ⟨k', hk', H'⟩ := h₂
  exact ⟨k ⊔ k', inferInstance, fun R hR ↦ ⟨H R (hR.mono le_sup_left), H' R (hR.mono le_sup_right)⟩⟩
end Eventually
end GlobalTheory.LatModel
