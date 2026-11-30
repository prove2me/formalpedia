-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.ann_sup_le_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:29.743042+00:00
-- url     : https://prove2.me/submissions/6679964d-e3a3-4dde-9c09-e08fe9405216

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_40.hex_e3.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ann_le_quo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (F : GMod B R k) (σ : R) : F.Ann ⊔ Ideal.span {σ} ≤ (F.quot σ).Ann := by
  refine sup_le (ann_le_quo F _) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  refine Module.mem_annihilator.mpr fun x => ?_
  have hx : ∀ x : F.M ⧸ LinearMap.range (LinearMap.lsmul R F.M σ), σ • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, rfl⟩
  exact hx x
end Formalism.MainNotions.V.Pf.V2.Calc.E4
