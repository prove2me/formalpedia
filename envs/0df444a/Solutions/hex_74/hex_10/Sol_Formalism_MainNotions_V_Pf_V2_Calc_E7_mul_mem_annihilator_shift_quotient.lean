-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.mul_mem_annihilator_shift_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:10:18.185522+00:00
-- url     : https://prove2.me/submissions/1f4dc339-6616-490d-a66e-dde582673e7e

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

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
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution : s * s' ∈ ((F.shift d).quot s').Ann :=
  Module.mem_annihilator.2 fun y => by
    obtain ⟨x, rfl⟩ := (LinearMap.range (LinearMap.lsmul R F.M s')).mkQ_surjective y
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨s • x, ?_⟩
    show s' • s • x = (s * s') • x
    rw [← mul_smul, mul_comm]
end Formalism.MainNotions.V.Pf.V2.Calc.E7
