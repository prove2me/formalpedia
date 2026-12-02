-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E2.fst_mem_koszul_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:05.729785+00:00
-- url     : https://prove2.me/submissions/0746e7e7-9a63-4d03-9349-03d9cea96e97

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder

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
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E2
theorem _root_.solution (F : GMod B R k) (s t : R) (d d' : Deg k) : s ∈ (H1 F s t d d').Ann := by
  refine Module.mem_annihilator.2 (fun y => ?_)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-z.1.2, Subtype.ext ?_⟩
  have hz := (mem_Z1_iff_cocycle s t).1 z.2
  rw [bd_coe]
  refine Prod.ext ?_ ?_
  · show t • (-z.1.2) = s • z.1.1
    rw [smul_neg, neg_eq_iff_add_eq_zero, add_comm]; exact hz
  · show -(s • (-z.1.2)) = s • z.1.2
    rw [smul_neg, neg_neg]
end Formalism.MainNotions.V.Pf.V2.Calc.E2
