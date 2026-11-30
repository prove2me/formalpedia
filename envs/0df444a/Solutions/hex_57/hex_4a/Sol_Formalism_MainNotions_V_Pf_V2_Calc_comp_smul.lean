-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.comp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:45.977146+00:00
-- url     : https://prove2.me/submissions/5a5b3f5b-9ecf-447a-ae92-a8df303730c6

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr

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
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R) (F : GMod B R k) [Decomposition F.gr]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution
    (hs : ∀ {d m : Deg k} {a : R} {x : F.M}, a ∈ 𝒜 d → x ∈ F.gr m → a • x ∈ F.gr (d + m))
    {d : Deg k} {a : R} (ha : a ∈ 𝒜 d) (x : F.M) (m : Deg k) :
    (decompose F.gr (a • x) (d + m) : F.M) = a • (decompose F.gr x m : F.M) := by
  induction x using DirectSum.Decomposition.inductionOn F.gr with
  | zero => simp
  | @homogeneous n y =>
    by_cases hnm : n = m
    · subst hnm
      rw [decompose_of_mem_same F.gr (hs ha y.2), decompose_of_mem_same F.gr y.2]
    · rw [decompose_of_mem_ne F.gr (hs ha y.2) (fun hh => hnm (add_left_cancel hh)),
        decompose_of_mem_ne F.gr y.2 hnm, smul_zero]
  | add x y hx hy =>
    simp only [smul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]
end Formalism.MainNotions.V.Pf.V2.Calc
