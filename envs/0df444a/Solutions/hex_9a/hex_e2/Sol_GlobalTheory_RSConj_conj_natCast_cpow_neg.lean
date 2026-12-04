-- Prove2me | solution 1 for GlobalTheory.RSConj.conj_natCast_cpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:30.533298+00:00
-- url     : https://prove2.me/submissions/d76bc41c-a76e-430e-8ffd-1fbe5d535869

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_5c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
noncomputable section
open GlobalTheory GlobalTheory.RSConj
namespace GlobalTheory.RSConj
theorem _root_.solution (q : ℕ) (x : ℝ) :
    starRingEnd ℂ ((q : ℂ) ^ (-(x : ℂ))) = (q : ℂ) ^ (-(x : ℂ)) := by
  have h : (q : ℂ) ^ (-(x : ℂ)) = (((q : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg q)]
    push_cast
    rfl
  rw [h, Complex.conj_ofReal]
end GlobalTheory.RSConj
