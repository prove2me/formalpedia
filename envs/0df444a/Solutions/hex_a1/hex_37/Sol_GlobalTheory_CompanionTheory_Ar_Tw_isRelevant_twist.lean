-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.isRelevant_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:03:37.652595+00:00
-- url     : https://prove2.me/submissions/2a260984-d64b-4997-9d20-3a456d5d8bf2

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Theorems.hex_be.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Tw_comap_inc_twist
import Theorems.hex_66.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Tw_xN_not_mem_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) {W : Ideal (MRing ι)} (hW : W ≠ ⊤) (hr : IsRelevant W) :
    IsRelevant (twist p W) := by
  intro o
  cases o with
  | none => exact ⟨(0 : Fin 2), xN_not_mem_twist p hW⟩
  | some k =>
    obtain ⟨i, hi⟩ := hr k
    refine ⟨i, fun h => hi ?_⟩
    have : inc (X ⟨k, i⟩ : MRing ι) ∈ twist p W := by
      simpa [inc, oldIdx] using h
    rw [← comap_inc_twist p W]
    exact this
end GlobalTheory.CompanionTheory.Ar.Tw
