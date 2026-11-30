-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_sat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:45.250482+00:00
-- url     : https://prove2.me/submissions/6b5c1cc6-fa73-4e97-86a5-73993955c870

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_dd.hex_76.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_mem_segL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (m : ℤ → ℤ) (th : ℤ → ℝ)
    (nu : Fin (segN F j + 1) → Fin r → ℤ) (ka : Fin (segN F j + 1) → Fin K → ℤ) :
    (∀ e ∈ segL F j m th, e.Sat nu ka) ↔ ∀ i : Fin (segN F j), ¬ F.IsW j (segE F j i) →
      (Even (segE F j i) → ka i.succ 0 + m (segE F j i) ≤ nu i.castSucc (lastIdx r)) ∧
      (¬ Even (segE F j i) → ka i.castSucc 0 + m (segE F j i) ≤ nu i.succ (lastIdx r)) ∧
      th (segE F j i) ≤ ((nu i.castSucc (lastIdx r) : ℤ) : ℝ) := by
  constructor
  · intro h i hW
    have h1 := h _ ((comb_mem_segL F j m th _).mpr ⟨i, hW, Or.inl rfl⟩)
    have h2 := h _ ((comb_mem_segL F j m th _).mpr ⟨i, hW, Or.inr rfl⟩)
    refine ⟨fun he => ?_, fun he => ?_, ?_⟩
    · rw [if_pos he] at h1; exact h1
    · rw [if_neg he] at h1; exact h1
    · exact Int.ceil_le.mp h2
  · intro h e he
    obtain ⟨i, hW, rfl | rfl⟩ := (comb_mem_segL F j m th e).mp he
    · obtain ⟨cE, cO, -⟩ := h i hW
      by_cases hev : Even (segE F j i)
      · rw [if_pos hev]; exact cE hev
      · rw [if_neg hev]; exact cO hev
    · exact Int.ceil_le.mpr (h i hW).2.2
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
