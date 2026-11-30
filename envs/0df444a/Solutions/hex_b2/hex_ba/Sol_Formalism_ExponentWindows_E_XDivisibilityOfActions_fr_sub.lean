-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:51.326394+00:00
-- url     : https://prove2.me/submissions/b708388a-bf57-4541-80ce-1aceee1189c9

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (k : ℕ) (e : V) {d : ℕ → V} {S : Submodule (PowerSeries O) V}
    (hd : ∀ t, d t ∈ S) : fr B k e d - B.lc ^ hhA B.ℓ k • e ∈ sm X S := by
  simp only [fr, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have : (B.lc ^ (hhA B.ℓ k - hhA B.ℓ (t + 1)) * X ^ (t + 1)) • d (t + 1) =
      (X : PowerSeries O) • ((B.lc ^ (hhA B.ℓ k - hhA B.ℓ (t + 1)) * X ^ t) • d (t + 1)) := by
    rw [smul_smul]
    congr 1
    ring
  rw [this]
  exact smul_mem_sm _ (Submodule.smul_mem _ _ (hd _))
end Formalism.ExponentWindows.E.XDivisibilityOfActions
