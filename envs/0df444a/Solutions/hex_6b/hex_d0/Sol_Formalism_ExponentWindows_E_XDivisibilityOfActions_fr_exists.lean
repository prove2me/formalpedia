-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.fr_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:40.425725+00:00
-- url     : https://prove2.me/submissions/b5caf0b1-a86c-43d9-a372-5f5384c6250d

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_45.hex_ea.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_main
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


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
theorem _root_.solution {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {e : V} (he : e ∈ L.N c)
    (k : ℕ) : ∃ d : ℕ → V, (∀ t, d t ∈ L.N c) ∧
      L.γ c (fr B k e d) - fr B k e d ∈ sm (X ^ (k + 1)) (L.N c) := by
  obtain ⟨b, d, hbd, hres⟩ := hh_main L hE h9 c (z := -(L.γ c e - e))
    (Submodule.neg_mem _ (h9 c e he)) k
  refine ⟨fun t => if 1 ≤ t ∧ t ≤ k then d t else 0, fun t => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hbd t h.1 h.2).2
    · exact Submodule.zero_mem _
  · have hs : ∑ t ∈ Finset.Ico 1 (k + 1), (B.lc ^ (hhA B.ℓ k - hhA B.ℓ t) * X ^ t) •
        (if 1 ≤ t ∧ t ≤ k then d t else 0) =
        ∑ t ∈ Finset.Ico 1 (k + 1), (B.lc ^ b t * X ^ t) • d t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
      rw [if_pos ⟨h1, by omega⟩]
      have := (hbd t h1 (by omega)).1
      have e1 : hhA B.ℓ k - hhA B.ℓ t = b t := by omega
      rw [e1]
    simp only [fr]
    rw [hs]
    convert hres using 1
    rw [map_add, γ_lc, smul_neg, smul_sub]
    abel
end Formalism.ExponentWindows.E.XDivisibilityOfActions
