-- Prove2me | solution 1 for GlobalTheory.Div.TwistConst.const_of_step3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:22.958685+00:00
-- url     : https://prove2.me/submissions/5c214e4e-ac2d-4f28-bdc6-534b904cdc38

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_36.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDegreeOfEulerChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.TwistConst
namespace GlobalTheory.Div.TwistConst
theorem _root_.solution {a : ℕ → ℚ} (h : ∀ n, a (n + 3) - 3 * a (n + 2) + 3 * a (n + 1) - a n = 0)
    {c : ℚ} (hc : ∀ᶠ n in atTop, a n = c) : a 0 = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have key : ∀ j n, N ≤ n + j → a n = c ∧ a (n + 1) = c ∧ a (n + 2) = c := by
    intro j
    induction j with
    | zero => intro n hn; exact ⟨hN n (by omega), hN _ (by omega), hN _ (by omega)⟩
    | succ j ih =>
      intro n hn
      obtain ⟨h1, h2, h3⟩ := ih (n + 1) (by omega)
      have := h n
      refine ⟨?_, h1, h2⟩
      rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at *
      linarith
  exact (key N 0 (by omega)).1
end GlobalTheory.Div.TwistConst
