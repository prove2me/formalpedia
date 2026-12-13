-- Prove2me | solution 2 for ActuarialValuation.finiteHorizonPolicyValue_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:36.78454+00:00
-- url     : https://prove2.me/submissions/55fc86eb-b21f-49df-99c9-f85668127ea9

import Mathlib
import Definitions.hex_5c.hex_6a.Def_actuarial_finiteHorizonPolicyValue
open MeasureTheory
open ActuarialValuation
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (reward : S → A → ℝ)
  (v : ℝ) (terminal : S → ℝ) (policy : ℕ → S → A) (s : S)
  :
  finiteHorizonPolicyValue P reward v terminal policy 0 s = terminal s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteHorizonPolicyValue; try unfold reward; try unfold terminal; first | rfl | simp_all | ring | omega | grind | aesop)
