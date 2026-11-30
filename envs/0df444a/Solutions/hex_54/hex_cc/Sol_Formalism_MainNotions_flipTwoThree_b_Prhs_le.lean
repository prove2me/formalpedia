-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_Prhs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:22:36.857991+00:00
-- url     : https://prove2.me/submissions/38229643-6401-4d59-a57d-b99bc39ce438

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
import Theorems.hex_0d.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_b_card_tops
import Theorems.hex_1d.hex_74.Thm_Formalism_MainNotions_flipTwoThree_b_coef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ} (CP : ℝ)
    (hn : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) :
    Prhs D u CP L b' Sc eta ≤ -(∑ t ∈ tops D, aT D u t * Real.log (Tu D u)) +
      |CP| * (4 * Cn + 5) * (D.R.f * D.R.m * D.R.N D.R.m * b' * L) := by
  obtain ⟨hL1, hCn, hb4, hbb, hN, hsm, hL, h8⟩ := b_nums hn
  have hSc : 1 ≤ Sc := hn.2.2.2.2.2.2.1
  have heta : 1 ≤ eta := hn.2.2.2.2.2.2.2.1
  have hT := hn.2.2.1
  have hlogT : 0 ≤ Real.log (Tu D u : ℝ) := Real.log_natCast_nonneg _
  have hm1 : (1 : ℝ) ≤ D.R.m := by have := D.R.two_le_m; exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hN1 : (1 : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast D.R.N_pos D.R.m
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  have hTT : (D.host.TT.card : ℝ) ≤ D.R.f := by
    rw [← b_card_tops, ← D.what₂.card_Tau]
    exact_mod_cast Finset.card_le_univ _
  set f : ℝ := (D.R.f : ℝ)
  set m : ℝ := (D.R.m : ℝ)
  set N : ℝ := (D.R.N D.R.m : ℝ)
  set lT : ℝ := Real.log (Tu D u)
  set Y : ℝ := f * m * N * b' * L with hY
  have hmNL : 0 ≤ m * N * L := by positivity
  have hZ : lT + N * L ≤ (Cn + 1) * (m * N * L) := by
    have h1 : Cn * m * L ≤ Cn * (m * N * L) := by
      have : m * L ≤ m * N * L := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ L)]
      calc Cn * m * L = Cn * (m * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hCn
    have h2 : N * L ≤ m * N * L := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ N) (by linarith : (0:ℝ) ≤ L)]
    linarith
  have hZ0 : 0 ≤ lT + N * L := by positivity
  have p1 : (D.host.TT.card : ℝ) * b' * (lT + N * L) ≤ (Cn + 1) * Y := by
    calc (D.host.TT.card : ℝ) * b' * (lT + N * L) ≤ f * b' * ((Cn + 1) * (m * N * L)) := by gcongr
      _ = _ := by rw [hY]; ring
  have p2 : f * (eta + 3 * Sc + m * D.R.t) * (lT + N * L) ≤ 3 * (Cn + 1) * Y := by
    calc f * (eta + 3 * Sc + m * D.R.t) * (lT + N * L) ≤ f * (3 * b') * ((Cn + 1) * (m * N * L)) := by
          gcongr
          linarith
      _ = _ := by rw [hY]; ring
  have p3 : f * N ^ 2 * L ≤ Y := by
    calc f * N ^ 2 * L = f * 1 * N * N * L := by ring
      _ ≤ f * m * N * b' * L := by gcongr
  have q1 : 0 ≤ (D.host.TT.card : ℝ) * b' * (lT + N * L) := by positivity
  have q2 : 0 ≤ f * (eta + 3 * Sc + m * D.R.t) * (lT + N * L) := by positivity
  have q3 : 0 ≤ f * N ^ 2 * L := by positivity
  have r1 := b_coef (le_refl |CP|) q1 p1
  have r2 := b_coef (le_refl |CP|) q2 p2
  have r3 := b_coef (le_refl |CP|) q3 p3
  unfold Prhs
  calc _ = -(∑ t ∈ tops D, aT D u t * lT) + CP * ((D.host.TT.card : ℝ) * b' * (lT + N * L)) +
        CP * (f * (eta + 3 * Sc + m * D.R.t) * (lT + N * L)) + CP * (f * N ^ 2 * L) := by ring
    _ ≤ -(∑ t ∈ tops D, aT D u t * lT) + |CP| * ((Cn + 1) * Y) + |CP| * (3 * (Cn + 1) * Y) + |CP| * Y := by linarith
    _ = _ := by ring
end Formalism.MainNotions.flipTwoThree
