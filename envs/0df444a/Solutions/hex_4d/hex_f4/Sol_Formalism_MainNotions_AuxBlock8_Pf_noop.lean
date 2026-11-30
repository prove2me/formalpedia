-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.noop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:30:11.680458+00:00
-- url     : https://prove2.me/submissions/80e4ea7d-e487-435b-ba9b-025bbb96fbee

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn
import Theorems.hex_72.hex_57.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_reps
import Theorems.hex_54.hex_2e.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_dl_add_ep_le
import Theorems.hex_cd.hex_9b.Thm_Formalism_MainNotions_AuxBlock8_Pf_lo_ge_cp
import Theorems.hex_68.hex_54.Thm_Formalism_MainNotions_AuxBlock8_Pf_g_zero_ge_ask_sum
import Theorems.hex_5c.hex_1a.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_lifts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo) (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime)
    (h9 : (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a)
    (hEx : ∀ j ∈ SizeData₂.lifts D, ∀ s ∈ D.host.TT, ∀ e, Excl D p s e →
      (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e)) :
    (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, (askP X a b p j s - lo K L C bo p)) - (D.R.m : ℝ) * fl D L.sc C p ≤
      ∑ j ∈ SizeData₂.lifts D, ∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0 := by
  have hfl : ∀ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, (askP X a b p j s - lo K L C bo p) ≤
      (∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0) + fl D L.sc C p := by
    intro j hj
    have hlo := lo_ge_cp P K hK Ce C bo hN p hp
    have hdl := sum_dl_add_ep_le X K hK Ce C bo hCe hN p hp h9
    have hep : (0 : ℝ) ≤ (X.ep p : ℝ) := by positivity
    rw [← sum_reps X p]
    have hper : ∀ t0 ∈ reps X p, ∑ s ∈ topsOn X p t0, (askP X a b p j s - lo K L C bo p) ≤
        max (g0 X K a b p j t0) 0 + dl X K p t0 := by
      intro t0 _
      have hg := g_zero_ge_ask_sum P X K a b hW p hp j hj t0
        (fun s hs e hx => hEx j hj s (mem_TT_of_topsOn X p t0 s hs) e hx)
      have hmono : ∑ s ∈ topsOn X p t0, (askP X a b p j s - lo K L C bo p) ≤
          ∑ s ∈ topsOn X p t0, (askP X a b p j s - 3 * cG L * Real.logb p (2 * L.sc.a)) :=
        Finset.sum_le_sum (fun s _ => by linarith)
      have hmx := le_max_left (g0 X K a b p j t0) 0
      linarith
    calc ∑ t0 ∈ reps X p, ∑ s ∈ topsOn X p t0, (askP X a b p j s - lo K L C bo p)
        ≤ ∑ t0 ∈ reps X p, (max (g0 X K a b p j t0) 0 + dl X K p t0) := Finset.sum_le_sum hper
      _ = (∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0) + ∑ t0 ∈ reps X p, dl X K p t0 :=
          Finset.sum_add_distrib
      _ ≤ (∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0) + fl D L.sc C p := by linarith
  have htot := Finset.sum_le_sum hfl
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_lifts D] at htot
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
