-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.dfc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:48.871661+00:00
-- url     : https://prove2.me/submissions/a752a781-09c0-4f33-8e3e-c0df1154fc4d

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Theorems.hex_ac.hex_ce.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lifts_card
import Theorems.hex_60.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_TTP_subset
import Theorems.hex_72.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_ask_bounds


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (C bo : ℝ) {a b : HH D → ℤ} (h : InWin L a b) (hG : GainBoundAt X K C bo a b)
    (p : ℕ) (hp : p.Prime) (hc0 : IsResidueClassZero D p) (hpX : (p : ℝ) ≤ L.sc.X'' D.R.n) (hlo : 0 ≤ lo K L C bo p) :
    Dfc X K a b p ≤ (D.R.m : ℝ) * (((D.host.TT \ TTP X K a b p).card : ℝ) * (3 * L.sc.a / p)) +
      (D.R.m : ℝ) * ((D.host.TT.card : ℝ) * lo K L C bo p) + (D.R.m : ℝ) * fl D L.sc C p + ioP X K a b p := by
  classical
  have g := (hG p hp (Or.inl hc0) hpX).2
  have hsub := TTP_subset X K a b p
  have hj : ∀ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s ≤
      ∑ s ∈ TTP X K a b p, (askG X a b p j s - lo K L C bo p) +
        (((D.host.TT \ TTP X K a b p).card : ℝ) * (3 * L.sc.a / p) + (D.host.TT.card : ℝ) * lo K L C bo p) := by
    intro j hjl
    rw [← Finset.sum_sdiff hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ s ∈ D.host.TT \ TTP X K a b p, askG X a b p j s ≤
        ((D.host.TT \ TTP X K a b p).card : ℝ) * (3 * L.sc.a / p) := by
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro s hs
      exact (ask_bounds P X h p hp j hjl s (Finset.mem_sdiff.1 hs).1).2
    have h2 : ((TTP X K a b p).card : ℝ) * lo K L C bo p ≤ (D.host.TT.card : ℝ) * lo K L C bo p := by
      apply mul_le_mul_of_nonneg_right _ hlo
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hs := Finset.sum_le_sum hj
  rw [Finset.sum_add_distrib, Finset.sum_const, lifts_card, nsmul_eq_mul] at hs
  unfold Dfc
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
