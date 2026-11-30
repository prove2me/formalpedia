-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_dl_add_ep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:29.570364+00:00
-- url     : https://prove2.me/submissions/7e080e23-9133-48b3-bf28-a16b421eee77

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts
import Theorems.hex_e0.hex_63.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_dl_le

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
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo) (p : ℕ) (hp : p.Prime)
    (h9 : (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a) :
    ∑ t0 ∈ reps X p, dl X K p t0 + (X.ep p : ℝ) ≤ fl D L.sc C p := by
  have h1 := sum_dl_le X K hK p hp
  obtain ⟨hlg, _, _⟩ := logb_facts L.sc p hp
  have hf0 : (0 : ℝ) ≤ (D.R.f : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hkN : (D.R.k : ℝ) ≤ Nm D := by
    have : D.R.k ≤ D.R.N D.R.m := by unfold Ranks.N; omega
    unfold Nm
    exact_mod_cast this
  have hk2 : (D.R.k : ℝ) ^ 2 ≤ Nm D ^ 2 := pow_le_pow_left₀ hk0 hkN 2
  have h2 : Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a ≤
      Ce * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (mul_nonneg hCe hf0)) hlg
  have h3 : (2 * K.dl1 + Ce) * ((D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a) ≤
      C * ((D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a) :=
    mul_le_mul_of_nonneg_right hN.Cdl1 (mul_nonneg (mul_nonneg hf0 (sq_nonneg _)) hlg)
  have h4 : (4 * K.dl2) * ((D.R.f : ℝ) * Real.logb p L.sc.a ^ 2) ≤
      C * ((D.R.f : ℝ) * Real.logb p L.sc.a ^ 2) :=
    mul_le_mul_of_nonneg_right hN.Cdl2 (mul_nonneg hf0 (sq_nonneg _))
  unfold fl
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
