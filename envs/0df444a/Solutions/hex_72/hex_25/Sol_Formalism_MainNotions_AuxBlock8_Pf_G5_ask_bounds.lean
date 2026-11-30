-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.ask_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:11.230573+00:00
-- url     : https://prove2.me/submissions/a09c7822-ab6a-44dc-a838-1d3b912f0bc6

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_fd.hex_55.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fillG_ge
import Theorems.hex_c9.hex_84.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_summable_and_tsum_le_two_mul_div_of_le_div_pow
import Theorems.hex_5a.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thW_bounds
import Theorems.hex_6a.hex_ca.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_inWin_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
private lemma scale_a_pos' (s : Scale) : 0 < s.a := by
  unfold Scale.a Scale.b
  exact mul_pos (by linarith [s.one_lt_alt]) (Real.exp_pos _)
end Formalism.MainNotions.AuxBlock8.Pf.G5
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) {a b : HH D → ℤ} (h : InWin L a b) (p : ℕ) (hp : p.Prime) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) (s : HH D)
    (hs : s ∈ D.host.TT) : 0 ≤ askG X a b p j s ∧ askG X a b p j s ≤ 3 * L.sc.a / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨hS100, hS5⟩ := Sc_facts P
  have hbT : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ) := fun t ht => (h t ht).2.2
  have hfG : ∀ z, 0 ≤ fillG X b j z := fun z => by
    have := fillG_ge P X b hbT j hj z
    linarith
  have hapos := scale_a_pos' L.sc
  have has0 : 0 ≤ (a s : ℝ) := by linarith [(h s hs).1]
  have hn0 : ¬ Odd (0 : ℕ) := by
    rintro ⟨m, hm⟩
    omega
  have h0 : ∀ e : ℕ, 0 ≤ (if Odd e then max 0 ((a s : ℝ) / (p : ℝ) ^ e -
      fillG X b j (partner D p s e)) else 0) := by
    intro e
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hz : (if Odd 0 then max 0 ((a s : ℝ) / (p : ℝ) ^ 0 -
      fillG X b j (partner D p s 0)) else 0) = 0 := if_neg hn0
  have h1 : ∀ e : ℕ, (if Odd e then max 0 ((a s : ℝ) / (p : ℝ) ^ e -
      fillG X b j (partner D p s e)) else 0) ≤ (a s : ℝ) / (p : ℝ) ^ e := by
    intro e
    split_ifs
    · exact max_le (div_nonneg has0 (by positivity)) (by linarith [hfG (partner D p s e)])
    · exact div_nonneg has0 (by positivity)
  obtain ⟨_, hle⟩ := summable_and_tsum_le_two_mul_div_of_le_div_pow (p : ℝ) (a s : ℝ) hp2 _ h0 hz h1
  have hθ := thW_bounds D L.sc
  have haw := inWin_le h hs
  refine ⟨tsum_nonneg h0, ?_⟩
  have h6 : 2 * (a s : ℝ) ≤ 3 * L.sc.a := by
    nlinarith [mul_le_mul_of_nonneg_left hθ.2 hapos.le]
  calc askG X a b p j s ≤ 2 * (a s : ℝ) / p := hle
    _ ≤ 3 * L.sc.a / p := by
      apply div_le_div_of_nonneg_right h6
      positivity
end Formalism.MainNotions.AuxBlock8.Pf.G5
