-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.orbit_max_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:23.567111+00:00
-- url     : https://prove2.me/submissions/b7b54520-7017-4151-b67f-eb40f1ad91cf

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_48.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_a_bounds
import Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn
import Theorems.hex_7c.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_gam_facts
import Theorems.hex_d1.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_gU_le
import Theorems.hex_99.hex_c2.Thm_Formalism_MainNotions_AuxBlock8_Pf_g_zero_le_gamma_sum
import Theorems.hex_35.hex_50.Thm_Formalism_MainNotions_AuxBlock8_Pf_Pr_nonneg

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
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (a b : HH D → ℤ) (hW : InWin L a b)
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) :
    max (g0 X K a b p j t0) 0 ≤ gam p * ∑ s ∈ topsOn X p t0, al L a s ∧
    max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) ≤
      gam p * ∑ s ∈ topsOn X p t0, al L a s := by
  have hg := (gam_facts p hp).1
  have hsum : 0 ≤ ∑ s ∈ topsOn X p t0, al L a s :=
    Finset.sum_nonneg (fun s hs => (a_bounds P a b hW s (mem_TT_of_topsOn X p t0 s hs)).2.2.2.1)
  have h0 : 0 ≤ gam p * ∑ s ∈ topsOn X p t0, al L a s := mul_nonneg hg hsum
  have hg0 := g_zero_le_gamma_sum P X K hK a b hW p hp j hj t0
  have hgU := gU_le P X K hK a b hW p hp j hj t0
  have hPr := Pr_nonneg P X K hK b p j hj t0
  have hm : max (g0 X K a b p j t0) 0 ≤ gam p * ∑ s ∈ topsOn X p t0, al L a s := max_le hg0 h0
  exact ⟨hm, max_le (by linarith) hm⟩
end Formalism.MainNotions.AuxBlock8.Pf
