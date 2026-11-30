-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.a_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:09.168905+00:00
-- url     : https://prove2.me/submissions/5a6d6041-6702-4069-bbe5-d5ab803c3359

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (P : ParameterChoice' D L) (a b : HH D → ℤ) (hW : InWin L a b) (s : HH D) (hs : s ∈ D.host.TT) :
    L.sc.a ≤ (a s : ℝ) ∧ (a s : ℝ) ≤ 6 / 5 * L.sc.a ∧ 2 * cG L ≤ (a s : ℝ) ∧ 0 ≤ al L a s ∧
      al L a s ≤ 6 / 5 * L.sc.a := by
  obtain ⟨hk5, -, hSc, -, h5Sc, hwb, hbb, h2b⟩ := basics P
  obtain ⟨h1, h2, -⟩ := hW s hs
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hxA : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx1.le (by unfold Scale.A; norm_num)
  have hden : 5 ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by nlinarith
  have hapos : 0 < L.sc.a := by linarith
  have hfrac : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a / 5 :=
    div_le_div_of_nonneg_left hapos.le (by norm_num) hden
  have hcG : 2 * cG L ≤ L.sc.a := by unfold cG; linarith
  have hcG0 : 0 ≤ cG L := by unfold cG; linarith
  unfold al
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith⟩
end Formalism.MainNotions.AuxBlock8.Pf
