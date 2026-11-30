-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.basics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:27.817057+00:00
-- url     : https://prove2.me/submissions/51e6fee8-d0a5-4f78-9f34-d75a01c72426

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nm_le_Sc
import Theorems.hex_7b.hex_5e.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586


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
theorem _root_.solution (P : ParameterChoice' D L) :
    (5 : ℝ) ≤ D.R.k ∧ Nm D ≤ L.Sc ∧ 100 ≤ L.Sc ∧ 500 ≤ L.sc.w'' D.R.n ∧ 5 * L.Sc ≤ L.sc.w'' D.R.n ∧
    L.sc.w'' D.R.n ≤ L.sc.b' / L.sc.x ∧ L.sc.b' / L.sc.x ≤ L.sc.b' ∧ 2 * L.sc.b' ≤ L.sc.a := by
  obtain ⟨hk, hN, hSc⟩ := Nm_le_Sc P
  have hn : 1 ≤ D.R.n := D.R.ord_pos
  obtain ⟨hw1, hw2⟩ := w''_le L.sc D.R.n hn
  have hkS := P.kS_le
  have hkSc : 5 * L.Sc ≤ (D.R.k : ℝ) * L.Sc := mul_le_mul_of_nonneg_right hk (by linarith)
  exact ⟨hk, hN, hSc, by linarith, by linarith, hw1, hw2, two_b'_le_a L.sc⟩
end Formalism.MainNotions.AuxBlock8.Pf
