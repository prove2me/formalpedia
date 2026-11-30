-- Prove2me | solution 1 for PI.SzEatI.W.eta_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:52.604554+00:00
-- url     : https://prove2.me/submissions/e287f4dd-31e5-4a26-845d-b4211be8b5fa

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)
namespace PI.SzEatI.W
theorem _root_.solution (hSz : Formalism.MainNotions.SizesAt L) : L.etaSz ≤ L.sc.b := by
  have h := hSz
  unfold Formalism.MainNotions.SizesAt at h
  have hE := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Formalism.MainNotions.SizeEta at hE
  have h2 := hE.2.1
  have ht : (1 : ℝ) ≤ D.R.t := Nat.one_le_cast.mpr D.R.t_odd.pos
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact Nat.one_le_cast.mpr (by omega)
  have hf : (1 : ℝ) ≤ D.R.f := by
    have h3 := D.R.m_le_f
    have h4 := D.R.two_le_m
    have : 1 ≤ D.R.f := by
      unfold Formalism.BasicNotions.Ranks.f Formalism.BasicNotions.Ranks.n
      omega
    exact Nat.one_le_cast.mpr this
  have hden : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hf)
      (one_le_pow₀ hk)
  have hb : 0 < L.sc.b := Real.exp_pos _
  exact h2.trans (div_le_self hb.le hden)
end PI.SzEatI.W
