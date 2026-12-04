-- Prove2me | solution 1 for Formalism.L2.Rows.kaSmallOf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:21:50.94303+00:00
-- url     : https://prove2.me/submissions/bb0cb37f-6e0b-4e20-9b82-714e9c71340e

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_f2.hex_53.Thm_Formalism_L2_Rows_getQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
namespace Formalism.L2.Rows
theorem _root_.solution (D : D7) (j : ℕ) (τ : D.what₂.Tau) (c₀ : ℕ) : ∃ z : ℤ, kaSmallOf D j τ c₀ = z := by
  obtain ⟨bb, hbb⟩ := getQ_int _ (D.hc τ).b_int (j + c₀)
  obtain ⟨ee, hee⟩ := getQ_int _ (D.hc τ).e_int (j - 1)
  obtain ⟨s, hs⟩ := D.R.t_odd
  have qt : (D.R.t : ℚ) = 2 * s + 1 := by exact_mod_cast hs
  refine ⟨-(bb - ee - ((s : ℤ) + 1 + c₀)), ?_⟩
  unfold kaSmallOf aMinusAt
  push_cast
  linear_combination (-1 : ℚ) * hbb + hee + (1/2 : ℚ) * qt
end Formalism.L2.Rows
