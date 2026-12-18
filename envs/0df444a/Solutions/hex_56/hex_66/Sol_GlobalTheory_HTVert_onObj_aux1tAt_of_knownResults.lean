-- Prove2me | solution 1 for GlobalTheory.HTVert.onObj_aux1tAt_of_knownResults
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T07:14:29.047571+00:00
-- url     : https://prove2.me/submissions/f9a4a5a3-c35f-40b6-941f-71ccd3990534

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwoStatement
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifferenceStatement
import Definitions.hex_83.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilled
import Theorems.hex_c3.hex_9d.Thm_GlobalTheory_HTVert_tagDR_sub_tagHT
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_d8.hex_55.Thm_GlobalTheory_T_arithmetic_mixed_volume_kills_difference
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_T_arithmetic_mixed_volume_parameter_max_two
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
namespace GlobalTheory.HTVert
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ _ _ _ => DeRhamHodgeTateDifferenceKilledAt O.Y := by
  intro h2 hH D O hO _ A T H h Sx R p hp τ k hk Q
  obtain ⟨c, hc⟩ := GlobalTheory.HTVert.tagDR_sub_tagHT D.what₂.Tau O.Y.N Q
  rw [hc, GlobalTheory.T.arithmetic_mixed_volume_parameter_max_two D O hO, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun y _ => GlobalTheory.T.arithmetic_mixed_volume_kills_difference h2 hH D O hO Sx _ (le_max_right _ _) p hp τ k hk y (c y)
end GlobalTheory.HTVert
