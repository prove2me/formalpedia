-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:03.311913+00:00
-- url     : https://prove2.me/submissions/537c7bc7-1a35-459a-867a-67927d0390f5

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_d0.hex_ce.Thm_Formalism_MainNotions_V_Pf_V2_Calc_length_ne_top_of_pow
import Theorems.hex_50.hex_67.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_finite_gr
import Theorems.hex_f6.hex_4f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_eventually_gr_le
import Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_V_Pf_V2_Calc_HidaSetting_iSup_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleFin := by
  intro k X F hF
  refine ⟨fun m => hF.finite_gr X.std X.iSup_eq_top m, ?_⟩
  rintro ⟨N, hN⟩
  have hN' : ((maximalIdeal X.B).map (algebraMap X.B X.R) * Irr X.𝒜) ^ N ≤ F.Ann := by
    refine hN.trans ?_
    simp [secs]
  have := X.std.noeth
  filter_upwards [hF.eventually_gr_le X.std X.iSup_eq_top N] with m hm
  have := hF.finite_gr X.std X.iSup_eq_top m
  apply length_ne_top_of_pow N
  rintro b hb ⟨y, hy⟩
  apply Subtype.ext
  show b • y = 0
  refine Submodule.smul_induction_on (hm y hy) ?_ ?_
  · intro a ha z _
    have h1 : algebraMap X.B X.R b * a ∈ F.Ann := by
      apply hN'
      rw [mul_pow, ← Ideal.map_pow]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb) ha
    have h2 := Module.mem_annihilator.1 h1 z
    rwa [mul_smul, algebraMap_smul] at h2
  · intro x y hx hy
    rw [smul_add, hx, hy, add_zero]
end Formalism.MainNotions.V.Pf.V2.Calc
