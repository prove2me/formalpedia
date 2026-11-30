-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.base_term_le_top_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:59.51061+00:00
-- url     : https://prove2.me/submissions/8e89f8fb-587a-4a31-b678-6c93b722891c

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution (L : product_zeroth_first_parts.Loc) (s : ZMod L.d) : L.baseTerm s ≤ L.topTerm s := by
  unfold product_zeroth_first_parts.Loc.baseTerm product_zeroth_first_parts.Loc.topTerm product_zeroth_first_parts.Loc.A
  have hl : (1 : ℝ) < L.l := by exact_mod_cast (Fact.out : Nat.Prime L.l).one_lt
  have hpos : ∀ e : ℕ, (0 : ℝ) < (L.l : ℝ) ^ e := fun e => pow_pos (by linarith) e
  have hc : ∀ x : ZMod L.d, (0 : ℝ) ≤ (L.cap x : ℝ) := fun x => Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ ((L.nu s).rowLen 1 : ℝ) := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ ((L.nu s).rowLen 0 : ℝ) := Nat.cast_nonneg _
  have hq : ∀ e : ℕ, 0 ≤ ((L.nu s).rowLen 0 : ℝ) / (L.l : ℝ) ^ e := fun e => div_nonneg hA0 (hpos e).le
  have hsub : ∀ e : ℕ, (((L.nu s).rowLen 0 : ℝ) - ((L.nu s).rowLen 1 : ℝ)) / (L.l : ℝ) ^ e ≤
      ((L.nu s).rowLen 0 : ℝ) / (L.l : ℝ) ^ e := fun e => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (hpos e).le)
  have hdiv : ∀ e : ℕ, ((L.nu s).rowLen 0 : ℝ) / (L.l : ℝ) ^ e =
      ((L.nu s).rowLen 0 : ℝ) * (1 / (L.l : ℝ)) ^ e := fun e => by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeo : Summable (fun e : ℕ => ((L.nu s).rowLen 0 : ℝ) * (1 / (L.l : ℝ)) ^ e) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 hl)).mul_left _
  refine Summable.tsum_le_tsum (fun e => ?_) (Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) hgeo)
    (Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_) hgeo)
  · by_cases h1 : Odd e ∧ (e : ℕ∞) ≠ L.dTop s
    · rw [if_pos h1]
      by_cases h2 : Odd e ∧ (e : ℕ∞) < L.dTop s
      · rw [if_pos h2]
        exact max_le_max (sub_le_sub_right (hsub e) _) le_rfl
      · rw [if_neg h2]
        by_cases h3 : Odd e ∧ L.dTop s < (e : ℕ∞)
        · rw [if_pos h3]
          have := hc (s + (e : ZMod L.d))
          have := hsub e
          exact max_le (by linarith) (hq e)
        · exfalso
          rcases lt_trichotomy (e : ℕ∞) (L.dTop s) with h | h | h
          · exact h2 ⟨h1.1, h⟩
          · exact h1.2 h
          · exact h3 ⟨h1.1, h⟩
    · rw [if_neg h1]
      split_ifs
      · exact le_max_right _ _
      · exact hq e
      · exact le_rfl
  · split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  · rw [← hdiv]
    split_ifs
    · have := hc (s + (e : ZMod L.d))
      have := hsub e
      exact max_le (by linarith) (hq e)
    · exact hq e
  · split_ifs
    · exact le_max_right _ _
    · exact hq e
    · exact le_rfl
  · rw [← hdiv]
    split_ifs
    · have := hc (s + (e : ZMod L.d))
      exact max_le (by linarith) (hq e)
    · exact le_rfl
    · exact hq e
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
