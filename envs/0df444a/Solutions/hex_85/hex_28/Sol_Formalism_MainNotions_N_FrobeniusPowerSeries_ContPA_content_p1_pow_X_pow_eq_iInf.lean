-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.content_p1_pow_X_pow_eq_iInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:43.59784+00:00
-- url     : https://prove2.me/submissions/4b1fabcf-ca83-48c4-ac76-c104369b5978

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_39.hex_5f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_isDist_p1_wdeg
import Theorems.hex_c1.hex_77.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_X_pow_expand
import Theorems.hex_df.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_addVal_coef
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_coef_ne_zero
import Theorems.hex_34.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (a y : ℕ) (hy : 1 ≤ y) :
    cont ϖ (p1 ^ y) ((X : O⟦X⟧) ^ (l * a)) =
      ⨅ i ∈ Finset.range (min a (y - 1) + 1),
        (((IsDiscreteValuationRing.addVal O (l : O)).toNat * (a - i + padicValNat l (a.choose i)) : ℕ) : ℕ∞) := by
  obtain ⟨hX, hD⟩ := isDist_p1_wdeg hl hu hp
  have hD' : 1 ≤ wdeg p1 := by rw [hD]; exact hlp.out.one_lt.le
  have key := Mprime_cont hϖ hX hD' (Finset.range (a + 1))
    (fun i => (↑(hu.unit⁻¹) : O⟦X⟧) ^ a * (-e) ^ (a - i))
    (fun i _ => ((hu.unit⁻¹).isUnit.pow _).mul (he.neg.pow _))
    (fun i => (a.choose i : O) * (l : O) ^ (a - i))
    (fun i hi => coef_ne_zero hl hl0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) y
  rw [X_pow_expand hu hp a, key]
  have hset : (Finset.range (a + 1)).filter (· < y) = Finset.range (min a (y - 1) + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hset]
  refine iInf_congr (fun i => iInf_congr (fun hi => ?_))
  have hi' : i ≤ a := by simp only [Finset.mem_range] at hi; omega
  exact addVal_coef hl hl0 hi'
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
