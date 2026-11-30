-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:25:19.444132+00:00
-- url     : https://prove2.me/submissions/930c7846-a82e-42c8-aacd-355cc842eb60

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Theorems.hex_2c.hex_7d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_constantCoeff_mem
import Theorems.hex_82.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_poly_of_degree
import Theorems.hex_79.hex_dc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_sum_split
import Theorems.hex_9d.hex_10.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_constantCoeff_cf
import Theorems.hex_41.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_shift_cf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧} (hg : g.map (IsLocalRing.residue O) ≠ 0)
include hg
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
theorem _root_.solution (hD : 1 ≤ wd g) (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : h X = g) (f : O⟦X⟧) :
    ∃ c : Fin (wd g) → O⟦X⟧, f = ∑ i : Fin (wd g), X ^ (i : ℕ) * h (c i) := by
  have hg0 := constantCoeff_mem hD
  let E : O⟦X⟧ → O⟦X⟧ := fun f => f - ∑ i : Fin (wd g), X ^ (i : ℕ) * h (cf g f i)
  have hE : ∀ f, E f = g * E (f /ʷ g) := by
    intro f
    have hs := sum_split h hX (fun i : Fin (wd g) => cf g f i)
    simp only [constantCoeff_cf, shift_cf] at hs
    rw [poly_of_degree (D := wd g) (degree_weierstrassMod_lt f g)] at hs
    have hf := eq_mul_weierstrassDiv_add_weierstrassMod f hg
    simp only [E]
    rw [hs]
    linear_combination hf
  have hmem : ∀ N f, E f ∈ Ideal.span {g ^ N} := by
    intro N
    induction N with
    | zero => intro f; simp
    | succ N ih =>
      intro f
      rw [hE, Ideal.mem_span_singleton, pow_succ']
      exact mul_dvd_mul_left g (Ideal.mem_span_singleton.mp (ih _))
  have h0 : E f = 0 := eq_zero_of_forall_mem_coeffFiltration fun N =>
    (Ideal.span_singleton_le_iff_mem _).mpr (pow_mem_coeffFiltration hg0 N) (hmem N f)
  exact ⟨fun i => cf g f i, sub_eq_zero.mp h0⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
