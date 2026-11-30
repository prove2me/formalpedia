-- Prove2me | solution 1 for RGGThreshold.rb_er_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:16.080444+00:00
-- url     : https://prove2.me/submissions/44820a99-b086-4e59-8794-8d9ea63fc227

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory
open scoped Classical

lemma RBA_erWeight_sum (n : ℕ) (p : ℝ) :
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H = 1 := by
  set s := RGGDetect.edgeSlots n
  have key : ∀ H : SimpleGraph (Fin n), RGGDetect.erWeight p H =
      (∏ e ∈ H.edgeFinset, p) * ∏ e ∈ s \ H.edgeFinset, (1 - p) := by
    intro H
    unfold RGGDetect.erWeight
    rw [Finset.prod_ite]
    congr 2
    · ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, s, RGGDetect.edgeSlots,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨H.not_isDiag_of_mem_edgeSet h, h⟩
    · ext e
      simp [s, RGGDetect.edgeSlots]
  have hprod : ∏ e ∈ s, (p + (1 - p)) = 1 := by simp
  rw [Finset.prod_add] at hprod
  rw [← hprod]
  simp_rw [key]
  refine Finset.sum_nbij' (fun H => H.edgeFinset) (fun t => SimpleGraph.fromEdgeSet (t : Set _))
    ?_ ?_ ?_ ?_ ?_
  · intro H _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro e he
    simp only [s, RGGDetect.edgeSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.not_isDiag_of_mem_edgeSet (by simpa using he)
  · intro t _; simp
  · intro H _
    simp
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_powerset] at ht
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
      Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := ht h
      simpa [s, RGGDetect.edgeSlots] using this
  · intro H _; rfl

theorem solution (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ H : SimpleGraph (Fin n), 0 ≤ RGGDetect.erWeight p H) ∧
    (∀ H : SimpleGraph (Fin n), (RGGDetect.erLaw n p).real {H} = RGGDetect.erWeight p H) ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H = 1 := by
  have hnn : ∀ H : SimpleGraph (Fin n), 0 ≤ RGGDetect.erWeight p H := by
    intro H
    unfold RGGDetect.erWeight
    apply Finset.prod_nonneg
    intro e _
    split_ifs <;> linarith
  refine ⟨hnn, ?_, RBA_erWeight_sum n p⟩
  intro H
  unfold RGGDetect.erLaw
  rw [measureReal_def, Measure.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single H]
  · simp [ENNReal.toReal_ofReal (hnn H)]
  · intro G _ hG
    simp [Measure.dirac_apply, hG]
  · simp
