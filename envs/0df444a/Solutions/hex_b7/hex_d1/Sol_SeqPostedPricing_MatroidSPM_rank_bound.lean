-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:54.066375+00:00
-- url     : https://prove2.me/submissions/d0e4cbc6-a225-41bc-a6d6-74abd77abd02

import Definitions.hex_94.hex_a6.Def_SeqPostedPricing_MatroidSPM_Mechanism
import Definitions.hex_ba.hex_90.Def_SeqPostedPricing_MatroidSPM_allocProb
import Definitions.hex_23.hex_88.Def_SeqPostedPricing_MatroidSPM_rank

set_option autoImplicit false

open MeasureTheory Set
open scoped Classical

/-- The indicator-sum integral helper follows B170C.card_inter_integral in the accepted proof of SeqPostedPricing.MatroidSPM.theorem_5_matroid_spm, submission d49e81f6-51cf-4283-abf8-123df168c5ee. -/
private lemma scout_card_inter_integral {n : ℕ} (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P]
    (X : (Fin n → ℝ) → Finset (Fin n)) (hX : ∀ j, MeasurableSet {v | j ∈ X v})
    (s : Finset (Fin n)) :
    Integrable (fun v => ((X v ∩ s).card : ℝ)) P ∧
    ∫ v, ((X v ∩ s).card : ℝ) ∂P = ∑ j ∈ s, (P {v | j ∈ X v}).toReal := by
  classical
  have hf : (fun v => ((X v ∩ s).card : ℝ))
      = fun v => ∑ j ∈ s, ({v | j ∈ X v}.indicator (1 : (Fin n → ℝ) → ℝ) v) := by
    funext v
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hi : ∀ j, Integrable ({v | j ∈ X v}.indicator (1 : (Fin n → ℝ) → ℝ)) P :=
    fun j => (integrable_const (1 : ℝ)).indicator (hX j)
  refine ⟨?_, ?_⟩
  · rw [hf]; exact integrable_finset_sum _ (fun j _ => hi j)
  · rw [hf, integral_finset_sum _ (fun j _ => hi j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_one (hX j), measureReal_def]



open SeqPostedPricing.MatroidSPM

theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop)
    (hdown : ∀ A B : Finset (Fin n), Feas A → B ⊆ A → Feas B)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (M : Mechanism n) (hfeas : ∀ v, Feas (M.alloc v))
    (hmeas : ∀ i, MeasurableSet {v : Fin n → ℝ | i ∈ M.alloc v}) (S : Finset (Fin n)) :
    ∑ i ∈ S, allocProb μ M i ≤ (rank Feas S : ℝ) := by
  classical
  have hi := scout_card_inter_integral (Measure.pi μ) M.alloc hmeas S
  have hb : ∀ v : Fin n → ℝ, ((M.alloc v ∩ S).card : ℝ) ≤ (rank Feas S : ℝ) := by
    intro v
    have hf : Feas (M.alloc v ∩ S) := hdown _ _ (hfeas v) Finset.inter_subset_left
    have hn : (M.alloc v ∩ S).card ≤ rank Feas S := by
      unfold rank
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hf⟩)
    exact_mod_cast hn
  change ∑ i ∈ S, (Measure.pi μ {v | i ∈ M.alloc v}).toReal ≤ (rank Feas S : ℝ)
  rw [← hi.2]
  calc
    ∫ v, ((M.alloc v ∩ S).card : ℝ) ∂Measure.pi μ
        ≤ ∫ _, (rank Feas S : ℝ) ∂Measure.pi μ :=
          integral_mono hi.1 (integrable_const _) hb
    _ = (rank Feas S : ℝ) := by simp
