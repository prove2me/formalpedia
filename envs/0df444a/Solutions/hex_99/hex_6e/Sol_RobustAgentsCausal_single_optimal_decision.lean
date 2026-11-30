-- Prove2me | solution 1 for RobustAgentsCausal.single_optimal_decision
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:08:55.307908+00:00
-- url     : https://prove2.me/submissions/3cf9b9a2-0372-4734-bda4-a150023debab

import Mathlib
import Definitions.hex_bf.hex_9f.Def_RobustAgentsCausal_Basic

open MeasureTheory

namespace RobustAgentsCausal

theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (pa : ι → Finset ι) (hpa : IsAcyclic pa) (paD paU : Finset ι) (f : LocalInt k) :
    ∀ᵐ θ : CPDParam k pa × UParam k A paU, ValidParam pa θ.1 →
      ∀ c₀ : Cfg k, 0 < ctxProb (localJoint (cpdOf pa θ.1) f) paD c₀ →
        ∃! d : A, ∀ d' : A,
          ctxUtil (localJoint (cpdOf pa θ.1) f) (utilOf paU θ.2) paD c₀ d' ≤
            ctxUtil (localJoint (cpdOf pa θ.1) f) (utilOf paU θ.2) paD c₀ d := by
  classical
  let μ := fun (p : CPDParam k pa) => localJoint (cpdOf pa p) f
  let V := fun (p : CPDParam k pa) (u : UParam k A paU) (c : Cfg k) (d : A) =>
    ctxUtil (μ p) (utilOf paU u) paD c d
  have cp (i : ι) (x : Cfg k) (v : Fin (k i)) : Continuous
      (fun θ : CPDParam k pa × UParam k A paU => cpdOf pa θ.1 i x v) := by
    unfold cpdOf
    split_ifs <;> fun_prop
  have pair (c : Cfg k) (d e : A) (hne : d ≠ e) :
      ∀ᵐ θ : CPDParam k pa × UParam k A paU,
        0 < ctxProb (μ θ.1) paD c → V θ.1 θ.2 c d ≠ V θ.1 θ.2 c e := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · apply Filter.Eventually.of_forall
      intro p
      by_cases h : 0 < ctxProb (μ p) paD c
      · let L : UParam k A paU →ₗ[ℝ] ℝ :=
          { toFun := fun u => V p u c d - V p u c e
            map_add' := by
              intro x y
              simp [V, ctxUtil, utilOf, mul_add, Finset.sum_add_distrib]
              <;> ring
            map_smul' := by
              intro r x
              simp [V, ctxUtil, utilOf, mul_left_comm, ← Finset.mul_sum, mul_sub, smul_eq_mul] }
        have proper : LinearMap.ker L ≠ ⊤ := by
          intro ht
          let u : UParam k A paU := fun a _ => if a = d then 1 else 0
          have hu : u ∈ LinearMap.ker L := ht.symm ▸ Submodule.mem_top
          change V p u c d - V p u c e = 0 at hu
          simp [V, u, ctxUtil, utilOf, hne.symm] at hu
          exact h.ne' hu
        have hz := Measure.addHaar_submodule volume (LinearMap.ker L) proper
        have ha : ∀ᵐ u ∂volume, u ∉ LinearMap.ker L := by
          rw [ae_iff]
          convert hz using 2
          ext x
          simp
        filter_upwards [ha] with u hu
        exact fun _ he => hu (show L u = 0 from sub_eq_zero.mpr he)
      · exact Filter.Eventually.of_forall fun _ hp => (h hp).elim
    · change MeasurableSet {θ : CPDParam k pa × UParam k A paU |
          0 < ctxProb (μ θ.1) paD c → V θ.1 θ.2 c d ≠ V θ.1 θ.2 c e}
      simp only [imp_iff_not_or]
      apply MeasurableSet.union
      · apply MeasurableSet.compl
        apply (isOpen_lt (f := fun _ : CPDParam k pa × UParam k A paU => (0 : ℝ)) (g := fun θ => ctxProb (μ θ.1) paD c) continuous_const _).measurableSet
        unfold ctxProb μ localJoint localCPD
        fun_prop (disch := aesop)
      · apply MeasurableSet.compl
        apply (isClosed_eq (f := fun θ : CPDParam k pa × UParam k A paU => V θ.1 θ.2 c d) (g := fun θ => V θ.1 θ.2 c e) _ _).measurableSet <;> unfold V ctxUtil μ utilOf localJoint localCPD <;> fun_prop (disch := aesop)
  have hall : ∀ᵐ θ : CPDParam k pa × UParam k A paU, ∀ c d e, d ≠ e →
      0 < ctxProb (μ θ.1) paD c → V θ.1 θ.2 c d ≠ V θ.1 θ.2 c e := by
    simp only [ae_all_iff]
    intro c d e
    by_cases h : d = e
    · simp [h]
    · simpa [h] using pair c d e h
  filter_upwards [hall] with θ H
  intro _ c hc
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (V θ.1 θ.2 c) Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ _), fun b hb => by
    by_contra hn
    exact H c b a hn hc (le_antisymm (ha b (Finset.mem_univ _)) (hb a))⟩

end RobustAgentsCausal
