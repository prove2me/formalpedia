-- Prove2me | solution 1 for InfoRelaxTS.Monotone.Supplement.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:07.75716+00:00
-- url     : https://prove2.me/submissions/18042e08-4f3c-4f22-84e4-758898dc71b4

import Mathlib
import Definitions.hex_53.hex_22.Def_InfoRelaxTS_Monotone_Setting
import Definitions.hex_31.hex_30.Def_InfoRelaxTS_Monotone_Supplement_Duality

open InfoRelaxTS
open InfoRelaxTS.Monotone
open InfoRelaxTS.Monotone.Supplement

open MeasureTheory ProbabilityTheory InfoRelaxTS.Monotone

/-- Proposition 3 (mean equivalence), p. 50, (83): if the penalty `z` is dual feasible, then for
every non-anticipating (possibly randomized) policy `π` the expected penalized total reward is
well defined and equals the expected total reward `V(π, T, y)`, which is itself well defined. -/
theorem solution {K : ℕ} {Θ Y : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Y]
    (R : Fin K → Kernel Θ ℝ) [∀ a, IsMarkovKernel (R a)]
    (P : Fin K → Kernel Y Θ) [∀ a, IsMarkovKernel (P a)]
    (U : Fin K → Y → ℝ → Y) (hM : StandingAssumptions R P U)
    (T : ℕ) (y : Fin K → Y) (z : Penalty K Θ) (hz : DualFeasible R P z T y) (π : Policy K) :
    Integrable (fun p => π.totalReward T p.1 p.2) (π.law R P y) ∧
      Integrable (fun p => ∑ t : Fin T,
        (rew (π.path p.1 p.2 T) t p.2 - z t (pre (π.path p.1 p.2 T) t) p.2)) (π.law R P y) ∧
      ∫ p, (∑ t : Fin T,
        (rew (π.path p.1 p.2 T) t p.2 - z t (pre (π.path p.1 p.2 T) t) p.2)) ∂(π.law R P y)
        = V R P π T y := by
          have hrewm : ∀ {n : ℕ} (s : Fin n → Fin K) (t : Fin n),
              Measurable (fun ω : Outcome K Θ => rew s t ω) := by
            intro n s t
            unfold rew
            exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
          have hpath : ∀ n, Measurable (fun p : π.Ξ × Outcome K Θ => π.path p.1 p.2 n) := by
            intro n
            induction n with
            | zero => exact measurable_const' (fun _ _ => Subsingleton.elim _ _)
            | succ n ih =>
              have key : Measurable (fun q : (Fin n → Fin K) × (π.Ξ × Outcome K Θ) =>
                  (Fin.snoc (α := fun _ => Fin K) q.1 (π.act n q.2.1 fun i => rew q.1 i q.2.2) :
                    Fin (n+1) → Fin K)) := by
                apply measurable_from_prod_countable_right
                intro s
                have h1 : Measurable (fun p : π.Ξ × Outcome K Θ => π.act n p.1 fun i => rew s i p.2) :=
                  (π.meas n).comp (measurable_fst.prodMk
                    (measurable_pi_lambda _ fun i => (hrewm s i).comp measurable_snd))
                exact (Measurable.of_discrete (f := fun b : Fin K =>
                  (Fin.snoc (α := fun _ => Fin K) s b : Fin (n+1) → Fin K))).comp h1
              exact key.comp (ih.prodMk measurable_id)
          have hterm : ∀ t : Fin T, Measurable (fun p : π.Ξ × Outcome K Θ =>
              rew (π.path p.1 p.2 T) t p.2) := by
            intro t
            have : Measurable (fun q : (Fin T → Fin K) × (π.Ξ × Outcome K Θ) => rew q.1 t q.2.2) :=
              measurable_from_prod_countable_right (fun s => (hrewm s t).comp measurable_snd)
            exact this.comp ((hpath T).prodMk measurable_id)
          set G : Outcome K Θ → ℝ := fun ω =>
            ∑ a, ∑ k ∈ Finset.range (T+1), |(ω a).2 k| with hG
          have hbound : ∀ (s : Fin T → Fin K) (t : Fin T) (ω : Outcome K Θ), |rew s t ω| ≤ G ω := by
            intro s t ω
            unfold rew
            have hc : count s t (s t) ∈ Finset.range (T+1) := by
              rw [Finset.mem_range]
              unfold count
              exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
            calc |(ω (s t)).2 (count s t (s t))|
                ≤ ∑ k ∈ Finset.range (T+1), |(ω (s t)).2 k| :=
                  Finset.single_le_sum (f := fun k => |(ω (s t)).2 k|) (fun _ _ => abs_nonneg _) hc
              _ ≤ G ω :=
                  Finset.single_le_sum (f := fun a => ∑ k ∈ Finset.range (T+1), |(ω a).2 k|)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          set ν : Fin K → Measure (Θ × (ℕ → ℝ)) := fun a => (P a (y a)).bind fun θ =>
            (Measure.dirac θ).prod (Measure.infinitePi fun _ : ℕ => R a θ) with hν
          have hI : I R P y = Measure.pi ν := rfl
          have hfin : ∀ b, IsFiniteMeasure (ν b) := by
            intro b
            by_cases hf : AEMeasurable (fun θ => (Measure.dirac θ).prod
                (Measure.infinitePi fun _ : ℕ => R b θ)) (P b (y b))
            · have := isProbabilityMeasure_bind hf (Filter.Eventually.of_forall fun θ => inferInstance)
              infer_instance
            · have : ν b = 0 := by
                simp only [hν, Measure.bind, Measure.map_of_not_aemeasurable hf, Measure.join_zero]
              rw [this]; infer_instance
          have hint : ∀ b k, Integrable (fun x : Θ × (ℕ → ℝ) => x.2 k) (ν b) := by
            intro b k
            have hmeas : Measurable (fun x : Θ × (ℕ → ℝ) => x.2 k) :=
              (measurable_pi_apply k).comp measurable_snd
            by_cases hf : AEMeasurable (fun θ => (Measure.dirac θ).prod
                (Measure.infinitePi fun _ : ℕ => R b θ)) (P b (y b))
            · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
              unfold HasFiniteIntegral
              have inner : ∀ θ, ∫⁻ x, ‖x.2 k‖ₑ ∂((Measure.dirac θ).prod
                  (Measure.infinitePi fun _ : ℕ => R b θ)) = ∫⁻ r, ‖r‖ₑ ∂(R b θ) := by
                intro θ
                rw [← lintegral_map (f := fun r : ℝ => ‖r‖ₑ) measurable_enorm hmeas]
                congr 1
                rw [show (fun x : Θ × (ℕ → ℝ) => x.2 k) = (fun x : ℕ → ℝ => x k) ∘ Prod.snd from rfl,
                  ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod,
                  measure_univ, one_smul, Measure.infinitePi_map_eval]
              show ∫⁻ x, ‖x.2 k‖ₑ ∂((P b (y b)).bind fun θ =>
                (Measure.dirac θ).prod (Measure.infinitePi fun _ : ℕ => R b θ)) < ⊤
              rw [Measure.lintegral_bind hf hmeas.enorm.aemeasurable]
              simp_rw [inner]
              rw [← Measure.lintegral_bind (Kernel.measurable (R b)).aemeasurable
                measurable_enorm.aemeasurable]
              exact (hM.integrable b (y b)).2
            · have : ν b = 0 := by
                simp only [hν, Measure.bind, Measure.map_of_not_aemeasurable hf, Measure.join_zero]
              rw [this]; exact integrable_zero_measure
          have hcoord : ∀ a k, Integrable (fun ω : Outcome K Θ => (ω a).2 k) (I R P y) := by
            intro a k
            rw [hI]
            have hmeas : Measurable (fun x : Θ × (ℕ → ℝ) => x.2 k) :=
              (measurable_pi_apply k).comp measurable_snd
            have hmap := Measure.pi_map_eval ν a
            have : Integrable (fun x : Θ × (ℕ → ℝ) => x.2 k)
                (Measure.map (Function.eval a) (Measure.pi ν)) := by
              rw [hmap]
              exact (hint a k).smul_measure (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)
            exact (integrable_map_measure hmeas.aestronglyMeasurable
              (measurable_pi_apply a).aemeasurable).1 this
          have hGI : Integrable G (I R P y) := by
            rw [hG]
            exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ => (hcoord a k).abs
          have : IsFiniteMeasure (I R P y) := by rw [hI]; infer_instance
          have hGL : Integrable (fun p : π.Ξ × Outcome K Θ => (T : ℝ) * G p.2) (π.law R P y) :=
            (hGI.comp_snd π.ρ).const_mul _
          have h1 : Integrable (fun p => π.totalReward T p.1 p.2) (π.law R P y) := by
            refine hGL.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
            · exact (Finset.measurable_sum _ fun t _ => hterm t).aestronglyMeasurable
            · unfold Policy.totalReward
              calc ‖∑ t : Fin T, rew (π.path p.1 p.2 T) t p.2‖
                  ≤ ∑ t : Fin T, ‖rew (π.path p.1 p.2 T) t p.2‖ := norm_sum_le _ _
                _ ≤ ∑ _t : Fin T, G p.2 := Finset.sum_le_sum fun t _ => by
                    rw [Real.norm_eq_abs]; exact hbound _ _ _
                _ = (T : ℝ) * G p.2 := by simp
          obtain ⟨hpi, hp0⟩ := hz π
          have heq : (fun p : π.Ξ × Outcome K Θ => ∑ t : Fin T,
                (rew (π.path p.1 p.2 T) t p.2 - z t (pre (π.path p.1 p.2 T) t) p.2)) =
              fun p => π.totalReward T p.1 p.2 - totalPen z (π.path p.1 p.2 T) p.2 := by
            funext p
            simp [Policy.totalReward, totalPen, Finset.sum_sub_distrib]
          refine ⟨h1, heq ▸ h1.sub hpi, ?_⟩
          rw [heq, integral_sub h1 hpi, hp0, sub_zero]
          rfl
