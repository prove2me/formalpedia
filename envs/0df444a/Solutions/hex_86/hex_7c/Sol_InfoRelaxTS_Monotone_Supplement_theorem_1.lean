-- Prove2me | solution 1 for InfoRelaxTS.Monotone.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:22.54387+00:00
-- url     : https://prove2.me/submissions/8453d589-7fa0-4648-8c61-a21ee0088d65

import Mathlib
import Definitions.hex_53.hex_22.Def_InfoRelaxTS_Monotone_Setting
import Definitions.hex_31.hex_30.Def_InfoRelaxTS_Monotone_Supplement_Duality

open InfoRelaxTS
open InfoRelaxTS.Monotone
open InfoRelaxTS.Monotone.Supplement

open MeasureTheory ProbabilityTheory InfoRelaxTS.Monotone

/-- Theorem 1 (weak duality and strong duality), p. 11, (20)–(22), for the general Bayesian bandit
of §2.1 and every horizon `T` and prior `y`:
1. (weak duality, (20)) for every dual feasible penalty `z` the inner maximum is integrable (so
   `W^z(T, y)` is a genuine expectation), `W^z(T, y) ≥ V(π, T, y)` for every non-anticipating
   policy `π`, and `W^z(T, y) ≥ V*(T, y)`;
2. the ideal penalty `z^ideal` of (22) is dual feasible;
3. (strong duality, (21)) `W^ideal(T, y) = V*(T, y)`;
4. `V*(T, y)`, defined by the Bellman equations (15)–(16), is the least upper bound of
   `V(π, T, y)` over `π ∈ Π_𝔽` (17), so (20)–(21) hold for `V*` read as the optimal value. -/
theorem solution {K : ℕ} [NeZero K] {Θ Y : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace Y]
    (R : Fin K → Kernel Θ ℝ) [∀ a, IsMarkovKernel (R a)]
    (P : Fin K → Kernel Y Θ) [∀ a, IsMarkovKernel (P a)]
    (U : Fin K → Y → ℝ → Y) (hM : StandingAssumptions R P U)
    (T : ℕ) (y : Fin K → Y) :
    (∀ z : Penalty K Θ, DualFeasible R P z T y →
        Integrable (innerVal z T) (I R P y) ∧
          (∀ π : Policy K, V R P π T y ≤ W R P z T y) ∧ Vstar R P U T y ≤ W R P z T y) ∧
      DualFeasible R P (zIdeal R P U T y) T y ∧
      W R P (zIdeal R P U T y) T y = Vstar R P U T y ∧
      IsLUB (Set.range fun π : Policy K => V R P π T y) (Vstar R P U T y) := by
        set_option maxHeartbeats 1500000 in
          exact (by
            classical
            have hseq (a : Fin K) : Measurable (fun θ : Θ =>
                Measure.infinitePi (fun _ : ℕ => R a θ)) := by
              apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
                generateFrom_squareCylinders.symm
                (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
              rintro s ⟨J, A, hA, rfl⟩
              simp only [Set.mem_univ_pi, Set.mem_setOf_eq] at hA
              simp_rw [Measure.infinitePi_pi _ (fun i _ => hA i)]
              exact Finset.measurable_fun_prod J (fun i _ => (R a).measurable_coe (hA i))
            have harm (a : Fin K) : Measurable (fun θ : Θ =>
                (Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ))) := by
              apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
                generateFrom_prod.symm isPiSystem_prod
              rintro s ⟨A, hA, B, hB, rfl⟩
              change MeasurableSet A at hA
              change MeasurableSet B at hB
              simp_rw [Measure.prod_prod]
              exact ((Measure.measurable_coe hA).comp Measure.measurable_dirac).mul
                ((Measure.measurable_coe hB).comp (hseq a))
            have harmprob (y' : Fin K → Y) (a : Fin K) : IsProbabilityMeasure
                ((P a (y' a)).bind fun θ =>
                  (Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ))) :=
              isProbabilityMeasure_bind (harm a).aemeasurable (Filter.Eventually.of_forall fun _ => inferInstance)
            have hIprob (y' : Fin K → Y) : IsProbabilityMeasure (I R P y') := by
              letI := harmprob y'
              unfold I
              infer_instance
            letI := hIprob y
            have hcoord (a : Fin K) (n : ℕ) :
                (I R P y).map (fun ω => (ω a).2 n) = pred R P a (y a) := by
              have hm : Measurable (fun p : Θ × (ℕ → ℝ) => p.2 n) := by fun_prop
              have hmarm : (((P a (y a)).bind fun θ =>
                  (Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ))).map
                  (fun p => p.2 n)) = pred R P a (y a) := by
                rw [← Measure.bind_dirac_eq_map _ hm,
                  Measure.bind_bind (g := fun p : Θ × (ℕ → ℝ) => Measure.dirac (p.2 n))
                    (harm a).aemeasurable (Measure.measurable_dirac.comp hm).aemeasurable]
                simp_rw [Measure.bind_dirac_eq_map _ hm]
                change (P a (y a)).bind _ = (P a (y a)).bind _
                congr 1
                funext θ
                change Measure.map ((fun f : ℕ → ℝ => f n) ∘ Prod.snd) _ = _
                rw [← Measure.map_map (measurable_pi_apply n) measurable_snd,
                  Measure.map_snd_prod]
                simp [Measure.infinitePi_map_eval]
              letI := harmprob y
              rw [show (fun ω : Outcome K Θ => (ω a).2 n) =
                (fun p : Θ × (ℕ → ℝ) => p.2 n) ∘ Function.eval a from rfl,
                ← Measure.map_map hm (measurable_pi_apply a)]
              simpa [I, Measure.pi_map_eval] using hmarm
            have hcoordint (a : Fin K) (n : ℕ) :
                Integrable (fun ω : Outcome K Θ => (ω a).2 n) (I R P y) := by
              have h : Integrable (fun r : ℝ => r)
                  ((I R P y).map (fun ω => (ω a).2 n)) := by
                rw [hcoord a n]
                exact hM.integrable a (y a)
              exact h.comp_measurable (by fun_prop)
            have hrewint (N : ℕ) (s : Fin N → Fin K) (t : Fin N) :
                Integrable (rew s t) (I R P y) := hcoordint (s t) (count s t (s t))
            have hrewmeas (N : ℕ) (t : Fin N) : Measurable
                (fun p : (Fin N → Fin K) × Outcome K Θ => rew p.1 t p.2) := by
              apply measurable_from_prod_countable_right
              intro s
              change Measurable (fun ω : Outcome K Θ => (ω (s t)).2 (count s t (s t)))
              fun_prop
            have hpath (π : Policy K) (N : ℕ) : Measurable
                (fun p : π.Ξ × Outcome K Θ => π.path p.1 p.2 N) := by
              induction N with
              | zero => exact measurable_pi_lambda _ (fun i => i.elim0)
              | succ N ih =>
                apply measurable_pi_lambda
                intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simpa only [Policy.path, Fin.snoc_last, Function.comp_def] using (π.meas N).comp
                    (measurable_fst.prodMk (measurable_pi_lambda _ (fun j =>
                      (hrewmeas N j).comp (ih.prodMk measurable_snd))))
                · simpa only [Policy.path, Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp ih
            have hpolrew (π : Policy K) (N : ℕ) (t : Fin N) : Integrable
                (fun p : π.Ξ × Outcome K Θ => rew (π.path p.1 p.2 N) t p.2) (π.law R P y) := by
              have heq : (fun p : π.Ξ × Outcome K Θ => rew (π.path p.1 p.2 N) t p.2) =
                  (fun p => ∑ s : Fin N → Fin K,
                    Set.indicator {q : π.Ξ × Outcome K Θ | π.path q.1 q.2 N = s}
                      (fun q => rew s t q.2) p) := by
                funext p
                simp [Set.indicator, eq_comm]
              rw [heq]
              apply integrable_finsetSum
              intro s _
              exact ((hrewint N s t).comp_snd π.ρ).indicator
                ((hpath π N) (measurableSet_singleton s))
            have hpolint (π : Policy K) : Integrable
                (fun p : π.Ξ × Outcome K Θ => π.totalReward T p.1 p.2) (π.law R P y) :=
              integrable_finsetSum _ (fun t _ => hpolrew π T t)
            let seqPolicy : (Fin T → Fin K) → Policy K := fun s =>
              { Ξ := Unit
                ρ := Measure.dirac ()
                act := fun t _ _ => if h : t < T then s ⟨t, h⟩ else 0
                meas := fun _ => measurable_const }
            have hseqpath (s : Fin T → Fin K) (ξ : Unit) (ω : Outcome K Θ) :
                ∀ N (hN : N ≤ T) (i : Fin N),
                  (seqPolicy s).path ξ ω N i = s ⟨i, by omega⟩ := by
              intro N
              induction N with
              | zero => intro _ i; exact i.elim0
              | succ N ih =>
                intro hN i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp [Policy.path, seqPolicy, dif_pos (show N < T by omega)]
                · simpa [Policy.path] using ih (by omega) j
            have hseqpen (z : Penalty K Θ) (hz : DualFeasible R P z T y)
                (s : Fin T → Fin K) : Integrable (totalPen z s) (I R P y) := by
              have hp := (hz (seqPolicy s)).1
              have heq : (fun p : (seqPolicy s).Ξ × Outcome K Θ =>
                  totalPen z ((seqPolicy s).path p.1 p.2 T) p.2) =
                  (fun p : Unit × Outcome K Θ => totalPen z s p.2) := by
                funext p
                congr 1
                funext i
                exact hseqpath s p.1 p.2 T le_rfl i
              rw [heq] at hp
              exact hp.of_comp_snd (by simp [Policy.law, seqPolicy])
            have hsupint (s : Finset (Fin T → Fin K)) (hs : s.Nonempty)
                (f : (Fin T → Fin K) → Outcome K Θ → ℝ)
                (hf : ∀ a ∈ s, Integrable (f a) (I R P y)) :
                Integrable (fun ω => s.sup' hs (fun a => f a ω)) (I R P y) := by
              induction s using Finset.induction_on with
              | empty => exact False.elim (Finset.not_nonempty_empty hs)
              | @insert a s ha ih =>
                by_cases h : s.Nonempty
                · simp only [Finset.sup'_insert h]
                  exact ((hf a (by simp)).sup (ih h (fun b hb => hf b (by simp [hb])))).congr
                    (Filter.Eventually.of_forall fun ω => rfl)
                · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
                  subst s
                  simpa using hf a (by simp)
            have hinnerint (z : Penalty K Θ) (hz : DualFeasible R P z T y) :
                Integrable (innerVal z T) (I R P y) := by
              unfold innerVal
              apply hsupint
              intro s _
              simpa only [Finset.sum_sub_distrib, totalPen, Pi.sub_apply] using
                (integrable_finsetSum _ (fun t _ => hrewint T s t)).sub' (hseqpen z hz s)
            have hweak (z : Penalty K Θ) (hz : DualFeasible R P z T y) (π : Policy K) :
                V R P π T y ≤ W R P z T y := by
              have hle (p : π.Ξ × Outcome K Θ) :
                  π.totalReward T p.1 p.2 - totalPen z (π.path p.1 p.2 T) p.2 ≤ innerVal z T p.2 := by
                simpa only [Policy.totalReward, totalPen, ← Finset.sum_sub_distrib, innerVal] using
                  (Finset.le_sup' (fun s : Fin T → Fin K =>
                    ∑ t : Fin T, (rew s t p.2 - z t (pre s t) p.2))
                      (Finset.mem_univ (π.path p.1 p.2 T)))
              have hint := (hpolint π).sub (hz π).1
              have hu := (hinnerint z hz).comp_snd π.ρ
              have hi := integral_mono_ae hint hu (Filter.Eventually.of_forall hle)
              dsimp only [Pi.sub_apply] at hi
              rw [integral_sub (hpolint π) (hz π).1, (hz π).2, sub_zero] at hi
              have heq : (∫ p : π.Ξ × Outcome K Θ, innerVal z T p.2 ∂π.law R P y) = W R P z T y := by
                rw [Policy.law, integral_prod _ hu]
                simp [W]
              exact hi.trans_eq heq
            have hpredprob (a : Fin K) (ya : Y) : IsProbabilityMeasure (pred R P a ya) := by
              unfold pred
              infer_instance
            letI := hpredprob
            let pk : Fin K → Kernel (Fin K → Y) ℝ := fun a =>
              (R a ∘ₖ P a).comap (Function.eval a) (measurable_pi_apply a)
            have hpk (a : Fin K) (y' : Fin K → Y) : pk a y' = pred R P a (y' a) := by
              simp [pk, Kernel.comap_apply, Kernel.comp_apply, pred]
            have hup (a : Fin K) : Measurable
                (fun p : (Fin K → Y) × ℝ => Function.update p.1 a (U a (p.1 a) p.2)) := by
              apply measurable_pi_lambda
              intro b
              by_cases h : b = a
              · subst b
                have hp : Measurable (fun p : (Fin K → Y) × ℝ => (p.1 a, p.2)) := by fun_prop
                simpa only [Function.update_self, Function.comp_def, Function.uncurry_apply_pair] using
                  (hM.meas a).comp hp
              · simpa only [Function.update_of_ne h, Function.comp_def] using
                  (measurable_pi_apply b).comp measurable_fst
            have hVmeas (n : ℕ) : Measurable (Vstar R P U n) := by
              induction n with
              | zero => exact measurable_const
              | succ n ih =>
                have hq (a : Fin K) : Measurable (fun y' : Fin K → Y =>
                    ∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r)))
                      ∂(pred R P a (y' a))) := by
                  have hh : Measurable (fun p : (Fin K → Y) × ℝ =>
                      p.2 + Vstar R P U n (Function.update p.1 a (U a (p.1 a) p.2))) :=
                    measurable_snd.add (ih.comp (hup a))
                  simpa only [hpk] using
                    (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := pk a)).measurable
                have he : Vstar R P U (n + 1) = Finset.univ.sup' Finset.univ_nonempty
                    (fun a : Fin K => fun y' : Fin K → Y => ∫ r,
                      (r + Vstar R P U n (Function.update y' a (U a (y' a) r))) ∂(pred R P a (y' a))) := by
                  funext y'
                  simp only [Vstar, Finset.sup'_apply]
                rw [he]
                exact Finset.measurable_sup' Finset.univ_nonempty (fun a _ => hq a)
            let m : Fin K → Θ → ℝ := fun a θ => ∫ r : ℝ, ‖r‖ ∂ R a θ
            let L : (Fin K → Y) → ℝ := fun y' => ∑ a, ∫ θ, m a θ ∂ P a (y' a)
            have hmnonneg (a : Fin K) (θ : Θ) : 0 ≤ m a θ := integral_nonneg fun _ => norm_nonneg _
            have hmmeas (a : Fin K) : Measurable (m a) :=
              ((measurable_id.norm).stronglyMeasurable.integral_kernel (κ := R a)).measurable
            have hmcomp (a : Fin K) (ya : Y) :
                ∫ r : ℝ, ‖r‖ ∂ pred R P a ya = ∫ θ, m a θ ∂ P a ya := by
              have hi : Integrable (fun r : ℝ => ‖r‖) ((R a ∘ₖ P a) ya) := by
                simpa only [Kernel.comp_apply, pred] using (hM.integrable a ya).norm
              exact Kernel.integral_comp hi
            have hmint (a : Fin K) (ya : Y) : Integrable (m a) (P a ya) := by
              have hi : Integrable (fun r : ℝ => ‖r‖) ((R a ∘ₖ P a) ya) := by
                simpa only [Kernel.comp_apply, pred] using (hM.integrable a ya).norm
              exact hi.integral_comp
            have hLnonneg (y' : Fin K → Y) : 0 ≤ L y' :=
              Finset.sum_nonneg fun a _ => integral_nonneg (hmnonneg a)
            have hLmeas : Measurable L := by
              apply Finset.measurable_fun_sum
              intro a _
              exact ((hmmeas a).stronglyMeasurable.integral_kernel (κ := P a)).measurable.comp
                (measurable_pi_apply a)
            have hpost (a : Fin K) (ya : Y) :
                Integrable (fun r => ∫ θ, m a θ ∂ P a (U a ya r)) (pred R P a ya) ∧
                  (∫ r, (∫ θ, m a θ ∂ P a (U a ya r)) ∂ pred R P a ya) =
                    ∫ θ, m a θ ∂ P a ya := by
              let post := posterior (R a) (P a ya)
              have he : post ∘ₘ pred R P a ya = P a ya := posterior_comp_self
              have hi : Integrable (m a) ((post ∘ₖ Kernel.const Unit (pred R P a ya)) ()) := by
                simpa only [Kernel.comp_apply, Kernel.const_apply, he] using hmint a ya
              have hi' := hi.integral_comp
              have he' := Kernel.integral_comp hi
              have hae : (fun r => ∫ θ, m a θ ∂ P a (U a ya r)) =ᵐ[pred R P a ya]
                  (fun r => ∫ θ, m a θ ∂ post r) := (hM.conj a ya).mono fun r hr => by
                    dsimp only at hr ⊢
                    exact congrArg (fun μ : Measure Θ => ∫ θ, m a θ ∂μ) hr
              constructor
              · exact hi'.congr hae.symm
              · rw [integral_congr_ae hae]
                simpa only [Kernel.comp_apply, Kernel.const_apply, he] using he'.symm
            have hLstep (y' : Fin K → Y) (a : Fin K) :
                Integrable (fun r => L (Function.update y' a (U a (y' a) r))) (pred R P a (y' a)) ∧
                  (∫ r, L (Function.update y' a (U a (y' a) r)) ∂ pred R P a (y' a)) = L y' := by
              have hi (b : Fin K) : Integrable
                  (fun r => ∫ θ, m b θ ∂ P b ((Function.update y' a (U a (y' a) r)) b))
                    (pred R P a (y' a)) := by
                by_cases h : b = a
                · subst b
                  simpa only [Function.update_self, Function.comp_def, Function.uncurry_apply_pair] using (hpost a (y' a)).1
                · simpa only [Function.update_of_ne h, Function.comp_def] using
                    (integrable_const (∫ θ, m b θ ∂ P b (y' b)))
              constructor
              · exact integrable_finsetSum _ (fun b _ => hi b)
              · rw [show (fun r => L (Function.update y' a (U a (y' a) r))) =
                    (fun r => ∑ b, ∫ θ, m b θ ∂ P b ((Function.update y' a (U a (y' a) r)) b)) from rfl,
                    integral_finsetSum _ (fun b _ => hi b)]
                apply Finset.sum_congr rfl
                intro b _
                by_cases h : b = a
                · subst b
                  simpa only [Function.update_self, Function.comp_def, Function.uncurry_apply_pair] using (hpost a (y' a)).2
                · simp [Function.update_of_ne h]
            have hVbound (n : ℕ) : ∀ y' : Fin K → Y, |Vstar R P U n y'| ≤ (n : ℝ) * L y' := by
              induction n with
              | zero => intro y'; simp [Vstar]
              | succ n ih =>
                intro y'
                have hic (a : Fin K) : Integrable
                    (fun r => Vstar R P U n (Function.update y' a (U a (y' a) r)))
                    (pred R P a (y' a)) := by
                  apply ((hLstep y' a).1.const_mul (n : ℝ)).mono'
                  · exact ((hVmeas n).comp ((hup a).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
                  · exact Filter.Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using ih _
                have hq (a : Fin K) :
                    |∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r)))
                      ∂ pred R P a (y' a)| ≤ ((n + 1 : ℕ) : ℝ) * L y' := by
                  calc
                    _ ≤ ∫ r, |r + Vstar R P U n (Function.update y' a (U a (y' a) r))|
                        ∂ pred R P a (y' a) := abs_integral_le_integral_abs
                    _ ≤ ∫ r, (‖r‖ + (n : ℝ) * L (Function.update y' a (U a (y' a) r)))
                        ∂ pred R P a (y' a) := by
                      apply integral_mono ((hM.integrable a (y' a)).add (hic a)).abs
                        ((hM.integrable a (y' a)).norm.add ((hLstep y' a).1.const_mul (n : ℝ)))
                      intro r
                      exact (abs_add_le _ _).trans (add_le_add (le_of_eq (Real.norm_eq_abs r).symm) (ih _))
                    _ = (∫ θ, m a θ ∂ P a (y' a)) + (n : ℝ) * L y' := by
                      rw [integral_add (hM.integrable a (y' a)).norm ((hLstep y' a).1.const_mul (n : ℝ)),
                        integral_const_mul, (hLstep y' a).2, hmcomp]
                    _ ≤ L y' + (n : ℝ) * L y' := by
                      have hh : (∫ θ, m a θ ∂ P a (y' a)) ≤ L y' := by
                        dsimp only [L]
                        exact Finset.single_le_sum (f := fun b : Fin K => ∫ θ, m b θ ∂ P b (y' b))
                          (fun b _ => integral_nonneg (hmnonneg b)) (Finset.mem_univ a)
                      exact add_le_add hh le_rfl
                    _ = ((n + 1 : ℕ) : ℝ) * L y' := by push_cast; ring
                obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
                  (fun a : Fin K => ∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r)))
                    ∂ pred R P a (y' a))
                rw [Vstar, ha]
                exact hq a
            have hcont (n : ℕ) (y' : Fin K → Y) (a : Fin K) : Integrable
                (fun r => Vstar R P U n (Function.update y' a (U a (y' a) r))) (pred R P a (y' a)) := by
              apply ((hLstep y' a).1.const_mul (n : ℝ)).mono'
              · exact ((hVmeas n).comp ((hup a).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              · exact Filter.Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hVbound n _
            have hmean (a : Fin K) (ya : Y) : (∫ r : ℝ, r ∂ pred R P a ya) = muBar R P a ya := by
              have hi : Integrable (fun r : ℝ => r) ((R a ∘ₖ P a) ya) := by
                simpa only [Kernel.comp_apply, pred] using hM.integrable a ya
              exact Kernel.integral_comp hi
            have hbell (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                muBar R P a (y' a) + (∫ r, Vstar R P U n (Function.update y' a (U a (y' a) r))
                  ∂ pred R P a (y' a)) ≤ Vstar R P U (n + 1) y' := by
              rw [← hmean, ← integral_add (hM.integrable a (y' a)) (hcont n y' a)]
              simpa only [Vstar] using Finset.le_sup'
                (fun a : Fin K => ∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r)))
                  ∂(pred R P a (y' a))) (Finset.mem_univ a)
            have harg (n : ℕ) (y' : Fin K → Y) : ∃ a : Fin K,
                muBar R P a (y' a) + (∫ r, Vstar R P U n (Function.update y' a (U a (y' a) r))
                  ∂(pred R P a (y' a))) = Vstar R P U (n + 1) y' := by
              obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
                (fun a : Fin K => ∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r)))
                  ∂(pred R P a (y' a)))
              refine ⟨a, ?_⟩
              rw [← hmean, ← integral_add (hM.integrable a (y' a)) (hcont n y' a), Vstar]
              exact ha.symm
            have hcountpre {N : ℕ} (s : Fin N → Fin K) (t : Fin N) (k : ℕ)
                (hk : k ≤ (t : ℕ) + 1) (a : Fin K) : count (pre s t) k a = count s k a := by
              unfold count
              refine Finset.card_bij (fun i _ => (⟨i, by omega⟩ : Fin N)) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨hi.1, hi.2⟩
              · intro i _ j _ h
                simp only [Fin.mk.injEq] at h
                exact Fin.ext h
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                refine ⟨⟨j, by omega⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hj.1, hj.2⟩
            have hbelpre {N : ℕ} (s : Fin N → Fin K) (t : Fin N) (k : ℕ)
                (hk : k ≤ (t : ℕ) + 1) (ω : Outcome K Θ) :
                ybel U y (pre s t) k ω = ybel U y s k ω := by
              funext a
              simp only [ybel, hcountpre s t k hk a]
            have hpay (s : Fin T → Fin K) (t : Fin T) (ω : Outcome K Θ) :
                rew s t ω - zIdeal R P U T y t (pre s t) ω = pay R P U y (Vstar R P U) T s t ω := by
              have hl : pre s t (Fin.last t) = s t := rfl
              have hc := hcountpre s t t (by omega) (s t)
              have hr : rew (pre s t) (Fin.last t) ω = rew s t ω := by
                simp only [rew, hl, Fin.val_last, hc]
              simp only [zIdeal, pay, hl, hc, hr, hbelpre s t t (by omega) ω,
                hbelpre s t ((t : ℕ) + 1) le_rfl ω]
              ring
            have htel (N : ℕ) (f : ℕ → ℝ) :
                (∑ t : Fin N, (f t - f ((t : ℕ) + 1))) = f 0 - f N := by
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [ih]
                ring
            have hbzero (s : Fin T → Fin K) (ω : Outcome K Θ) : ybel U y s 0 ω = y := by
              funext a
              simp [ybel, count, yseq]
            have htelV (s : Fin T → Fin K) (ω : Outcome K Θ) :
                (∑ t : Fin T,
                  (Vstar R P U (T - (t : ℕ)) (ybel U y s t ω) -
                    Vstar R P U (T - (t : ℕ) - 1) (ybel U y s ((t : ℕ) + 1) ω))) =
                  Vstar R P U T y := by
              have hh := htel T (fun n => Vstar R P U (T - n) (ybel U y s n ω))
              simpa only [Nat.sub_add_eq, Nat.sub_zero, Nat.sub_self, Vstar, sub_zero, hbzero] using hh
            have hpayle (s : Fin T → Fin K) (t : Fin T) (ω : Outcome K Θ) :
                pay R P U y (Vstar R P U) T s t ω ≤
                  Vstar R P U (T - (t : ℕ)) (ybel U y s t ω) -
                    Vstar R P U (T - (t : ℕ) - 1) (ybel U y s ((t : ℕ) + 1) ω) := by
              have hh := hbell (T - (t : ℕ) - 1) (ybel U y s t ω) (s t)
              have hn : T - (t : ℕ) - 1 + 1 = T - (t : ℕ) := by omega
              rw [hn] at hh
              unfold pay muHat
              change muBar R P (s t) ((ybel U y s t ω) (s t)) - _ + _ ≤ _
              linarith
            have hupper (s : Fin T → Fin K) (ω : Outcome K Θ) :
                (∑ t : Fin T, pay R P U y (Vstar R P U) T s t ω) ≤ Vstar R P U T y := by
              rw [← htelV s ω]
              exact Finset.sum_le_sum fun t _ => hpayle s t ω
            have hheadtail (a : Fin K) (θ : Θ) :
                (Measure.infinitePi (fun _ : ℕ => R a θ)).map
                  (fun r => (r 0, fun n => r (n + 1))) =
                  (R a θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ)) := by
              have hind : iIndepFun (fun n : ℕ => fun r : ℕ → ℝ => r n)
                  (Measure.infinitePi (fun _ : ℕ => R a θ)) :=
                iIndepFun_infinitePi (fun _ => measurable_id)
              have hi : IndepFun (fun r : ℕ → ℝ => r 0) (fun r : ℕ → ℝ => fun n => r (n + 1))
                  (Measure.infinitePi (fun _ : ℕ => R a θ)) := by
                apply IndepFun.indepFun_process (measurable_pi_apply 0) (fun n => measurable_pi_apply (n + 1))
                intro J
                have hd : Disjoint ({0} : Finset ℕ) (J.image Nat.succ) := by
                  simp [Finset.disjoint_left]
                have hh := hind.indepFun_finset {0} (J.image Nat.succ) hd (fun n => measurable_pi_apply n)
                have hf : Measurable (fun r : ({0} : Finset ℕ) → ℝ => r ⟨0, by simp⟩) := measurable_pi_apply _
                have hg : Measurable (fun r : (J.image Nat.succ) → ℝ =>
                    fun n : J => r ⟨n + 1, by simp⟩) := by fun_prop
                simpa only [Function.comp_def] using hh.comp hf hg
              have hh := IndepFun.map_prod_eq_prod_map_map
                (measurable_pi_apply 0).aemeasurable
                (measurable_pi_lambda _ (fun n => measurable_pi_apply (n + 1))).aemeasurable hi
              simpa only [Measure.infinitePi_map_eval,
                Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective] using hh
            let Q : Fin K → Kernel Θ (Θ × (ℕ → ℝ)) := fun a =>
              ⟨fun θ => (Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ)), harm a⟩
            have hQmark (a : Fin K) : IsMarkovKernel (Q a) := ⟨fun θ => by dsimp [Q]; infer_instance⟩
            letI := hQmark
            let split : (Θ × (ℕ → ℝ)) → ℝ × (Θ × (ℕ → ℝ)) :=
              fun p => (p.2 0, (p.1, fun n => p.2 (n + 1)))
            have hsplit : Measurable split := by dsimp [split]; fun_prop
            have hQsplit (a : Fin K) : (Q a).map split = R a ×ₖ Q a := by
              ext θ : 1
              rw [Kernel.map_apply _ hsplit, Kernel.prod_apply]
              change ((Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ))).map split =
                (R a θ).prod ((Measure.dirac θ).prod (Measure.infinitePi (fun _ : ℕ => R a θ)))
              rw [Measure.dirac_prod]
              rw [Measure.map_map hsplit (by fun_prop)]
              have he : split ∘ Prod.mk θ = (Prod.map id (Prod.mk θ)) ∘
                  (fun r : ℕ → ℝ => (r 0, fun n => r (n + 1))) := rfl
              rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hheadtail]
              rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop)]
              simp only [Measure.map_id, Measure.dirac_prod]
            have harmstep (a : Fin K) (ya : Y) :
                ((Q a ∘ₘ P a ya).map split) =
                  (pred R P a ya) ⊗ₘ (Q a ∘ₖ posterior (R a) (P a ya)) := by
              rw [Measure.map_comp _ _ hsplit, hQsplit]
              have he : (pred R P a ya) ⊗ₘ posterior (R a) (P a ya) =
                  (R a ×ₖ Kernel.id) ∘ₘ P a ya := by
                unfold pred
                rw [compProd_posterior_eq_swap_comp, Measure.compProd_eq_comp_prod,
                  Measure.comp_assoc, Kernel.swap_prod]
              rw [← Measure.parallelComp_comp_compProd, he, Measure.comp_assoc,
                Kernel.parallelComp_comp_prod, Kernel.id_comp, Kernel.comp_id]
            let M : Fin K → Kernel Y (Θ × (ℕ → ℝ)) := fun a => Q a ∘ₖ P a
            have hMapp (a : Fin K) (ya : Y) : M a ya = (Q a ∘ₘ P a ya) := by
              simp only [M, Kernel.comp_apply]
            have hIapp (y' : Fin K → Y) : I R P y' = Measure.pi (fun a => M a (y' a)) := by
              rfl
            have hImeas : Measurable (I R P : (Fin K → Y) → Measure (Outcome K Θ)) := by
              letI := hIprob
              apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
                generateFrom_pi.symm isPiSystem_pi
              rintro B ⟨A, hA, rfl⟩
              simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hA
              simp_rw [hIapp, Measure.pi_pi]
              exact Finset.measurable_fun_prod _ (fun a _ =>
                ((M a).measurable_coe (hA a)).comp (measurable_pi_apply a))
            let IK : Kernel (Fin K → Y) (Outcome K Θ) := ⟨I R P, hImeas⟩
            have hIKmark : IsMarkovKernel IK := ⟨hIprob⟩
            letI := hIKmark
            let shift : Fin K → Outcome K Θ → Outcome K Θ := fun a ω =>
              Function.update ω a ((ω a).1, fun n => (ω a).2 (n + 1))
            have hshift (a : Fin K) : Measurable (shift a) := by
              dsimp only [shift]
              apply measurable_pi_lambda
              intro b
              by_cases h : b = a
              · subst b
                simp only [Function.update_self]
                fun_prop
              · simpa only [Function.update_of_ne h] using measurable_pi_apply b
            have hstart (y' : Fin K → Y) (a : Fin K) :
                (I R P y').map (fun ω => ((ω a).2 0, shift a ω)) =
                  (pred R P a (y' a)) ⊗ₘ
                    (IK.comap (fun r => Function.update y' a (U a (y' a) r))
                      ((hup a).comp (measurable_const.prodMk measurable_id))) := by
              letI := hIprob y'
              let J := IK.comap (fun r => Function.update y' a (U a (y' a) r))
                ((hup a).comp (measurable_const.prodMk measurable_id))
              have hj (r : ℝ) : J r = I R P (Function.update y' a (U a (y' a) r)) := rfl
              have hgen : MeasurableSpace.generateFrom
                  (Set.image2 (· ×ˢ ·) {A : Set ℝ | MeasurableSet A}
                    (Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin K =>
                      {B : Set (Θ × (ℕ → ℝ)) | MeasurableSet B}))) =
                    (inferInstance : MeasurableSpace (ℝ × Outcome K Θ)) :=
                generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
                  isCountablySpanning_measurableSet
                  (IsCountablySpanning.pi (fun _ => isCountablySpanning_measurableSet))
              have hm : Measurable (fun ω : Outcome K Θ => ((ω a).2 0, shift a ω)) :=
                ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_pi_apply a))).prodMk (hshift a)
              apply ext_of_generate_finite _ hgen.symm
                (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) ?_ (by rw [Measure.map_apply hm MeasurableSet.univ]; simp)
              rintro S ⟨A, hA, B, hB, rfl⟩
              rcases hB with ⟨B, hB, rfl⟩
              change MeasurableSet A at hA
              simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hB
              have hBm : MeasurableSet (Set.pi Set.univ B) := MeasurableSet.pi Set.countable_univ (fun b _ => hB b)
              let E : ENNReal := ∏ b ∈ Finset.univ.erase a, M b (y' b) (B b)
              have hprod (r : ℝ) : J r (Set.pi Set.univ B) =
                  E * M a (U a (y' a) r) (B a) := by
                rw [hj, hIapp, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
                simp only [Function.update_self]
                congr 1
                apply Finset.prod_congr rfl
                intro b hb
                simp only [Function.update_of_ne (Finset.mem_erase.mp hb).1]
              have ha : (∫⁻ r in A, M a (U a (y' a) r) (B a) ∂ pred R P a (y' a)) =
                  ((M a (y' a)).map split) (A ×ˢ B a) := by
                rw [hMapp, harmstep, Measure.compProd_apply_prod hA (hB a)]
                apply setLIntegral_congr_fun_ae hA
                filter_upwards [hM.conj a (y' a)] with r hr _
                simp only [hMapp, Kernel.comp_apply]
                rw [hr]
              have hpre : (fun ω : Outcome K Θ => ((ω a).2 0, shift a ω)) ⁻¹'
                  (A ×ˢ Set.pi Set.univ B) =
                  Set.pi Set.univ (Function.update B a (split ⁻¹' (A ×ˢ B a))) := by
                ext ω
                simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const]
                constructor
                · rintro ⟨h0, hh⟩ b
                  by_cases hba : b = a
                  · subst b
                    simpa [split, shift] using And.intro h0 (hh a)
                  · simpa [Function.update_of_ne hba, shift] using hh b
                · intro hh
                  constructor
                  · have ha : (ω a).2 0 ∈ A ∧ (split (ω a)).2 ∈ B a := by
                      simpa [split] using hh a
                    exact ha.1
                  · intro b
                    by_cases hba : b = a
                    · subst b
                      have ha : (ω a).2 0 ∈ A ∧ (split (ω a)).2 ∈ B a := by
                        simpa [split] using hh a
                      simpa [split, shift] using ha.2
                    · simpa [Function.update_of_ne hba, shift] using hh b
              rw [Measure.map_apply hm (hA.prod hBm), hpre, hIapp, Measure.pi_pi,
                ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
              simp only [Function.update_self]
              rw [Measure.compProd_apply_prod hA hBm]
              change _ = ∫⁻ r in A, J r (Set.pi Set.univ B) ∂ pred R P a (y' a)
              simp_rw [hprod]
              have hmu : Measurable (fun r : ℝ => M a (U a (y' a) r) (B a)) := by
                simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
                  ((M a).measurable_coe (hB a)).comp
                    ((hM.meas a).comp (measurable_const.prodMk measurable_id))
              rw [lintegral_const_mul _ hmu, ha,
                Measure.map_apply hsplit (hA.prod (hB a))]
              congr 1
              apply Finset.prod_congr rfl
              intro b hb
              simp only [Function.update_of_ne (Finset.mem_erase.mp hb).1]
            have hcountcons {N : ℕ} (s : Fin N → Fin K) (a : Fin K) (n : ℕ) (b : Fin K) :
                count (Fin.cons a s) (n + 1) b = count s n b + if a = b then 1 else 0 := by
              simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [Fin.sum_univ_succ]
              simp [Nat.succ_lt_succ_iff, Nat.add_comm]
            have hyseqshift (y' : Fin K → Y) (a b : Fin K) (ω : Outcome K Θ) (n : ℕ) :
                yseq U (Function.update y' a (U a (y' a) ((ω a).2 0))) b n (shift a ω) =
                  yseq U y' b (n + if a = b then 1 else 0) ω := by
              by_cases hab : a = b
              · subst b
                induction n with
                | zero => simp [yseq]
                | succ n ih =>
                  simpa [yseq, shift, Nat.add_assoc] using (congrArg (fun v => U a v ((ω a).2 (n + 1))) ih)
              · have hba : b ≠ a := Ne.symm hab
                induction n with
                | zero => simp [yseq, hab, hba]
                | succ n ih =>
                  simpa [yseq, shift, hab, hba] using (congrArg (fun v => U b v ((ω b).2 n)) ih)
            have hbelcons {N : ℕ} (y' : Fin K → Y) (s : Fin N → Fin K) (a : Fin K)
                (ω : Outcome K Θ) (n : ℕ) :
                ybel U (Function.update y' a (U a (y' a) ((ω a).2 0))) s n (shift a ω) =
                  ybel U y' (Fin.cons a s) (n + 1) ω := by
              funext b
              simp only [ybel, hyseqshift, hcountcons]
            have hrewcons {N : ℕ} (s : Fin N → Fin K) (a : Fin K) (ω : Outcome K Θ) (t : Fin N) :
                rew (Fin.cons a s) t.succ ω = rew s t (shift a ω) := by
              unfold rew
              simp only [Fin.cons_succ, Fin.val_succ, hcountcons]
              by_cases hab : a = s t
              · simp [shift, ← hab]
              · simp [shift, hab, Ne.symm hab]
            have hrewzero {N : ℕ} (s : Fin N → Fin K) (a : Fin K) (ω : Outcome K Θ) :
                rew (Fin.cons a s) 0 ω = (ω a).2 0 := by simp [rew, count]
            let tailPolicy : Policy K → Policy K := fun π =>
              { Ξ := π.Ξ × ℝ
                ρ := π.ρ.prod (Measure.dirac 0)
                act := fun n p rs => π.act (n + 1) p.1 (Fin.cons p.2 rs)
                meas := fun n => by
                  have hp : Measurable (fun p : (π.Ξ × ℝ) × (Fin n → ℝ) =>
                      (p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) := by
                    apply measurable_fst.fst.prodMk
                    apply measurable_pi_lambda
                    intro i
                    refine Fin.cases ?_ (fun j => ?_) i
                    · simpa only [Fin.cons_zero] using measurable_fst.snd
                    · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
                  simpa only [Function.comp_def] using (π.meas (n + 1)).comp hp
                  }
            have htailpath (π : Policy K) (ξ : π.Ξ) (ω : Outcome K Θ) (N : ℕ) :
                π.path ξ ω (N + 1) = Fin.cons (π.act 0 ξ Fin.elim0)
                  ((tailPolicy π).path (ξ, (ω (π.act 0 ξ Fin.elim0)).2 0)
                    (shift (π.act 0 ξ Fin.elim0) ω) N) := by
              let a := π.act 0 ξ Fin.elim0
              let r := (ω a).2 0
              let ω' := shift a ω
              change π.path ξ ω (N + 1) = Fin.cons a ((tailPolicy π).path (ξ, r) ω' N)
              induction N with
              | zero =>
                funext i
                refine Fin.cases ?_ (fun j => j.elim0) i
                change Fin.snoc (α := fun _ => Fin K) Fin.elim0 (π.act 0 ξ (fun i => rew Fin.elim0 i ω)) (Fin.last 0) = _
                rw [Fin.snoc_last]
                congr 1
                funext i
                exact i.elim0
              | succ N ih =>
                have hr : (fun i : Fin (N + 1) => rew (π.path ξ ω (N + 1)) i ω) =
                    Fin.cons r (fun i : Fin N => rew ((tailPolicy π).path (ξ, r) ω' N) i ω') := by
                  rw [ih]
                  funext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · exact hrewzero _ a ω
                  · exact hrewcons _ a ω j
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp only [Policy.path, Fin.snoc_last, Fin.cons_succ, Fin.pred_last, Fin.cons_last]
                  change π.act (N + 1) ξ (fun i => rew (π.path ξ ω (N + 1)) i ω) =
                    (tailPolicy π).act N (ξ, r) (fun i => rew ((tailPolicy π).path (ξ, r) ω' N) i ω')
                  rw [hr]
                · refine Fin.cases ?_ (fun k => ?_) j
                  · simpa [Policy.path] using congrFun ih 0
                  · change Fin.snoc (α := fun _ => Fin K) (π.path ξ ω (N + 1)) _ k.succ.castSucc =
                      Fin.snoc (α := fun _ => Fin K) ((tailPolicy π).path (ξ, r) ω' N) _ k.castSucc
                    simp only [Fin.snoc_castSucc]
                    simpa only [Fin.cons_succ] using congrFun ih k.succ
            let qval : ℕ → (Fin K → Y) → Fin K → ℝ := fun n y' a =>
              ∫ r, (r + Vstar R P U n (Function.update y' a (U a (y' a) r))) ∂(pred R P a (y' a))
            have hqeq (n : ℕ) (y' : Fin K → Y) (a : Fin K) : qval n y' a =
                muBar R P a (y' a) + (∫ r, Vstar R P U n (Function.update y' a (U a (y' a) r))
                  ∂(pred R P a (y' a))) := by
              dsimp only [qval]
              rw [integral_add (hM.integrable a (y' a)) (hcont n y' a), hmean]
            have hqmeas (n : ℕ) (a : Fin K) : Measurable (fun y' : Fin K → Y => qval n y' a) := by
              have hh : Measurable (fun p : (Fin K → Y) × ℝ =>
                  p.2 + Vstar R P U n (Function.update p.1 a (U a (p.1 a) p.2))) :=
                measurable_snd.add ((hVmeas n).comp (hup a))
              simpa only [hpk, qval] using
                (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := pk a)).measurable
            have hcontnorm (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                (∫ r, |Vstar R P U n (Function.update y' a (U a (y' a) r))|
                  ∂(pred R P a (y' a))) ≤ (n : ℝ) * L y' := by
              calc
                _ ≤ ∫ r, (n : ℝ) * L (Function.update y' a (U a (y' a) r)) ∂(pred R P a (y' a)) :=
                  integral_mono (hcont n y' a).abs ((hLstep y' a).1.const_mul _) (fun _ => hVbound n _)
                _ = _ := by rw [integral_const_mul, (hLstep y' a).2]
            have hmle (y' : Fin K → Y) (a : Fin K) : (∫ θ, m a θ ∂ P a (y' a)) ≤ L y' := by
              dsimp only [L]
              exact Finset.single_le_sum (f := fun b : Fin K => ∫ θ, m b θ ∂ P b (y' b))
                (fun b _ => integral_nonneg (hmnonneg b)) (Finset.mem_univ a)
            have hqbound (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                |qval n y' a| ≤ ((n + 1 : ℕ) : ℝ) * L y' := by
              have hm : |muBar R P a (y' a)| ≤ L y' := by
                rw [← hmean]
                exact (abs_integral_le_integral_abs).trans (by simpa only [← Real.norm_eq_abs, hmcomp] using hmle y' a)
              have hc : |∫ r, Vstar R P U n (Function.update y' a (U a (y' a) r))
                  ∂(pred R P a (y' a))| ≤ (n : ℝ) * L y' :=
                (abs_integral_le_integral_abs).trans (hcontnorm n y' a)
              rw [hqeq]
              have hh := (abs_add_le _ _).trans (add_le_add hm hc)
              push_cast
              nlinarith
            have hbzeroall {N : ℕ} (y' : Fin K → Y) (s : Fin N → Fin K) (ω : Outcome K Θ) :
                ybel U y' s 0 ω = y' := by funext a; simp [ybel, count, yseq]
            have hzrewrite (N : ℕ) (y' : Fin K → Y) (s : Fin N → Fin K) (t : Fin N) (ω : Outcome K Θ) :
                zIdeal R P U N y' t (pre s t) ω = rew s t ω -
                  qval (N - (t : ℕ) - 1) (ybel U y' s t ω) (s t) +
                    Vstar R P U (N - (t : ℕ) - 1) (ybel U y' s ((t : ℕ) + 1) ω) := by
              have hl : pre s t (Fin.last t) = s t := rfl
              have hc := hcountpre s t t (by omega) (s t)
              have hr : rew (pre s t) (Fin.last t) ω = rew s t ω := by
                simp only [rew, hl, Fin.val_last, hc]
              have hb (k : ℕ) (hk : k ≤ (t : ℕ) + 1) : ybel U y' (pre s t) k ω = ybel U y' s k ω := by
                funext a
                simp only [ybel, hcountpre s t k hk a]
              rw [hqeq]
              simp only [zIdeal, hl, hc, hr, hb t (by omega), hb ((t : ℕ) + 1) le_rfl, muHat, ybel]
              ring
            have hyseqmeas (a : Fin K) (n : ℕ) : Measurable
                (fun p : (Fin K → Y) × Outcome K Θ => yseq U p.1 a n p.2) := by
              induction n with
              | zero => exact (measurable_pi_apply a).comp measurable_fst
              | succ n ih =>
                simpa only [yseq, Function.comp_def, Function.uncurry_apply_pair] using
                  (hM.meas a).comp (ih.prodMk
                    ((measurable_pi_apply n).comp (measurable_snd.comp ((measurable_pi_apply a).comp measurable_snd))))
            have hybelmeas {N : ℕ} (s : Fin N → Fin K) (n : ℕ) : Measurable
                (fun p : (Fin K → Y) × Outcome K Θ => ybel U p.1 s n p.2) :=
              measurable_pi_lambda _ (fun a => hyseqmeas a (count s n a))
            have hpenmeas (N : ℕ) : Measurable (fun p : (Fin N → Fin K) × ((Fin K → Y) × Outcome K Θ) =>
                totalPen (zIdeal R P U N p.2.1) p.1 p.2.2) := by
              apply measurable_from_prod_countable_right
              intro s
              change Measurable (fun p : (Fin K → Y) × Outcome K Θ => totalPen (zIdeal R P U N p.1) s p.2)
              have he : (fun p : (Fin K → Y) × Outcome K Θ => totalPen (zIdeal R P U N p.1) s p.2) =
                  (fun p => ∑ t : Fin N, (rew s t p.2 -
                    qval (N - (t : ℕ) - 1) (ybel U p.1 s t p.2) (s t) +
                    Vstar R P U (N - (t : ℕ) - 1) (ybel U p.1 s ((t : ℕ) + 1) p.2))) := by
                funext p
                exact Finset.sum_congr rfl (fun t _ => hzrewrite N p.1 s t p.2)
              rw [he]
              apply Finset.measurable_fun_sum
              intro t _
              exact (((hrewmeas N t).comp (measurable_const.prodMk measurable_snd)).sub
                ((hqmeas _ _).comp (hybelmeas s t))).add ((hVmeas _).comp (hybelmeas s ((t : ℕ) + 1)))
            have hpenjoint (π : Policy K) (N : ℕ) : Measurable
                (fun p : ((Fin K → Y) × π.Ξ) × Outcome K Θ =>
                  totalPen (zIdeal R P U N p.1.1) (π.path p.1.2 p.2 N) p.2) := by
              have h0 : Measurable (fun p : ((Fin K → Y) × π.Ξ) × Outcome K Θ => (p.1.2, p.2)) :=
                measurable_fst.snd.prodMk measurable_snd
              have h1 : Measurable (fun p : ((Fin K → Y) × π.Ξ) × Outcome K Θ => π.path p.1.2 p.2 N) :=
                (hpath π N).comp h0
              have h2 : Measurable (fun p : ((Fin K → Y) × π.Ξ) × Outcome K Θ => (p.1.1, p.2)) :=
                measurable_fst.fst.prodMk measurable_snd
              have h3 : Measurable (fun p : ((Fin K → Y) × π.Ξ) × Outcome K Θ =>
                  (π.path p.1.2 p.2 N, (p.1.1, p.2))) := h1.prodMk h2
              simpa only [Function.comp_def] using (hpenmeas N).comp h3
            have hpencons (N : ℕ) (y' : Fin K → Y) (s : Fin N → Fin K) (a : Fin K) (ω : Outcome K Θ) :
                totalPen (zIdeal R P U (N + 1) y') (Fin.cons a s) ω =
                  ((ω a).2 0 - qval N y' a + Vstar R P U N (Function.update y' a (U a (y' a) ((ω a).2 0)))) +
                    totalPen (zIdeal R P U N (Function.update y' a (U a (y' a) ((ω a).2 0)))) s (shift a ω) := by
              unfold totalPen
              simp_rw [hzrewrite]
              rw [Fin.sum_univ_succ]
              congr 1
              · simp only [Fin.val_zero, Fin.cons_zero, Nat.sub_zero, Nat.add_sub_cancel_right, hbzeroall, hrewzero]
                rw [← hbelcons y' s a ω 0, hbzeroall]
              · apply Finset.sum_congr rfl
                intro t _
                simp only [Fin.val_succ, Fin.cons_succ, Nat.add_sub_add_right, hrewcons]
                rw [← hbelcons y' s a ω t, ← hbelcons y' s a ω ((t : ℕ) + 1)]
            let firstZ : ℕ → (Fin K → Y) → Fin K → ℝ → ℝ := fun n y' a r =>
              r - qval n y' a + Vstar R P U n (Function.update y' a (U a (y' a) r))
            have hfirstmeas (n : ℕ) (y' : Fin K → Y) (a : Fin K) : Measurable (firstZ n y' a) := by
              exact (measurable_id.sub measurable_const).add
                ((hVmeas n).comp ((hup a).comp (measurable_const.prodMk measurable_id)))
            have hfirstint (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                Integrable (firstZ n y' a) (pred R P a (y' a)) :=
              ((hM.integrable a (y' a)).sub' (integrable_const _)).add (hcont n y' a)
            have hfirstzero (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                (∫ r, firstZ n y' a r ∂(pred R P a (y' a))) = 0 := by
              dsimp only [firstZ]
              rw [integral_add ((hM.integrable a (y' a)).sub' (integrable_const _)) (hcont n y' a),
                integral_sub (hM.integrable a (y' a)) (integrable_const _), integral_const, hmean, hqeq]
              simp
            have hfirstnorm (n : ℕ) (y' : Fin K → Y) (a : Fin K) :
                (∫ r, ‖firstZ n y' a r‖ ∂(pred R P a (y' a))) ≤
                  (2 * ((n + 1 : ℕ) : ℝ)) * L y' := by
              have hh := integral_mono (hfirstint n y' a).norm
                (((hM.integrable a (y' a)).norm.add (integrable_const ‖qval n y' a‖)).add (hcont n y' a).norm)
                (fun r => (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
              dsimp only [Pi.add_apply] at hh
              have hs : Integrable (fun r : ℝ => ‖r‖ + ‖qval n y' a‖) (pred R P a (y' a)) :=
                ((hM.integrable a (y' a)).norm.add (integrable_const ‖qval n y' a‖)).congr
                  (Filter.Eventually.of_forall fun _ => rfl)
              rw [integral_add hs (hcont n y' a).norm,
                integral_add (hM.integrable a (y' a)).norm (integrable_const _), integral_const, hmcomp] at hh
              simp only [probReal_univ, one_smul, Real.norm_eq_abs] at hh ⊢
              have h1 := hmle y' a
              have h2 := hqbound n y' a
              have h3 := hcontnorm n y' a
              push_cast at h2 ⊢
              nlinarith only [hh, h1, h2, h3]
            letI := hIprob
            have hdet : ∀ (N : ℕ) (y' : Fin K → Y) (π : Policy K) (ξ : π.Ξ),
                Integrable (fun ω => totalPen (zIdeal R P U N y') (π.path ξ ω N) ω) (I R P y') ∧
                  (∫ ω, totalPen (zIdeal R P U N y') (π.path ξ ω N) ω ∂(I R P y')) = 0 ∧
                  (∫ ω, ‖totalPen (zIdeal R P U N y') (π.path ξ ω N) ω‖ ∂(I R P y')) ≤
                    (N : ℝ) * ((N + 1 : ℕ) : ℝ) * L y' := by
              intro N
              induction N with
              | zero => intro y' π ξ; simp [totalPen]
              | succ N ih =>
                intro y' π ξ
                let a := π.act 0 ξ Fin.elim0
                let upd : ℝ → (Fin K → Y) := fun r => Function.update y' a (U a (y' a) r)
                have hu : Measurable upd := (hup a).comp (measurable_const.prodMk measurable_id)
                let J : Kernel ℝ (Outcome K Θ) := IK.comap upd hu
                have hj (r : ℝ) : J r = I R P (upd r) := rfl
                let F : ℝ × Outcome K Θ → ℝ := fun p => firstZ N y' a p.1 +
                  totalPen (zIdeal R P U N (upd p.1)) ((tailPolicy π).path (ξ, p.1) p.2 N) p.2
                have hmF : Measurable F := by
                  have hp : Measurable (fun p : ℝ × Outcome K Θ => ((upd p.1, (ξ, p.1)), p.2)) :=
                    (((hu.comp measurable_fst).prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
                  convert ((hfirstmeas N y' a).comp measurable_fst).add
                    ((hpenjoint (tailPolicy π) N).comp hp) using 1 <;> rfl
                have hiF (r : ℝ) : Integrable (fun ω => F (r, ω)) (J r) := by
                  change Integrable (fun ω => firstZ N y' a r +
                    totalPen (zIdeal R P U N (upd r)) ((tailPolicy π).path (ξ, r) ω N) ω) (I R P (upd r))
                  exact (integrable_const (firstZ N y' a r)).add (ih (upd r) (tailPolicy π) (ξ, r)).1
                have hbF (r : ℝ) : (∫ ω, ‖F (r, ω)‖ ∂ J r) ≤
                    ‖firstZ N y' a r‖ + (N : ℝ) * ((N + 1 : ℕ) : ℝ) * L (upd r) := by
                  have hh := integral_mono (hiF r).norm
                    ((integrable_const ‖firstZ N y' a r‖).add (ih (upd r) (tailPolicy π) (ξ, r)).1.norm)
                    (fun ω => norm_add_le _ _)
                  simp only [hj] at hh ⊢
                  dsimp only [Pi.add_apply] at hh
                  rw [integral_add (integrable_const ‖firstZ N y' a r‖) (ih (upd r) (tailPolicy π) (ξ, r)).1.norm,
                    integral_const] at hh
                  simp only [probReal_univ, one_smul] at hh
                  exact hh.trans (add_le_add le_rfl (ih (upd r) (tailPolicy π) (ξ, r)).2.2)
                have hgi : Integrable (fun r => ∫ ω, ‖F (r, ω)‖ ∂ J r) (pred R P a (y' a)) := by
                  apply ((hfirstint N y' a).norm.add
                    ((hLstep y' a).1.const_mul ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))).mono'
                  · exact (hmF.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := J)).aestronglyMeasurable
                  · filter_upwards with r
                    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
                    exact hbF r
                have hFi : Integrable F ((pred R P a (y' a)) ⊗ₘ J) :=
                  (Measure.integrable_compProd_iff hmF.aestronglyMeasurable).2
                    ⟨Filter.Eventually.of_forall hiF, hgi⟩
                have hm : Measurable (fun ω : Outcome K Θ => ((ω a).2 0, shift a ω)) :=
                  ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_pi_apply a))).prodMk (hshift a)
                have hmp : MeasurePreserving (fun ω : Outcome K Θ => ((ω a).2 0, shift a ω))
                    (I R P y') ((pred R P a (y' a)) ⊗ₘ J) := ⟨hm, hstart y' a⟩
                have he (ω : Outcome K Θ) :
                    totalPen (zIdeal R P U (N + 1) y') (π.path ξ ω (N + 1)) ω = F ((ω a).2 0, shift a ω) := by
                  rw [htailpath, hpencons]
                have hit : Integrable (fun ω => totalPen (zIdeal R P U (N + 1) y') (π.path ξ ω (N + 1)) ω)
                    (I R P y') := (hmp.integrable_comp_of_integrable hFi).congr (Filter.Eventually.of_forall fun ω => (he ω).symm)
                refine ⟨hit, ?_, ?_⟩
                · simp_rw [he]
                  rw [← integral_map hm.aemeasurable hmF.aestronglyMeasurable, hmp.map_eq,
                    Measure.integral_compProd hFi]
                  have hh (r : ℝ) : (∫ ω, F (r, ω) ∂ J r) = firstZ N y' a r := by
                    change (∫ ω, firstZ N y' a r +
                      totalPen (zIdeal R P U N (upd r)) ((tailPolicy π).path (ξ, r) ω N) ω ∂ J r) = _
                    rw [hj r, integral_add (integrable_const (firstZ N y' a r)) (ih (upd r) (tailPolicy π) (ξ, r)).1,
                      (ih (upd r) (tailPolicy π) (ξ, r)).2.1, integral_const]
                    simp
                  simp_rw [hh]
                  exact hfirstzero N y' a
                · simp_rw [he]
                  rw [← integral_map hm.aemeasurable hmF.norm.aestronglyMeasurable, hmp.map_eq,
                    Measure.integral_compProd hFi.norm]
                  have hh := integral_mono hgi
                    ((hfirstint N y' a).norm.add ((hLstep y' a).1.const_mul ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))) hbF
                  dsimp only [Pi.add_apply] at hh
                  rw [integral_add (hfirstint N y' a).norm ((hLstep y' a).1.const_mul _),
                    integral_const_mul, (hLstep y' a).2] at hh
                  have hfirst := hfirstnorm N y' a
                  push_cast at hh hfirst ⊢
                  nlinarith only [hh, hfirst]
            have hfeas : DualFeasible R P (zIdeal R P U T y) T y := by
              intro π
              have hm : Measurable (fun p : π.Ξ × Outcome K Θ =>
                  totalPen (zIdeal R P U T y) (π.path p.1 p.2 T) p.2) := by
                have hp : Measurable (fun p : π.Ξ × Outcome K Θ => ((y, p.1), p.2)) :=
                  (measurable_const.prodMk measurable_fst).prodMk measurable_snd
                simpa only [Function.comp_def] using (hpenjoint π T).comp hp
              have hgi : Integrable (fun ξ => ∫ ω, ‖totalPen (zIdeal R P U T y) (π.path ξ ω T) ω‖ ∂(I R P y)) π.ρ := by
                apply (integrable_const ((T : ℝ) * ((T + 1 : ℕ) : ℝ) * L y)).mono'
                · exact hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
                · filter_upwards with ξ
                  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
                  exact (hdet T y π ξ).2.2
              have hi : Integrable (fun p : π.Ξ × Outcome K Θ =>
                  totalPen (zIdeal R P U T y) (π.path p.1 p.2 T) p.2) (π.law R P y) :=
                (integrable_prod_iff hm.aestronglyMeasurable).2
                  ⟨Filter.Eventually.of_forall (fun ξ => (hdet T y π ξ).1), hgi⟩
              refine ⟨hi, ?_⟩
              rw [Policy.law, integral_prod _ hi]
              simp_rw [fun ξ => (hdet T y π ξ).2.1]
              simp
            let enum : ℕ → Fin K := fun n => if hn : n < K then ⟨n, hn⟩ else 0
            have hexbest (n : ℕ) (y' : Fin K → Y) :
                ∃ k : ℕ, qval n y' (enum k) = Vstar R P U (n + 1) y' := by
              obtain ⟨a, ha⟩ := harg n y'
              refine ⟨a, ?_⟩
              simpa only [enum, dif_pos a.isLt, Fin.eta, hqeq] using ha
            let best : ℕ → (Fin K → Y) → Fin K := fun n y' => enum (Nat.find (hexbest n y'))
            have hbest (n : ℕ) (y' : Fin K → Y) : qval n y' (best n y') = Vstar R P U (n + 1) y' :=
              Nat.find_spec (hexbest n y')
            have hbestmeas (n : ℕ) : Measurable (best n) := by
              apply (measurable_of_countable enum).comp
              exact measurable_find (hexbest n) (fun k => measurableSet_eq_fun (hqmeas n (enum k)) (hVmeas (n + 1)))
            let advance : Fin K × ((Fin K → Y) × ℝ) → (Fin K → Y) :=
              fun p => Function.update p.2.1 p.1 (U p.1 (p.2.1 p.1) p.2.2)
            have hadvance : Measurable advance := by
              apply measurable_from_prod_countable_right
              intro a
              exact hup a
            let B : (n : ℕ) → (Fin n → ℝ) → (Fin K → Y) := fun n =>
              Nat.rec (motive := fun n => (Fin n → ℝ) → (Fin K → Y)) (fun _ => y)
                (fun n rec rs =>
                  advance (best (T - n - 1) (rec (fun i => rs i.castSucc)),
                    (rec (fun i => rs i.castSucc), rs (Fin.last n)))) n
            have hBmeas (n : ℕ) : Measurable (B n) := by
              induction n with
              | zero => exact measurable_const
              | succ n ih =>
                have hi : Measurable (fun rs : Fin (n + 1) → ℝ => B n (fun i => rs i.castSucc)) :=
                  ih.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc))
                exact hadvance.comp (((hbestmeas _).comp hi).prodMk (hi.prodMk (measurable_pi_apply (Fin.last n))))
            let πopt : Policy K :=
              { Ξ := Unit
                ρ := Measure.dirac ()
                act := fun n _ rs => best (T - n - 1) (B n rs)
                meas := fun n => (hbestmeas _).comp ((hBmeas n).comp measurable_snd) }
            have hcountsnoc {N : ℕ} (s : Fin N → Fin K) (a : Fin K) (n : ℕ) (hn : n ≤ N) (b : Fin K) :
                count (Fin.snoc (α := fun _ => Fin K) s a) n b = count s n b := by
              unfold count
              symm
              refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hi
              · intro i _ j _ hh
                exact Fin.castSucc_injective N hh
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hjN : (j : ℕ) < N := by omega
                refine ⟨⟨j, hjN⟩, ?_, by apply Fin.ext; rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hj.1, ?_⟩
                have he : j = (⟨j, hjN⟩ : Fin N).castSucc := by apply Fin.ext; rfl
                rw [he, Fin.snoc_castSucc] at hj
                exact hj.2
            have hcountlast {N : ℕ} (s : Fin N → Fin K) (a b : Fin K) :
                count (Fin.snoc (α := fun _ => Fin K) s a) (N + 1) b = count s N b + if a = b then 1 else 0 := by
              simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
              congr 1
              · apply Finset.sum_congr rfl
                intro i _
                simp [i.isLt, show (i : ℕ) < N + 1 by omega]
              · simp
            have hrewprefix {N : ℕ} (s : Fin N → Fin K) (a : Fin K) (ω : Outcome K Θ) (i : Fin N) :
                rew (Fin.snoc (α := fun _ => Fin K) s a) i.castSucc ω = rew s i ω := by
              simp only [rew, Fin.snoc_castSucc, Fin.val_castSucc, hcountsnoc s a i (by omega)]
            have hbeliefsnoc {N : ℕ} (y' : Fin K → Y) (s : Fin N → Fin K) (a : Fin K) (ω : Outcome K Θ) :
                ybel U y' (Fin.snoc (α := fun _ => Fin K) s a) (N + 1) ω =
                  Function.update (ybel U y' s N ω) a (U a (ybel U y' s N ω a) ((ω a).2 (count s N a))) := by
              funext b
              by_cases hba : b = a
              · subst b
                simp [ybel, hcountlast, yseq]
              · simp [ybel, hcountlast, hba, Ne.symm hba]
            have hBpath (ω : Outcome K Θ) (n : ℕ) :
                B n (fun i => rew (πopt.path () ω n) i ω) = ybel U y (πopt.path () ω n) n ω := by
              induction n with
              | zero =>
                change y = _
                exact (hbzeroall y (πopt.path () ω 0) ω).symm
              | succ n ih =>
                have hr : (fun i : Fin n => rew (πopt.path () ω (n + 1)) i.castSucc ω) =
                    (fun i => rew (πopt.path () ω n) i ω) := by
                  funext i
                  exact hrewprefix _ _ ω i
                change advance (best (T - n - 1) (B n (fun i => rew (πopt.path () ω (n + 1)) i.castSucc ω)),
                  (B n (fun i => rew (πopt.path () ω (n + 1)) i.castSucc ω),
                    rew (πopt.path () ω (n + 1)) (Fin.last n) ω)) = _
                rw [hr, ih]
                have ha : πopt.act n () (fun i => rew (πopt.path () ω n) i ω) =
                    best (T - n - 1) (ybel U y (πopt.path () ω n) n ω) := by
                  change best _ (B n _) = _
                  rw [ih]
                rw [Policy.path, hbeliefsnoc, ha]
                dsimp only [advance]
                simp only [rew, Fin.snoc_last, Fin.val_last, hcountsnoc _ _ n le_rfl]
            have hpathprefix (π : Policy K) (ξ : π.Ξ) (ω : Outcome K Θ) :
                ∀ N n (hn : n ≤ N) (i : Fin n), π.path ξ ω N ⟨i, by omega⟩ = π.path ξ ω n i := by
              intro N
              induction N with
              | zero =>
                intro n hn i
                have hn0 : n = 0 := by omega
                subst n
                exact i.elim0
              | succ N ih =>
                intro n hn i
                by_cases he : n = N + 1
                · subst n
                  rfl
                · have hn' : n ≤ N := by omega
                  change Fin.snoc (α := fun _ => Fin K) (π.path ξ ω N) _ (Fin.castSucc ⟨i, by omega⟩) = _
                  rw [Fin.snoc_castSucc]
                  exact ih n hn' i
            have hcountpath (π : Policy K) (ξ : π.Ξ) (ω : Outcome K Θ) (N n : ℕ) (hn : n ≤ N) (a : Fin K) :
                count (π.path ξ ω N) n a = count (π.path ξ ω n) n a := by
              unfold count
              symm
              refine Finset.card_bij (fun i _ => (⟨i, by omega⟩ : Fin N)) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨i.isLt, by rw [hpathprefix π ξ ω N n hn i]; exact hi.2⟩
              · intro i _ j _ hh
                exact Fin.ext (Fin.mk.inj hh)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hi.1, by rw [← hpathprefix π ξ ω N n hn ⟨i, hi.1⟩]; exact hi.2⟩
            have hgreedy (ω : Outcome K Θ) (t : Fin T) :
                qval (T - (t : ℕ) - 1) (ybel U y (πopt.path () ω T) t ω) ((πopt.path () ω T) t) =
                  Vstar R P U (T - (t : ℕ)) (ybel U y (πopt.path () ω T) t ω) := by
              have hb : ybel U y (πopt.path () ω T) t ω = ybel U y (πopt.path () ω t) t ω := by
                funext a
                simp only [ybel, hcountpath πopt () ω T t (by omega) a]
              have ha : πopt.path () ω T t = best (T - (t : ℕ) - 1) (ybel U y (πopt.path () ω t) t ω) := by
                have hp := hpathprefix πopt () ω T ((t : ℕ) + 1) (by omega) (Fin.last t)
                have hn : (⟨↑(Fin.last (t : ℕ)), by omega⟩ : Fin T) = t := by apply Fin.ext; rfl
                rw [hn] at hp
                rw [hp]
                simp only [Policy.path, Fin.snoc_last]
                change best _ (B _ _) = _
                rw [hBpath]
              rw [hb, ha]
              have hn : T - (t : ℕ) - 1 + 1 = T - (t : ℕ) := by omega
              simpa only [hn] using hbest (T - (t : ℕ) - 1) (ybel U y (πopt.path () ω t) t ω)
            have hoptpoint (ω : Outcome K Θ) :
                πopt.totalReward T () ω - totalPen (zIdeal R P U T y) (πopt.path () ω T) ω = Vstar R P U T y := by
              rw [Policy.totalReward, totalPen, ← Finset.sum_sub_distrib, ← htelV (πopt.path () ω T) ω]
              apply Finset.sum_congr rfl
              intro t _
              rw [hzrewrite, hgreedy]
              ring
            have hopt : V R P πopt T y = Vstar R P U T y := by
              have he : (fun p : πopt.Ξ × Outcome K Θ => πopt.totalReward T p.1 p.2 -
                  totalPen (zIdeal R P U T y) (πopt.path p.1 p.2 T) p.2) = fun _ => Vstar R P U T y := by
                funext p
                have hp : p.1 = () := Subsingleton.elim _ _
                simpa only [hp] using hoptpoint p.2
              have hπprob : IsProbabilityMeasure (πopt.law R P y) := by unfold Policy.law; infer_instance
              letI := hπprob
              have hh := congrArg (fun f => ∫ p, f p ∂(πopt.law R P y)) he
              rw [integral_sub (hpolint πopt) (hfeas πopt).1, (hfeas πopt).2, sub_zero, integral_const] at hh
              simpa only [probReal_univ, one_smul, V] using hh
            have hstrong : W R P (zIdeal R P U T y) T y = Vstar R P U T y := by
              apply le_antisymm
              · have hh (ω : Outcome K Θ) : innerVal (zIdeal R P U T y) T ω ≤ Vstar R P U T y := by
                  unfold innerVal
                  apply Finset.sup'_le
                  intro s _
                  simp_rw [hpay]
                  exact hupper s ω
                have hi := integral_mono (hinnerint _ hfeas) (integrable_const (Vstar R P U T y)) hh
                simpa only [W, integral_const, probReal_univ, one_smul] using hi
              · rw [← hopt]
                exact hweak _ hfeas πopt
            refine ⟨?_, hfeas, hstrong, ?_⟩
            · intro z hz
              exact ⟨hinnerint z hz, hweak z hz, by rw [← hopt]; exact hweak z hz πopt⟩
            · refine ⟨?_, ?_⟩
              · rintro _ ⟨π, rfl⟩
                rw [← hstrong]
                exact hweak _ hfeas π
              · intro b hb
                rw [← hopt]
                exact hb ⟨πopt, rfl⟩
          )
