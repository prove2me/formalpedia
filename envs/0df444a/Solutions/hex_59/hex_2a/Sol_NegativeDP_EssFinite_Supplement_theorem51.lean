-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem51
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:58.012058+00:00
-- url     : https://prove2.me/submissions/6ff52078-0f87-4cda-a2ba-953c71585a4c

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 5.1 (p. 879), discounted case (first conjunct) and positive bounded case (second
conjunct), on `M(S)` = bounded Borel functions:
(a) `T` is monotone; (b) `T(u + c) = Tu + βc`; (c) `T(supⱼ uⱼ) ≥ supⱼ Tuⱼ` (for `supⱼ uⱼ ∈ M(S)`);
(d) `uⱼ ↓ u` implies `Tuⱼ ↓ Tu`, and `uⱼ ↑ u` implies `Tuⱼ ↑ Tu`;
(e) D: `‖Tu − Tv‖ ≤ β‖u − v‖`; P: `u ≥ 0` implies `Tu ≥ 0`;
(f) `TI(π) = I(f, π)` for every policy `π`, and `TI(f^(∞)) = I(f^(∞)) = lim Tⁿ0`;
(g) for a Markov `π = {f₁, f₂, …}`, `Iₙ(π, v) = T₁ ⋯ Tₙ v` (right fold over the rules
`m 0, …, m (n - 1)`). The negative case is the published `NegativeDP.Stationary.theorem51a`,
`theorem51bce`, `theorem51d`, `theorem51f` and `theorem51g`. -/
theorem solution :
    (∀ (P : Problem S A) (f : {g : S → A // Measurable g}),
      (∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, T P f u s ≤ T P f v s) ∧
      (∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, T P f (fun t => u t + c) s = T P f u s + P.β * c) ∧
      (∀ uj : ℕ → S → ℝ, (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) →
        ∀ s, (⨆ j, T P f (uj j) s) ≤ T P f (fun t => ⨆ j, uj j t) s) ∧
      (∀ (uj : ℕ → S → ℝ) (u : S → ℝ), (∀ j, IsBM (uj j)) → IsBM u →
        ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, Antitone (fun j => T P f (uj j) s) ∧
            Tendsto (fun j => T P f (uj j) s) atTop (𝓝 (T P f u s))) ∧
        ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, Monotone (fun j => T P f (uj j) s) ∧
            Tendsto (fun j => T P f (uj j) s) atTop (𝓝 (T P f u s)))) ∧
      (∀ u v : S → ℝ, IsBM u → IsBM v →
        supNorm (fun s => T P f u s - T P f v s) ≤ P.β * supNorm (fun s => u s - v s)) ∧
      ((∀ π : Plan (S := S) (A := A), ∀ s, T P f (I P π) s = I P (prefixPlan f π) s) ∧
        (∀ s, T P f (I P (stationary f).toPlan) s = I P (stationary f).toPlan s) ∧
        ∀ s, Tendsto (fun n => (T P f)^[n] 0 s) atTop (𝓝 (I P (stationary f).toPlan s))) ∧
      (∀ (m : MarkovPlan S A) (n : ℕ) (v : S → ℝ), IsBM v →
        ∀ s, Disc.In P m.toPlan n v s = (List.range n).foldr (fun k w => T P (m k) w) v s)) ∧
    (∀ (P : Pos.Problem S A) (f : {g : S → A // Measurable g}),
      (∀ u v : S → ℝ, IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, Pos.T P f u s ≤ Pos.T P f v s) ∧
      (∀ (u : S → ℝ) (c : ℝ), IsBM u → ∀ s, Pos.T P f (fun t => u t + c) s = Pos.T P f u s + c) ∧
      (∀ uj : ℕ → S → ℝ, (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) →
        ∀ s, (⨆ j, Pos.T P f (uj j) s) ≤ Pos.T P f (fun t => ⨆ j, uj j t) s) ∧
      (∀ (uj : ℕ → S → ℝ) (u : S → ℝ), (∀ j, IsBM (uj j)) → IsBM u →
        ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, Antitone (fun j => Pos.T P f (uj j) s) ∧
            Tendsto (fun j => Pos.T P f (uj j) s) atTop (𝓝 (Pos.T P f u s))) ∧
        ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
          ∀ s, Monotone (fun j => Pos.T P f (uj j) s) ∧
            Tendsto (fun j => Pos.T P f (uj j) s) atTop (𝓝 (Pos.T P f u s)))) ∧
      (∀ u : S → ℝ, IsBM u → (∀ s, 0 ≤ u s) → ∀ s, 0 ≤ Pos.T P f u s) ∧
      ((∀ π : Plan (S := S) (A := A), ∀ s, Pos.T P f (Pos.I P π) s = Pos.I P (prefixPlan f π) s) ∧
        (∀ s, Pos.T P f (Pos.I P (stationary f).toPlan) s = Pos.I P (stationary f).toPlan s) ∧
        ∀ s, Tendsto (fun n => (Pos.T P f)^[n] 0 s) atTop (𝓝 (Pos.I P (stationary f).toPlan s))) ∧
      (∀ (m : MarkovPlan S A) (n : ℕ) (v : S → ℝ), IsBM v →
        ∀ s, Pos.In P m.toPlan n v s = (List.range n).foldr (fun k w => Pos.T P (m k) w) v s)) := by
          set_option maxHeartbeats 0 in
            set_option backward.isDefEq.respectTransparency false in
              classical
              have intB : ∀ {X : Type _} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
                  (u : X → ℝ), IsBM u → Integrable u μ := by
                intro X _ μ _ u hu
                obtain ⟨C, hC⟩ := hu.2
                exact Integrable.of_bound hu.1.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
              have boundInt : ∀ {X : Type _} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
                  (u : X → ℝ) (C : ℝ), (∀ x, |u x| ≤ C) → |∫ x, u x ∂μ| ≤ C := by
                intro X _ μ _ u C hC
                simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
                  (norm_integral_le_of_norm_le_const (μ := μ) (f := u)
                    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x)))
              have bmInt : ∀ {X Y : Type _} [MeasurableSpace X] [MeasurableSpace Y]
                  (κ : Kernel X Y) [IsMarkovKernel κ] (w : X × Y → ℝ),
                  IsBM w → IsBM (fun x => ∫ y, w (x,y) ∂κ x) := by
                intro X Y _ _ κ _ w hw
                refine ⟨hw.1.stronglyMeasurable.integral_kernel_prod_right'.measurable, ?_⟩
                obtain ⟨C, hC⟩ := hw.2
                exact ⟨C, fun x => boundInt (κ x) (fun y => w (x,y)) C (fun y => hC (x,y))⟩
              have snocM : ∀ n, Measurable (fun x : (Hist S A n × A) × S =>
                  NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2) := by
                intro n
                unfold NegativeDP.Switching.Hist.snoc
                fun_prop
              letI (n : ℕ) : MeasurableSingletonClass (Hist S A n) :=
                inferInstanceAs (MeasurableSingletonClass ((Fin n → S × A) × S))
              letI (P : Problem S A) (n : ℕ) : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                letI := P.q_markov
                unfold DiscountedDP.Stationary.nextKernel
                infer_instance
              have hprob : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                  IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π s n) := by
                intro P π s n
                letI := P.q_markov
                induction n with
                | zero => exact Measure.dirac.isProbabilityMeasure
                | succ n ih =>
                  letI := π.κ_markov n
                  letI := ih
                  simp only [DiscountedDP.Stationary.historyLaw]
                  apply Measure.isProbabilityMeasure_map (snocM n).aemeasurable
              have nextEq : ∀ (P : Problem S A) n (ha : Hist S A n × A),
                  DiscountedDP.Stationary.nextKernel P n ha = P.q (ha.1.2, ha.2) := by
                intro P n ha
                simp [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap]
              have hrec : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n
                  (w : Hist S A (n+1) → ℝ), IsBM w →
                  (∫ h, w h ∂DiscountedDP.Stationary.historyLaw P π s (n+1)) =
                  ∫ h, ∫ a, ∫ t, w (NegativeDP.Switching.Hist.snoc h a t)
                    ∂P.q (h.2,a) ∂π.κ n h ∂DiscountedDP.Stationary.historyLaw P π s n := by
                intro P π s n w hw
                letI := P.q_markov
                letI := π.κ_markov n
                letI := hprob P π s n
                have hw' : IsBM (fun x : (Hist S A n × A) × S =>
                    w (NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)) :=
                  ⟨hw.1.comp (snocM n), hw.2.imp (fun C hC x => hC _)⟩
                change (∫ h, w h ∂Measure.map
                  (fun x : (Hist S A n × A) × S => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)
                  ((DiscountedDP.Stationary.historyLaw P π s n).compProd (π.κ n) |>.compProd
                    (DiscountedDP.Stationary.nextKernel P n))) = _
                rw [integral_map (snocM n).aemeasurable hw.1.aestronglyMeasurable,
                  Measure.integral_compProd (intB _ _ hw')]
                have hb : IsBM (fun ha : Hist S A n × A =>
                    ∫ t, w (NegativeDP.Switching.Hist.snoc ha.1 ha.2 t)
                      ∂DiscountedDP.Stationary.nextKernel P n ha) :=
                  bmInt (DiscountedDP.Stationary.nextKernel P n) _ hw'
                rw [Measure.integral_compProd (intB _ _ hb)]
                simp_rw [nextEq]
              have stepBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n
                  (w : Hist S A (n+1) → ℝ), IsBM w →
                  IsBM (fun h : Hist S A n => ∫ a, ∫ t,
                    w (NegativeDP.Switching.Hist.snoc h a t) ∂P.q (h.2,a) ∂π.κ n h) := by
                intro P π n w hw
                letI := P.q_markov
                letI := π.κ_markov n
                have hw' : IsBM (fun x : (Hist S A n × A) × S =>
                    w (NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)) :=
                  ⟨hw.1.comp (snocM n), hw.2.imp (fun C hC x => hC _)⟩
                have hb := bmInt (DiscountedDP.Stationary.nextKernel P n) _ hw'
                simp_rw [nextEq] at hb
                refine ⟨hb.1.stronglyMeasurable.integral_kernel_prod_right'.measurable, ?_⟩
                obtain ⟨C,hC⟩ := hb.2
                refine ⟨C, fun h => ?_⟩
                simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
                  (norm_integral_le_of_norm_le_const (μ := π.κ n h)
                    (f := fun a => ∫ t, w (NegativeDP.Switching.Hist.snoc h a t) ∂P.q (h.2,a))
                    (Filter.Eventually.of_forall (fun a => by simpa only [Real.norm_eq_abs] using hC (h,a))))
              have histBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n
                  (w : Hist S A n → ℝ), IsBM w →
                  IsBM (fun s => ∫ h, w h ∂DiscountedDP.Stationary.historyLaw P π s n) := by
                intro P π n
                induction n with
                | zero =>
                  intro w hw
                  have hm : Measurable (fun s : S => (((fun i : Fin 0 => Fin.elim0 i),s) : Hist S A 0)) := by
                    exact measurable_const.prodMk measurable_id
                  have he : ∀ s, (∫ h, w h ∂DiscountedDP.Stationary.historyLaw P π s 0) =
                      w (((fun i : Fin 0 => Fin.elim0 i),s) : Hist S A 0) := by
                    intro s
                    exact integral_dirac' _ _ hw.1.stronglyMeasurable
                  simp_rw [he]
                  exact
                    (show IsBM (fun s => w (((fun i : Fin 0 => Fin.elim0 i),s) : Hist S A 0)) from
                      ⟨hw.1.comp hm, hw.2.imp (fun C hC s => hC _)⟩)
                | succ n ih =>
                  intro w hw
                  simpa only [hrec P π _ n w hw] using ih _ (stepBM P π n w hw)
              have snocEq : ∀ n (h : Hist S A n) a t,
                  NegativeDP.Switching.Hist.snoc h a t = (Fin.snoc (α := fun _ => S × A) h.1 (h.2,a),t) := by
                intro n h a t
                simp [NegativeDP.Switching.Hist.snoc, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv, Fin.insertNth_last']
              have tailSnoc : ∀ n (h : Hist S A (n+1)) a t,
                  NegativeDP.Stationary.Hist.tail (NegativeDP.Switching.Hist.snoc h a t) =
                    NegativeDP.Switching.Hist.snoc (NegativeDP.Stationary.Hist.tail h) a t := by
                intro n h a t
                rw [snocEq, snocEq]
                unfold NegativeDP.Stationary.Hist.tail
                change ((fun i : Fin (n+1) => Fin.snoc (α := fun _ => S × A) h.1 (h.2,a) i.succ),t) = (Fin.snoc (α := fun _ => S × A) (fun i : Fin n => h.1 i.succ) (h.2,a),t)
                congr 1
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp [NegativeDP.Stationary.Hist.tail]
                · simp [NegativeDP.Stationary.Hist.tail, ← Fin.castSucc_succ]
              have prefHist : ∀ (P : Problem S A) (f : {g : S → A // Measurable g})
                  (π : Plan (S := S) (A := A)) n (w : Hist S A n → ℝ), IsBM w → ∀ s,
                  (∫ h, w (NegativeDP.Stationary.Hist.tail h)
                    ∂DiscountedDP.Stationary.historyLaw P (prefixPlan f π) s (n+1)) =
                  ∫ t, ∫ h, w h ∂DiscountedDP.Stationary.historyLaw P π t n ∂P.q (s,f.1 s) := by
                intro P f π n
                induction n with
                | zero =>
                  intro w hw s
                  have hw' : IsBM (fun h : Hist S A 1 => w (NegativeDP.Stationary.Hist.tail h)) :=
                    ⟨hw.1.comp (NegativeDP.Stationary.Hist.measurable_tail 0),
                      hw.2.imp (fun C hC h => hC _)⟩
                  rw [hrec P (prefixPlan f π) s 0 _ hw']
                  have he : ∀ t, (∫ h, w h ∂DiscountedDP.Stationary.historyLaw P π t 0) =
                      w (((fun i : Fin 0 => Fin.elim0 i),t) : Hist S A 0) := by
                    intro t
                    exact integral_dirac' _ _ hw.1.stronglyMeasurable
                  simp_rw [he]
                  change (∫ h : Hist S A 0, ∫ a, ∫ t, w (NegativeDP.Stationary.Hist.tail
                    (NegativeDP.Switching.Hist.snoc h a t)) ∂P.q (h.2,a)
                    ∂Measure.dirac (f.1 h.2) ∂Measure.dirac (((fun i : Fin 0 => Fin.elim0 i),s) : Hist S A 0)) = _
                  erw [integral_dirac, integral_dirac]
                  apply integral_congr_ae
                  filter_upwards with t
                  congr 1
                | succ n ih =>
                  intro w hw s
                  have hw' : IsBM (fun h : Hist S A (n+2) => w (NegativeDP.Stationary.Hist.tail h)) :=
                    ⟨hw.1.comp (NegativeDP.Stationary.Hist.measurable_tail (n+1)),
                      hw.2.imp (fun C hC h => hC _)⟩
                  rw [hrec P (prefixPlan f π) s (n+1) _ hw']
                  have he : (fun h : Hist S A (n+1) => ∫ a, ∫ t,
                      w (NegativeDP.Stationary.Hist.tail (NegativeDP.Switching.Hist.snoc h a t))
                        ∂P.q (h.2,a) ∂(prefixPlan f π).κ (n+1) h) =
                      (fun h => (fun h' : Hist S A n => ∫ a, ∫ t,
                        w (NegativeDP.Switching.Hist.snoc h' a t) ∂P.q (h'.2,a) ∂π.κ n h')
                          (NegativeDP.Stationary.Hist.tail h)) := by
                    funext h
                    simp only [prefixPlan, Kernel.comap_apply, tailSnoc]
                    rfl
                  rw [he, ih _ (stepBM P π n w hw)]
                  apply integral_congr_ae
                  filter_upwards with t
                  exact (hrec P π t n w hw).symm
              let rewardH (P : Problem S A) (n : ℕ) (h : Hist S A (n+1)) : ℝ :=
                P.r ((h.1 (Fin.last n)).1, (h.1 (Fin.last n)).2, h.2)
              have rewardBM : ∀ (P : Problem S A) n, IsBM (rewardH P n) := by
                intro P n
                refine ⟨P.r_measurable.comp ?_, ?_⟩
                · fun_prop
                · exact P.r_bounded.imp (fun C hC h => hC _)
              have stageHist : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                  DiscountedDP.Stationary.stageReward P π s n =
                  ∫ h, rewardH P n h ∂DiscountedDP.Stationary.historyLaw P π s (n+1) := by
                intro P π s n
                change (∫ x, P.r (x.1.1.2,x.1.2,x.2) ∂DiscountedDP.Stationary.stageLaw P π s n) =
                  ∫ h, rewardH P n h ∂Measure.map
                    (fun x : (Hist S A n × A) × S => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)
                    (DiscountedDP.Stationary.stageLaw P π s n)
                rw [integral_map (snocM n).aemeasurable (rewardBM P n).1.aestronglyMeasurable]
                simp only [rewardH, snocEq, Fin.snoc_last]
              have stageRec : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n,
                  DiscountedDP.Stationary.stageReward P π s n =
                  ∫ h, ∫ a, ∫ t, P.r (h.2,a,t) ∂P.q (h.2,a) ∂π.κ n h
                    ∂DiscountedDP.Stationary.historyLaw P π s n := by
                intro P π s n
                rw [stageHist, hrec P π s n _ (rewardBM P n)]
                simp only [rewardH, snocEq, Fin.snoc_last]
              have stageInnerBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n,
                  IsBM (fun h : Hist S A n => ∫ a, ∫ t, P.r (h.2,a,t) ∂P.q (h.2,a) ∂π.κ n h) := by
                intro P π n
                simpa only [rewardH, snocEq, Fin.snoc_last] using stepBM P π n _ (rewardBM P n)
              have stageBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n,
                  IsBM (fun s => DiscountedDP.Stationary.stageReward P π s n) := by
                intro P π n
                simpa only [stageHist] using histBM P π (n+1) _ (rewardBM P n)
              have stageBound : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) s n C,
                  (∀ x, |P.r x| ≤ C) → |DiscountedDP.Stationary.stageReward P π s n| ≤ C := by
                intro P π s n C hC
                letI := hprob P π s (n+1)
                rw [stageHist]
                simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
                  (norm_integral_le_of_norm_le_const
                    (μ := DiscountedDP.Stationary.historyLaw P π s (n+1)) (f := rewardH P n)
                    (Filter.Eventually.of_forall (fun h => by simpa only [Real.norm_eq_abs] using (hC
                      ((h.1 (Fin.last n)).1,(h.1 (Fin.last n)).2,h.2)))))
              have prefStage : ∀ (P : Problem S A) (f : {g : S → A // Measurable g})
                  (π : Plan (S := S) (A := A)) s n,
                  DiscountedDP.Stationary.stageReward P (prefixPlan f π) s (n+1) =
                  ∫ t, DiscountedDP.Stationary.stageReward P π t n ∂P.q (s,f.1 s) := by
                intro P f π s n
                rw [stageRec P (prefixPlan f π) s (n+1)]
                change (∫ h, (fun h' : Hist S A n => ∫ a, ∫ t, P.r (h'.2,a,t)
                  ∂P.q (h'.2,a) ∂π.κ n h') (NegativeDP.Stationary.Hist.tail h)
                  ∂DiscountedDP.Stationary.historyLaw P (prefixPlan f π) s (n+1)) = _
                rw [prefHist P f π n _ (stageInnerBM P π n)]
                simp only [stageRec]
              have firstStage : ∀ (P : Problem S A) (f : {g : S → A // Measurable g})
                  (π : Plan (S := S) (A := A)) s,
                  DiscountedDP.Stationary.stageReward P (prefixPlan f π) s 0 =
                  ∫ t, P.r (s,f.1 s,t) ∂P.q (s,f.1 s) := by
                intro P f π s
                rw [stageRec]
                change (∫ h : Hist S A 0, ∫ a, ∫ t, P.r (h.2,a,t) ∂P.q (h.2,a)
                  ∂Measure.dirac (f.1 h.2) ∂Measure.dirac (((fun i : Fin 0 => Fin.elim0 i),s) : Hist S A 0)) = _
                erw [integral_dirac, integral_dirac]
              have bmZero : IsBM (0 : S → ℝ) := ⟨measurable_const, ⟨0, by simp⟩⟩
              have bmAdd : ∀ u v : S → ℝ, IsBM u → IsBM v → IsBM (fun s => u s + v s) := by
                intro u v hu hv
                obtain ⟨C,hC⟩ := hu.2
                obtain ⟨D,hD⟩ := hv.2
                exact ⟨hu.1.add hv.1, ⟨C+D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩⟩
              have bmMul : ∀ (c : ℝ) (u : S → ℝ), IsBM u → IsBM (fun s => c * u s) := by
                intro c u hu
                obtain ⟨C,hC⟩ := hu.2
                refine ⟨measurable_const.mul hu.1, ⟨|c| *C, fun s => ?_⟩⟩
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)
              have bmSum : ∀ (t : Finset ℕ) (w : ℕ → S → ℝ), (∀ j, IsBM (w j)) →
                  IsBM (fun s => ∑ j ∈ t, w j s) := by
                intro t w hw
                induction t using Finset.induction_on with
                | empty => exact ⟨by simpa only [Finset.sum_empty] using (measurable_const : Measurable (fun _ : S => (0 : ℝ))), ⟨0, by simp⟩⟩
                | @insert j t hj ih => simpa [Finset.sum_insert hj] using bmAdd _ _ (hw j) ih
              have intS : ∀ (μ : Measure S) [IsProbabilityMeasure μ] (u : S → ℝ), IsBM u → Integrable u μ := by
                intro μ _ u hu
                obtain ⟨C,hC⟩ := hu.2
                exact Integrable.of_bound hu.1.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
              have rBM : ∀ (P : Problem S A) s a, IsBM (fun t => P.r (s,a,t)) := by
                intro P s a
                exact ⟨P.r_measurable.comp (by fun_prop), P.r_bounded.imp (fun C hC t => hC _)⟩
              let op (P : Problem S A) (b : ℝ) (f : {g : S → A // Measurable g})
                  (u : S → ℝ) (s : S) := ∫ t, P.r (s,f.1 s,t) + b * u t ∂P.q (s,f.1 s)
              have opBM : ∀ (P : Problem S A) b f u, IsBM u → IsBM (op P b f u) := by
                intro P b f u hu
                have hf := f.2
                letI := P.q_markov
                let κ : Kernel S S := P.q.comap (fun s => (s,f.1 s)) (measurable_id.prodMk f.2)
                have hw : IsBM (fun x : S × S => P.r (x.1,f.1 x.1,x.2) + b*u x.2) := by
                  obtain ⟨C,hC⟩ := P.r_bounded
                  obtain ⟨D,hD⟩ := hu.2
                  refine ⟨(P.r_measurable.comp (by fun_prop)).add (measurable_const.mul (hu.1.comp measurable_snd)),
                    ⟨C+|b| *D, fun x => ?_⟩⟩
                  calc
                    _ ≤ |P.r (x.1,f.1 x.1,x.2)| + |b*u x.2| := abs_add_le _ _
                    _ ≤ C + |b| *D := by rw [abs_mul]; exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _))
                refine ⟨hw.1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ) |>.measurable, ?_⟩
                obtain ⟨C,hC⟩ := hw.2
                exact ⟨C, fun s => boundInt (κ s) _ C (fun t => hC (s,t))⟩
              have opSplit : ∀ (P : Problem S A) b f u, IsBM u → ∀ s,
                  op P b f u s = (∫ t, P.r (s,f.1 s,t) ∂P.q (s,f.1 s)) +
                    b * ∫ t, u t ∂P.q (s,f.1 s) := by
                intro P b f u hu s
                letI := P.q_markov
                exact (integral_add (intS _ _ (rBM P s (f.1 s))) (intS _ _ (bmMul b u hu))).trans
                  (by rw [integral_const_mul])
              let fin (P : Problem S A) (b : ℝ) (π : Plan (S := S) (A := A)) (n : ℕ)
                  (v : S → ℝ) (s : S) :=
                (∑ j ∈ Finset.range n, b^j * DiscountedDP.Stationary.stageReward P π s j) +
                  b^n * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P π s n
              have terminalBM : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) n v, IsBM v →
                  IsBM (fun s => ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P π s n) := by
                intro P π n v hv
                exact histBM P π n _ ⟨hv.1.comp measurable_snd, hv.2.imp (fun C hC h => hC h.2)⟩
              have finBM : ∀ (P : Problem S A) b π n v, IsBM v → IsBM (fin P b π n v) := by
                intro P b π n v hv
                exact bmAdd _ _ (bmSum _ _ (fun j => bmMul _ _ (stageBM P π j)))
                  (bmMul _ _ (terminalBM P π n v hv))
              have finZero : ∀ (P : Problem S A) b π v, fin P b π 0 v = v := by
                intro P b π v
                funext s
                dsimp [fin]
                simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add,
                  DiscountedDP.Stationary.historyLaw]
                erw [integral_dirac]
              have finPrefix : ∀ (P : Problem S A) b f π n v, IsBM v → ∀ s,
                  fin P b (prefixPlan f π) (n+1) v s = op P b f (fin P b π n v) s := by
                intro P b f π n v hv s
                letI := P.q_markov
                have hv' : IsBM (fun h : Hist S A n => v h.2) :=
                  ⟨hv.1.comp measurable_snd, hv.2.imp (fun C hC h => hC _)⟩
                have ht := prefHist P f π n _ hv' s
                change (∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P (prefixPlan f π) s (n+1)) = _ at ht
                rw [opSplit P b f _ (finBM P b π n v hv)]
                dsimp only [fin]
                rw [Finset.sum_range_succ', firstStage, ht]
                simp_rw [prefStage, pow_succ]
                rw [integral_add (intS _ _ (bmSum _ _ (fun j => bmMul _ _ (stageBM P π j))))
                  (intS _ _ (bmMul _ _ (terminalBM P π n v hv))),
                  integral_finset_sum _ (fun j _ => intS _ _ (bmMul _ _ (stageBM P π j)))]
                simp_rw [integral_const_mul]
                simp only [pow_zero, one_mul]
                have hs : (∑ x ∈ Finset.range n, b^x*b * ∫ t, DiscountedDP.Stationary.stageReward P π t x ∂P.q (s,f.1 s)) =
                    b * ∑ x ∈ Finset.range n, b^x * ∫ t, DiscountedDP.Stationary.stageReward P π t x ∂P.q (s,f.1 s) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
                rw [hs]
                ring
              have planExt : ∀ (π σ : Plan (S := S) (A := A)), π.κ = σ.κ → π = σ := by
                intro π σ h
                cases π
                cases σ
                cases h
                rfl
              have markovPrefix : ∀ (m : MarkovPlan S A),
                  prefixPlan (m 0) (DiscountedDP.Stationary.MarkovPlan.toPlan (fun k => m (k+1))) = m.toPlan := by
                intro m
                apply planExt
                funext n
                cases n with
                | zero => rfl
                | succ n => rfl
              have stationaryPrefix : ∀ (f : {g : S → A // Measurable g}),
                  prefixPlan f (stationary f).toPlan = (stationary f).toPlan := by
                intro f
                exact markovPrefix (stationary f)
              have finFold : ∀ (P : Problem S A) b (m : MarkovPlan S A) n v, IsBM v → ∀ s,
                  fin P b m.toPlan n v s = (List.range n).foldr (fun k w => op P b (m k) w) v s := by
                intro P b m n
                induction n generalizing m with
                | zero => intro v hv s; simp only [finZero, List.range_zero, List.foldr_nil]
                | succ n ih =>
                  intro v hv s
                  rw [← markovPrefix m, finPrefix P b (m 0) _ n v hv]
                  have he : fin P b (DiscountedDP.Stationary.MarkovPlan.toPlan (fun k => m (k+1))) n v =
                      (List.range n).foldr (fun k w => op P b (m (k+1)) w) v := by
                    funext t; exact ih _ v hv t
                  rw [he, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
              have finIter : ∀ (P : Problem S A) b f n,
                  fin P b (stationary f).toPlan n 0 = (op P b f)^[n] 0 := by
                intro P b f n
                induction n with
                | zero => exact finZero P b _ _
                | succ n ih =>
                  funext s
                  rw [← stationaryPrefix f, finPrefix P b f _ n 0 bmZero, ih,
                    Function.iterate_succ_apply']
              have opConv : ∀ (P : Problem S A) b (f : {g : S → A // Measurable g}) (uj : ℕ → S → ℝ) (u : S → ℝ),
                  (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, |uj j s| ≤ C) →
                  (∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) → ∀ s,
                  Tendsto (fun j => op P b f (uj j) s) atTop (𝓝 (op P b f u s)) := by
                intro P b f uj u hu hB hlim s
                letI := P.q_markov
                obtain ⟨B,hB⟩ := hB
                obtain ⟨C,hC⟩ := P.r_bounded
                apply tendsto_integral_of_dominated_convergence (fun _ => C + |b| * B)
                · intro j
                  exact ((rBM P s (f.1 s)).1.add (measurable_const.mul (hu j).1)).aestronglyMeasurable
                · exact integrable_const _
                · intro j
                  exact Filter.Eventually.of_forall (fun t => by
                    rw [Real.norm_eq_abs]
                    calc
                      _ ≤ |P.r (s,f.1 s,t)| + |b * uj j t| := abs_add_le _ _
                      _ ≤ C + |b| * B := by
                        rw [abs_mul]
                        exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (hB j t) (abs_nonneg _)))
                · exact Filter.Eventually.of_forall (fun t => tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim t)))
              have returns : ∀ (P : Problem S A) b
                  (V : Plan (S := S) (A := A) → S → ℝ),
                  (∀ π s, Tendsto (fun n => fin P b π n 0 s) atTop (𝓝 (V π s))) →
                  (∃ C : ℝ, ∀ π n s, |fin P b π n 0 s| ≤ C) →
                  ∀ f, (∀ π s, op P b f (V π) s = V (prefixPlan f π) s) ∧
                    (∀ s, op P b f (V (stationary f).toPlan) s = V (stationary f).toPlan s) ∧
                    ∀ s, Tendsto (fun n => (op P b f)^[n] 0 s) atTop (𝓝 (V (stationary f).toPlan s)) := by
                intro P b V hlim hB f
                have hp : ∀ π s, op P b f (V π) s = V (prefixPlan f π) s := by
                  intro π s
                  have h1 := opConv P b f (fun n => fin P b π n 0) (V π)
                    (fun n => finBM P b π n 0 bmZero)
                    (hB.imp (fun C hC n s => hC π n s)) (hlim π) s
                  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := by
                    refine tendsto_atTop.2 (fun k => Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
                    exact hn.trans (Nat.le_succ n)
                  have h2 := (hlim (prefixPlan f π) s).comp hs
                  change Tendsto (fun n => fin P b (prefixPlan f π) (n+1) 0 s) atTop (𝓝 (V (prefixPlan f π) s)) at h2
                  simp only [finPrefix P b f π _ 0 bmZero] at h2
                  exact tendsto_nhds_unique h1 h2
                refine ⟨hp, ?_, ?_⟩
                · intro s
                  simpa only [stationaryPrefix] using hp (stationary f).toPlan s
                · intro s
                  simpa only [finIter] using hlim (stationary f).toPlan s
              have discData : ∀ (P : Problem S A),
                  (∀ π s, Tendsto (fun n => fin P P.β π n 0 s) atTop (𝓝 (I P π s))) ∧
                  (∃ C : ℝ, ∀ π n s, |fin P P.β π n 0 s| ≤ C) := by
                intro P
                obtain ⟨C,hC⟩ := P.r_bounded
                have hg : Summable (fun j : ℕ => P.β^j * C) :=
                  (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C
                have hC0 : 0 ≤ C := by
                  let s : S := Classical.choice inferInstance
                  let a : A := Classical.choice inferInstance
                  exact (abs_nonneg (P.r (s,a,s))).trans (hC _)
                have hbound : ∀ π s j, |P.β^j * DiscountedDP.Stationary.stageReward P π s j| ≤ P.β^j*C := by
                  intro π s j
                  rw [abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg j)]
                  exact mul_le_mul_of_nonneg_left (stageBound P π s j C hC) (pow_nonneg P.β_nonneg j)
                have hsumm : ∀ π s, Summable (fun j : ℕ => P.β^j * DiscountedDP.Stationary.stageReward P π s j) := by
                  intro π s
                  exact hg.of_norm_bounded (fun j => by simpa only [Real.norm_eq_abs] using hbound π s j)
                constructor
                · intro π s
                  simpa only [fin, Pi.zero_apply, integral_zero, mul_zero, add_zero, I] using
                    (hsumm π s).hasSum.tendsto_sum_nat
                · refine ⟨∑' j : ℕ, P.β^j * C, fun π n s => ?_⟩
                  simp only [fin, Pi.zero_apply, integral_zero, mul_zero, add_zero]
                  calc
                    _ ≤ ∑ j ∈ Finset.range n, |P.β^j * DiscountedDP.Stationary.stageReward P π s j| :=
                      Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ j ∈ Finset.range n, P.β^j*C := Finset.sum_le_sum (fun j _ => hbound π s j)
                    _ ≤ ∑' j : ℕ, P.β^j*C := hg.sum_le_tsum _ (fun j _ => mul_nonneg (pow_nonneg P.β_nonneg j) hC0)
              have posData : ∀ (P : Pos.Problem S A),
                  (∀ π s, Tendsto (fun n => fin P.toDisc 1 π n 0 s) atTop (𝓝 (Pos.I P π s))) ∧
                  (∃ C : ℝ, ∀ π n s, |fin P.toDisc 1 π n 0 s| ≤ C) := by
                intro P
                obtain ⟨R,hR0,hR⟩ := P.return_bounded
                have hIE : ∀ π s, P.IE π s ≠ ⊤ := by
                  intro π s
                  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hR π s)
                have hgain : ∀ π s n, P.stageGain π s n ≠ ⊤ := by
                  intro π s n
                  exact ne_top_of_le_ne_top (hIE π s) (ENNReal.le_tsum n)
                have gainReal : ∀ π s n, (P.stageGain π s n).toReal =
                    DiscountedDP.Stationary.stageReward P.toDisc π s n := by
                  intro π s n
                  symm
                  apply integral_eq_lintegral_of_nonneg_ae
                  · exact Filter.Eventually.of_forall (fun x => P.r_nonneg _)
                  · exact (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable
                have hI : ∀ π s, Pos.I P π s =
                    ∑' n, DiscountedDP.Stationary.stageReward P.toDisc π s n := by
                  intro π s
                  dsimp only [Pos.I, Pos.Data.IE]
                  rw [ENNReal.tsum_toReal_eq (hgain π s)]
                  simp_rw [gainReal]
                have hsum : ∀ π s, Summable (fun n => DiscountedDP.Stationary.stageReward P.toDisc π s n) := by
                  intro π s
                  simpa only [gainReal] using ENNReal.summable_toReal (hIE π s)
                have hnonneg : ∀ π s n, 0 ≤ DiscountedDP.Stationary.stageReward P.toDisc π s n := by
                  intro π s n
                  rw [← gainReal]
                  exact ENNReal.toReal_nonneg
                have hIle : ∀ π s, Pos.I P π s ≤ R := by
                  intro π s
                  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR π s)
                  simpa only [Pos.I, ENNReal.toReal_ofReal hR0.le] using ht
                constructor
                · intro π s
                  rw [hI]
                  simpa only [fin, one_pow, one_mul, Pi.zero_apply, integral_zero, add_zero] using
                    (hsum π s).hasSum.tendsto_sum_nat
                · refine ⟨R, fun π n s => ?_⟩
                  simp only [fin, one_pow, one_mul, Pi.zero_apply, integral_zero, add_zero]
                  rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => hnonneg π s j))]
                  exact ((hsum π s).sum_le_tsum _ (fun j _ => hnonneg π s j)).trans (by rw [← hI]; exact hIle π s)
              have bmConst : ∀ c : ℝ, IsBM (fun _ : S => c) := by
                intro c
                exact ⟨measurable_const, ⟨|c|, fun _ => le_rfl⟩⟩
              have opMono : ∀ (P : Problem S A) b, 0 ≤ b → ∀ f (u v : S → ℝ),
                  IsBM u → IsBM v → (∀ s, u s ≤ v s) → ∀ s, op P b f u s ≤ op P b f v s := by
                intro P b hb f u v hu hv huv s
                letI := P.q_markov
                exact integral_mono (intS _ _ (bmAdd _ _ (rBM P s (f.1 s)) (bmMul b u hu)))
                  (intS _ _ (bmAdd _ _ (rBM P s (f.1 s)) (bmMul b v hv)))
                  (fun t => add_le_add le_rfl (mul_le_mul_of_nonneg_left (huv t) hb))
              have opConst : ∀ (P : Problem S A) b f (u : S → ℝ) c, IsBM u → ∀ s,
                  op P b f (fun t => u t + c) s = op P b f u s + b*c := by
                intro P b f u c hu s
                letI := P.q_markov
                rw [opSplit P b f _ (bmAdd u _ hu (bmConst c)), opSplit P b f u hu,
                  integral_add (intS _ u hu) (integrable_const c)]
                simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
                ring
              have opSup : ∀ (P : Problem S A) b, 0 ≤ b → ∀ f (uj : ℕ → S → ℝ),
                  (∀ j, IsBM (uj j)) → (∃ C : ℝ, ∀ j s, uj j s ≤ C) → ∀ s,
                  (⨆ j, op P b f (uj j) s) ≤ op P b f (fun t => ⨆ j, uj j t) s := by
                intro P b hb f uj hu hC s
                obtain ⟨C,hC⟩ := hC
                obtain ⟨B,hB⟩ := (hu 0).2
                have hbd : ∀ t, BddAbove (Set.range (fun j => uj j t)) := by
                  intro t
                  exact ⟨C, fun _ ⟨j,hj⟩ => hj ▸ hC j t⟩
                have hsup : IsBM (fun t => ⨆ j, uj j t) := by
                  refine ⟨Measurable.iSup (fun j => (hu j).1), ⟨max |-B| |C|, fun t => ?_⟩⟩
                  exact abs_le_max_abs_abs ((neg_le_of_abs_le (hB t)).trans (le_ciSup (hbd t) 0))
                    (ciSup_le (fun j => hC j t))
                apply ciSup_le
                intro j
                exact opMono P b hb f _ _ (hu j) hsup (fun t => le_ciSup (hbd t) j) s
              have opLimits : ∀ (P : Problem S A) b, 0 ≤ b → ∀ f (uj : ℕ → S → ℝ) u,
                  (∀ j, IsBM (uj j)) → IsBM u →
                  (((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) → ∀ s,
                    Antitone (fun j => op P b f (uj j) s) ∧
                      Tendsto (fun j => op P b f (uj j) s) atTop (𝓝 (op P b f u s))) ∧
                  ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) → ∀ s,
                    Monotone (fun j => op P b f (uj j) s) ∧
                      Tendsto (fun j => op P b f (uj j) s) atTop (𝓝 (op P b f u s)))) := by
                intro P b hb f uj u hu hU
                obtain ⟨C,hC⟩ := (hu 0).2
                obtain ⟨D,hD⟩ := hU.2
                constructor
                · rintro ⟨hm,hl⟩ s
                  have hbound : ∃ B : ℝ, ∀ j t, |uj j t| ≤ B := by
                    refine ⟨max D C, fun j t => ?_⟩
                    exact (abs_le_max_abs_abs ((show Antitone (fun j => uj j t) from fun i j hij => hm hij t).le_of_tendsto (hl t) j)
                      (hm (Nat.zero_le j) t)).trans (max_le_max (hD t) (hC t))
                  exact ⟨fun i j hij => opMono P b hb f _ _ (hu j) (hu i) (hm hij) s,
                    opConv P b f uj u hu hbound hl s⟩
                · rintro ⟨hm,hl⟩ s
                  have hbound : ∃ B : ℝ, ∀ j t, |uj j t| ≤ B := by
                    refine ⟨max C D, fun j t => ?_⟩
                    exact (abs_le_max_abs_abs (hm (Nat.zero_le j) t)
                      ((show Monotone (fun j => uj j t) from fun i j hij => hm hij t).ge_of_tendsto (hl t) j)).trans
                      (max_le_max (hC t) (hD t))
                  exact ⟨fun i j hij => opMono P b hb f _ _ (hu i) (hu j) (hm hij) s,
                    opConv P b f uj u hu hbound hl s⟩
              have opNorm : ∀ (P : Problem S A) b, 0 ≤ b → ∀ f (u v : S → ℝ),
                  IsBM u → IsBM v → supNorm (fun s => op P b f u s - op P b f v s) ≤
                    b * supNorm (fun s => u s-v s) := by
                intro P b hb f u v hu hv
                letI := P.q_markov
                have huv : IsBM (fun s => u s-v s) := by
                  simpa only [neg_one_mul, sub_eq_add_neg] using bmAdd u _ hu (bmMul (-1) v hv)
                have hbd : BddAbove (Set.range (fun s => |u s-v s|)) := by
                  obtain ⟨C,hC⟩ := huv.2
                  exact ⟨C, fun _ ⟨s,hs⟩ => hs ▸ hC s⟩
                apply ciSup_le
                intro s
                have he : op P b f u s - op P b f v s = b * ∫ t, (u t-v t) ∂P.q (s,f.1 s) := by
                  rw [opSplit P b f u hu, opSplit P b f v hv, integral_sub (intS _ u hu) (intS _ v hv)]
                  ring
                change |op P b f u s - op P b f v s| ≤ b * supNorm (fun s => u s-v s)
                rw [he, abs_mul, abs_of_nonneg hb]
                exact mul_le_mul_of_nonneg_left
                  (boundInt (P.q (s,f.1 s)) (fun t => u t-v t) _ (fun t => le_ciSup hbd t)) hb
              have opPositive : ∀ (P : Pos.Problem S A) f (u : S → ℝ),
                  IsBM u → (∀ s, 0 ≤ u s) → ∀ s, 0 ≤ op P.toDisc 1 f u s := by
                intro P f u hu hU s
                exact integral_nonneg (fun t => add_nonneg (P.r_nonneg _) (by simpa only [one_mul] using hU t))
              have opDisc : ∀ (P : Problem S A) f, op P P.β f = T P f := by
                intro P f
                rfl
              have opPos : ∀ (P : Pos.Problem S A) f, op P.toDisc 1 f = Pos.T P f := by
                intro P f
                funext u s
                simp only [op, Pos.T, Pos.Data.toDisc, one_mul]
              constructor
              · intro P f
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simpa only [opDisc] using opMono P P.β P.β_nonneg f
                · intro u c hu
                  simpa only [opDisc] using opConst P P.β f u c hu
                · simpa only [opDisc] using opSup P P.β P.β_nonneg f
                · simpa only [opDisc] using opLimits P P.β P.β_nonneg f
                · simpa only [opDisc] using opNorm P P.β P.β_nonneg f
                · simpa only [opDisc] using returns P P.β (I P) (discData P).1 (discData P).2 f
                · intro m n v hv s
                  exact finFold P P.β m n v hv s
              · intro P f
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simpa only [opPos] using opMono P.toDisc 1 zero_le_one f
                · intro u c hu
                  simpa only [opPos, one_mul] using opConst P.toDisc 1 f u c hu
                · simpa only [opPos] using opSup P.toDisc 1 zero_le_one f
                · simpa only [opPos] using opLimits P.toDisc 1 zero_le_one f
                · simpa only [opPos] using opPositive P f
                · simpa only [opPos] using returns P.toDisc 1 (Pos.I P) (posData P).1 (posData P).2 f
                · intro m n v hv s
                  simpa only [fin, Pos.In, one_pow, one_mul, opPos] using finFold P.toDisc 1 m n v hv s
