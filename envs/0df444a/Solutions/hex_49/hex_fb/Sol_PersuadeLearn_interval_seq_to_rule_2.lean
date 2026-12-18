-- Prove2me | solution 2 for PersuadeLearn.interval_seq_to_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:41:09.637731+00:00
-- url     : https://prove2.me/submissions/49ed6042-95f7-406d-9aab-9e2771f6bd71

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Theorems.hex_a3.hex_b6.Thm_PersuadeLearn_rule_to_seq
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

instance pathLaw.isProbabilityMeasure (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] :
    IsProbabilityMeasure (pathLaw μ₁ σ) := by
  unfold pathLaw; infer_instance

/-- The path law starts at `μ₁`: the first coordinate of a path is distributed as `μ₁`. -/
lemma pathLaw_map_zero (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] :
    (pathLaw μ₁ σ).map (fun ω => ω 0) = μ₁ := by
  have h1 : (fun ω : ℕ → Belief => ω 0) =
      (fun h : (i : Finset.Iic 0) → Belief => h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  unfold pathLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), h1, Kernel.map_comp_right _ (by fun_prop)
    (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Kernel.id_map (by fun_prop),
    Measure.deterministic_comp_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext x
  rfl


lemma inHorizon_of_le {T : ℕ∞} {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : (t : ℕ∞) ≤ T) :
    InHorizon T s := ⟨hs, le_trans (by exact_mod_cast hst) ht⟩

/-- Survival factors lie in `[0, 1]`. -/
lemma survival_mem {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) {t : ℕ}
    (ht : ((t - 1 : ℕ) : ℕ∞) ≤ T) (ω : ℕ → Belief) :
    0 ≤ survival τ t ω ∧ survival τ t ω ≤ 1 := by
  unfold survival
  constructor
  · apply Finset.prod_nonneg
    intro s hs
    rw [Finset.mem_Ico] at hs
    have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).2
    linarith
  · apply Finset.prod_le_one
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).2
      linarith
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).1
      linarith

lemma measurable_survival {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) {t : ℕ}
    (ht : ((t - 1 : ℕ) : ℕ∞) ≤ T) : Measurable (survival τ t) := by
  unfold survival
  apply Finset.measurable_prod
  intro s hs
  rw [Finset.mem_Ico] at hs
  exact measurable_const.sub (hτ s (inHorizon_of_le hs.1 (by omega) ht)).1

/-- The extension of a finite history `(x_0, …, x_a)` to a path (padded with `0`). -/
def extendHist (a : ℕ) (h : (i : Finset.Iic a) → Belief) : ℕ → Belief :=
  fun i => if hi : i ≤ a then h ⟨i, Finset.mem_Iic.2 hi⟩ else 0

lemma measurable_extendHist (a : ℕ) : Measurable (extendHist a) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ≤ a
  · simp only [extendHist, hi, dite_true]
    exact measurable_pi_apply _
  · simp only [extendHist, hi, dite_false]
    exact measurable_const

lemma survival_extendHist {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 1 : ℕ) : ℕ∞) ≤ T) (ω : ℕ → Belief) :
    survival τ (a + 2) (extendHist a (Preorder.frestrictLe a ω)) = survival τ (a + 2) ω := by
  unfold survival
  apply Finset.prod_congr rfl
  intro s hs
  rw [Finset.mem_Ico] at hs
  congr 1
  apply (hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.2
  intro i hi
  have : i ≤ a := by omega
  simp [extendHist, this, Preorder.frestrictLe]


lemma isFiniteMeasure_withDensity_le_one
    (P : Measure (ℕ → Belief)) [IsFiniteMeasure P] (f : (ℕ → Belief) → ℝ)
    (hf : ∀ ω, f ω ≤ 1) : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (f ω))) := by
  refine isFiniteMeasure_withDensity ?_
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) ?_) ?_)
  · intro ω; simpa using hf ω
  · simp [measure_lt_top]

lemma pathLaw_lintegral_step (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (a : ℕ)
    (F : ((i : Finset.Iic a) → Belief) × Belief → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F (Preorder.frestrictLe a ω, ω (a + 1)) ∂(pathLaw μ₁ σ) =
      ∫⁻ ω, ∫⁻ y, F (Preorder.frestrictLe a ω, y) ∂(σ (a + 1) (ω a)) ∂(pathLaw μ₁ σ) := by
  have hφ : Measurable (fun ω : ℕ → Belief => (Preorder.frestrictLe a ω, ω (a + 1))) := by
    fun_prop
  rw [← lintegral_map hF hφ]
  unfold pathLaw
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hF]
  rw [lintegral_map (f := fun h => ∫⁻ y, F (h, y) ∂(pathKernel σ a h)) _ (by fun_prop)]
  · rfl
  · exact hF.lintegral_kernel_prod_right' (κ := pathKernel σ a)


lemma X_succ (a : ℕ) : X (a + 1) = fun ω : ℕ → Belief => ω a := by
  funext ω; simp [X]

lemma survival_succ (τ : ℕ → (ℕ → Belief) → ℝ) (a : ℕ) (ω : ℕ → Belief) :
    survival τ (a + 2) ω = survival τ (a + 1) ω * (1 - τ (a + 1) ω) := by
  unfold survival
  rw [Finset.prod_Ico_succ_top (by omega)]

/-- The remaining mass after period `a + 1`: the law of `X_{a+1}` on `{τ > a + 1}`. -/
lemma contLaw_sub_stopLaw (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 1 : ℕ) : ℕ∞) ≤ T) :
    contLaw μ₁ σ τ (a + 1) - stopLaw μ₁ σ τ (a + 1) =
      ((pathLaw μ₁ σ).withDensity
        (fun ω => ENNReal.ofReal (survival τ (a + 2) ω))).map (fun ω => ω a) := by
  have ha : (((a + 1) - 1 : ℕ) : ℕ∞) ≤ T :=
    le_trans (by exact_mod_cast (by omega : (a + 1) - 1 ≤ a + 1)) ht
  have hS := survival_mem hτ ha
  have hτ1 := hτ (a + 1) ⟨by omega, ht⟩
  have hSm := measurable_survival hτ ha
  have hsplit : (fun ω => ENNReal.ofReal (survival τ (a + 1) ω)) =
      (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) +
        (fun ω => ENNReal.ofReal (survival τ (a + 1) ω * τ (a + 1) ω)) := by
    funext ω
    simp only [Pi.add_apply]
    rw [survival_succ, ← ENNReal.ofReal_add]
    · ring_nf
    · exact mul_nonneg (hS ω).1 (by linarith [(hτ1.2.1 ω).2])
    · exact mul_nonneg (hS ω).1 (hτ1.2.1 ω).1
  have hm1 : Measurable (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show survival τ (a + 2) = fun ω => survival τ (a + 1) ω * (1 - τ (a + 1) ω) from
      funext (survival_succ τ a)]
    exact hSm.mul (measurable_const.sub hτ1.1)
  have hfin : IsFiniteMeasure ((pathLaw μ₁ σ).withDensity
      (fun ω => ENNReal.ofReal (survival τ (a + 1) ω * τ (a + 1) ω))) :=
    isFiniteMeasure_withDensity_le_one _ _ (fun ω => by
      have := (hS ω).2; have := (hS ω).1; have := (hτ1.2.1 ω).2; have := (hτ1.2.1 ω).1
      nlinarith)
  unfold contLaw stopLaw
  rw [X_succ, hsplit, withDensity_add_left hm1, Measure.map_add _ _ (by fun_prop)]
  exact Measure.add_sub_cancel

/-- The mass-elimination recursion along a stopping rule (proof of Lemma 1, p. 31). -/
lemma contLaw_succ_eq (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 2 : ℕ) : ℕ∞) ≤ T) :
    contLaw μ₁ σ τ (a + 2) =
      (contLaw μ₁ σ τ (a + 1) - stopLaw μ₁ σ τ (a + 1)).bind (σ (a + 1)) := by
  have ht1 : ((a + 1 : ℕ) : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_succ _) ht
  rw [contLaw_sub_stopLaw μ₁ σ hτ a ht1]
  have hS2m : Measurable (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_survival hτ (by simpa using ht1))
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hS2m (by
      exact (Kernel.measurable_coe _ hB).comp (measurable_pi_apply a))]
  unfold contLaw
  have hX : X (a + 2) = fun ω : ℕ → Belief => ω (a + 1) := by funext ω; simp [X]
  rw [hX, Measure.map_apply (measurable_pi_apply (a + 1)) hB, withDensity_apply _
    (measurable_pi_apply (a + 1) hB), ← lintegral_indicator (measurable_pi_apply (a + 1) hB)]
  set F : ((i : Finset.Iic a) → Belief) × Belief → ENNReal := fun p =>
    ENNReal.ofReal (survival τ (a + 2) (extendHist a p.1)) * B.indicator 1 p.2 with hFdef
  have hFm : Measurable F := by
    refine Measurable.mul ?_ ?_
    · exact hS2m.comp ((measurable_extendHist a).comp measurable_fst)
    · exact (measurable_one.indicator hB).comp measurable_snd
  have h1 : ∀ ω : ℕ → Belief, ((fun ω : ℕ → Belief => ω (a + 1)) ⁻¹' B).indicator
      (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) ω =
        F (Preorder.frestrictLe a ω, ω (a + 1)) := by
    intro ω
    simp only [hFdef, survival_extendHist hτ a ht1]
    by_cases hω : ω (a + 1) ∈ B <;> simp [hω, Set.indicator]
  simp_rw [h1]
  rw [pathLaw_lintegral_step μ₁ σ a F hFm]
  congr 1
  funext ω
  simp only [hFdef]
  rw [lintegral_const_mul _ ((measurable_one.indicator hB)), lintegral_indicator hB]
  simp [survival_extendHist hτ a ht1, Pi.mul_apply]


end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

lemma measurable_X (t : ℕ) : Measurable (X t) := measurable_pi_apply _

/-- For a Markov rule `τ_t = f(X_t)`, the stopped measure is the continuation measure with
density `f`. -/
lemma stopLaw_markov (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)]
    (τ : ℕ → (ℕ → Belief) → ℝ) (t : ℕ) (hS : ∀ ω, 0 ≤ survival τ t ω)
    (hSm : Measurable (survival τ t)) (f : Belief → ℝ) (hf : Measurable f)
    (hτf : ∀ ω, τ t ω = f (X t ω)) :
    stopLaw μ₁ σ τ t = (contLaw μ₁ σ τ t).withDensity (fun x => ENNReal.ofReal (f x)) := by
  ext B hB
  unfold stopLaw contLaw
  rw [withDensity_apply _ hB, Measure.map_apply (measurable_X t) hB,
    withDensity_apply _ (measurable_X t hB), ← lintegral_indicator hB,
    lintegral_map (f := B.indicator (fun a => ENNReal.ofReal (f a)))
      ((ENNReal.measurable_ofReal.comp hf).indicator hB) (measurable_X t),
    lintegral_withDensity_eq_lintegral_mul _ (f := fun ω => ENNReal.ofReal (survival τ t ω))
      (g := fun ω => B.indicator (fun a => ENNReal.ofReal (f a)) (X t ω))
      (ENNReal.measurable_ofReal.comp hSm)
      (((ENNReal.measurable_ofReal.comp hf).indicator hB).comp (measurable_X t)),
    ← lintegral_indicator (measurable_X t hB)]
  congr 1
  funext ω
  by_cases hω : X t ω ∈ B
  · have : ω ∈ X t ⁻¹' B := hω
    simp [Set.indicator_of_mem this, Set.indicator_of_mem hω, hτf, ENNReal.ofReal_mul (hS ω)]
  · have : ω ∉ X t ⁻¹' B := hω
    simp [Set.indicator_of_notMem this, Set.indicator_of_notMem hω]

end PersuadeLearn

namespace PersuadeLearn

/-- A Markov rule `τ_t = f_t(X_t)` with `[0,1]`-valued measurable `f_t` is a stopping rule. -/
lemma isStoppingRule_markov (T : ℕ∞) (f : ℕ → Belief → ℝ) (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) :
    IsStoppingRule T (fun t ω => f t (X t ω)) := by
  intro t ht
  refine ⟨(hf t).comp (measurable_X t), fun ω => hf01 t _, fun ω ω' h => ?_⟩
  simp only [X]
  rw [h (t - 1) (by have := ht.1; omega)]

/-- Realizing a sequence of measures by a Markov rule (proof of Lemma 1, p. 31, second half):
if `ν_t = μ_t` with density `f_t` and the `μ_t` follow the mass-elimination recursion, then the
Markov rule `τ_t = f_t(X_t)` has continuation laws `μ_t` and stopped laws `ν_t`. -/
lemma markov_rule_realizes (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) (f : ℕ → Belief → ℝ) (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (h1 : μ 1 = μ₁)
    (hν : ∀ t, InHorizon T t → ν t = (μ t).withDensity (fun x => ENNReal.ofReal (f t x)))
    (hrec : ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T → μ (t + 1) = (μ t - ν t).bind (σ t)) :
    ∀ t, InHorizon T t → contLaw μ₁ σ (fun t ω => f t (X t ω)) t = μ t ∧
      stopLaw μ₁ σ (fun t ω => f t (X t ω)) t = ν t := by
  have hτ := isStoppingRule_markov T f hf hf01
  obtain ⟨hc1, -, hcrec⟩ := rule_to_seq μ₁ σ T _ hτ
  have hstop : ∀ t, InHorizon T t → stopLaw μ₁ σ (fun t ω => f t (X t ω)) t =
      (contLaw μ₁ σ (fun t ω => f t (X t ω)) t).withDensity
        (fun x => ENNReal.ofReal (f t x)) := by
    intro t ht
    have ht' : ((t - 1 : ℕ) : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.sub_le t 1) ht.2
    exact stopLaw_markov μ₁ σ _ t (fun ω => (survival_mem hτ ht' ω).1)
      (measurable_survival hτ ht') (f t) (hf t) (fun ω => rfl)
  have hcont : ∀ t, InHorizon T t → contLaw μ₁ σ (fun t ω => f t (X t ω)) t = μ t := by
    intro t ht
    obtain ⟨ht1, htT⟩ := ht
    induction t with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa [h1] using hc1
      · have hnT : ((n : ℕ) : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_succ n) htT
        have ihn := ih hn hnT
        rw [hcrec n hn htT, hstop n ⟨hn, hnT⟩, ihn, ← hν n ⟨hn, hnT⟩, hrec n hn htT]
  intro t ht
  refine ⟨hcont t ht, ?_⟩
  rw [hstop t ht, hcont t ht, hν t ht]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The clipped Radon–Nikodym density of `ν` with respect to `μ`, with values in `[0, 1]`. -/
noncomputable def clipDens (ν μ : Measure Belief) (x : Belief) : ℝ :=
  min 1 ((ν.rnDeriv μ x).toReal)

lemma measurable_clipDens (ν μ : Measure Belief) : Measurable (clipDens ν μ) :=
  measurable_const.min (Measure.measurable_rnDeriv ν μ).ennreal_toReal

lemma clipDens_mem (ν μ : Measure Belief) (x : Belief) :
    0 ≤ clipDens ν μ x ∧ clipDens ν μ x ≤ 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩

/-- A sub-measure of a finite measure is that measure with the clipped density. -/
lemma withDensity_clipDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (h : ν ≤ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (clipDens ν μ x)) = ν := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le h
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le h, Measure.rnDeriv_lt_top ν μ] with x hx hxt
  unfold clipDens
  rw [min_eq_right (by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hx
    simpa using this)]
  exact ENNReal.ofReal_toReal hxt.ne

lemma isFiniteMeasure_seq {l : ℝ} {μ₁ : Measure Belief} [IsProbabilityMeasure μ₁]
    {σ : ℕ → Kernel Belief Belief} [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {μ ν : ℕ → Measure Belief} (h : IsFeasibleSeq l μ₁ σ T μ ν) :
    ∀ t, InHorizon T t → IsFiniteMeasure (μ t) := by
  intro t ⟨ht1, htT⟩
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rw [h.1]; infer_instance
    · have hnT : ((n : ℕ) : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_succ n) htT
      have := ih hn hnT
      rw [h.2.2 n hn htT]
      infer_instance

/-- Lemma 1, second half: every feasible mass-elimination sequence is induced by a (Markov)
feasible stopping rule. -/
lemma seq_to_rule (l : ℝ) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) (h : IsFeasibleSeq l μ₁ σ T μ ν) :
    ∃ τ, IsFeasibleRule l μ₁ σ T τ ∧
      ∀ t, InHorizon T t → contLaw μ₁ σ τ t = μ t ∧ stopLaw μ₁ σ τ t = ν t := by
  set f : ℕ → Belief → ℝ := fun t => clipDens (ν t) (μ t)
  have hreal := markov_rule_realizes μ₁ σ T μ ν f (fun t => measurable_clipDens _ _)
    (fun t x => clipDens_mem _ _ x) h.1 (fun t ht => by
      have := isFiniteMeasure_seq h t ht
      exact (withDensity_clipDens (h.2.1 t ht).1).symm) h.2.2
  refine ⟨fun t ω => f t (X t ω), ⟨isStoppingRule_markov T f (fun t => measurable_clipDens _ _)
    (fun t x => clipDens_mem _ _ x), fun t ht => ?_⟩, hreal⟩
  rw [(hreal t ht).2]
  exact (h.2.1 t ht).2

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The stopping probability of an interval rule: `1` inside `(a, b)`, `0` outside `[a, b]`,
and the clipped density of `ν` w.r.t. `μ` at the endpoints. -/
noncomputable def intervalDens (ν μ : Measure Belief) (a b : ℝ) (x : Belief) : ℝ :=
  if a < (x : ℝ) ∧ (x : ℝ) < b then 1
  else if (x : ℝ) < a ∨ b < (x : ℝ) then 0 else clipDens ν μ x

lemma measurableSet_Ioo' (a b : ℝ) : MeasurableSet {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} :=
  (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

lemma measurableSet_out' (a b : ℝ) : MeasurableSet {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)} :=
  (measurableSet_lt measurable_subtype_coe measurable_const).union
    (measurableSet_lt measurable_const measurable_subtype_coe)

lemma measurable_intervalDens (ν μ : Measure Belief) (a b : ℝ) :
    Measurable (intervalDens ν μ a b) := by
  unfold intervalDens
  refine Measurable.ite (measurableSet_Ioo' a b) measurable_const
    (Measurable.ite (measurableSet_out' a b) measurable_const (measurable_clipDens ν μ))

lemma intervalDens_mem (ν μ : Measure Belief) (a b : ℝ) (x : Belief) :
    0 ≤ intervalDens ν μ a b x ∧ intervalDens ν μ a b x ≤ 1 := by
  unfold intervalDens
  split_ifs
  · simp
  · simp
  · exact clipDens_mem ν μ x

/-- An interval measure is its reference measure with the interval density. -/
lemma withDensity_intervalDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (hle : ν ≤ μ)
    (a b : ℝ)
    (hin : ν.restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} =
      μ.restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b})
    (hout : ν {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)} = 0) :
    μ.withDensity (fun x => ENNReal.ofReal (intervalDens ν μ a b x)) = ν := by
  set I := {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b}
  set O := {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)}
  have hI := measurableSet_Ioo' a b
  have hO := measurableSet_out' a b
  have hc := withDensity_clipDens hle
  have hcm : Measurable (fun x => ENNReal.ofReal (clipDens ν μ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_clipDens ν μ)
  -- the clipped density vanishes a.e. outside `[a, b]`
  have h0 : ∀ᵐ x ∂μ, x ∈ O → ENNReal.ofReal (clipDens ν μ x) = 0 := by
    have : ∫⁻ x in O, ENNReal.ofReal (clipDens ν μ x) ∂μ = 0 := by
      rw [← withDensity_apply _ hO, hc, hout]
    rw [lintegral_eq_zero_iff hcm, Filter.EventuallyEq, ae_restrict_iff' hO] at this
    exact this
  -- and equals `1` a.e. inside `(a, b)`
  have h1 : ∀ᵐ x ∂μ, x ∈ I → ENNReal.ofReal (clipDens ν μ x) = 1 := by
    have hle1 : ∀ x, ENNReal.ofReal (clipDens ν μ x) ≤ 1 := fun x => by
      simpa using ENNReal.ofReal_le_ofReal (clipDens_mem ν μ x).2
    have hint : ∫⁻ x in I, (1 - ENNReal.ofReal (clipDens ν μ x)) ∂μ = 0 := by
      have hνI : ν I = μ I := by
        rw [← Measure.restrict_apply_univ, hin, Measure.restrict_apply_univ]
      rw [lintegral_sub' hcm.aemeasurable, lintegral_one, ← withDensity_apply _ hI, hc,
        Measure.restrict_apply_univ, hνI, tsub_self]
      · exact (lt_of_le_of_lt (setLIntegral_mono measurable_const (fun x _ => hle1 x))
          (by simp [measure_lt_top])).ne
      · exact Filter.Eventually.of_forall hle1
    rw [lintegral_eq_zero_iff (f := fun x => 1 - ENNReal.ofReal (clipDens ν μ x))
      (measurable_const.sub hcm), Filter.EventuallyEq, ae_restrict_iff' hI] at hint
    filter_upwards [hint] with x hx hxI
    have := hx hxI
    simp only [Pi.zero_apply] at this
    exact le_antisymm (hle1 x) (by
      have := tsub_eq_zero_iff_le.mp this
      exact this)
  conv_rhs => rw [← hc]
  apply withDensity_congr_ae
  filter_upwards [h0, h1] with x hx0 hx1
  unfold intervalDens
  split_ifs with hxI hxO
  · simpa using (hx1 hxI).symm
  · simpa using (hx0 hxO).symm
  · rfl

end PersuadeLearn

namespace PersuadeLearn

/-- An interval mass-elimination sequence is realized by an interval stopping rule (Section 2.5.2,
p. 13: "choosing the eliminated sequence of masses ... induces an almost surely unique interval
stopping rule"). -/
theorem interval_seq_to_rule_aux (l : ℝ) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) (h : IsFeasibleSeq l μ₁ σ T μ ν) (hI : IsIntervalSeq l T μ ν) :
    ∃ τ, IsIntervalRule l μ₁ σ T τ ∧ IsFeasibleRule l μ₁ σ T τ ∧
      ∀ t, InHorizon T t → contLaw μ₁ σ τ t = μ t ∧ stopLaw μ₁ σ τ t = ν t := by
  classical
  -- endpoints of the intervals (junk outside the horizon)
  have hab : ∀ t, ∃ a b : ℝ, InHorizon T t →
      (ν t).restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} =
        (μ t).restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} ∧
      ν t {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)} = 0 := by
    intro t
    by_cases ht : InHorizon T t
    · obtain ⟨-, -, a, b, h1, h2⟩ := hI t ht
      exact ⟨a, b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' ht⟩
  choose a b hab using hab
  set f : ℕ → Belief → ℝ := fun t => intervalDens (ν t) (μ t) (a t) (b t)
  have hfm : ∀ t, Measurable (f t) := fun t => measurable_intervalDens _ _ _ _
  have hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1 := fun t x => intervalDens_mem _ _ _ _ x
  have hreal := markov_rule_realizes μ₁ σ T μ ν f hfm hf01 h.1 (fun t ht => by
      have := isFiniteMeasure_seq h t ht
      exact (withDensity_intervalDens (hI t ht).1 (a t) (b t) (hab t ht).1
        (hab t ht).2).symm) h.2.2
  refine ⟨fun t ω => f t (X t ω), ⟨isStoppingRule_markov T f hfm hf01, a, b, fun t ht => ?_⟩,
    ⟨isStoppingRule_markov T f hfm hf01, fun t ht => ?_⟩, hreal⟩
  · refine ⟨fun ω h1 h2 => ?_, fun ω h1 => ?_, ?_⟩
    · simp [f, intervalDens, h1, h2]
    · have : ¬ (a t < (X t ω : ℝ) ∧ (X t ω : ℝ) < b t) := by
        rintro ⟨h3, h4⟩; rcases h1 with h1 | h1 <;> linarith
      simp only [f, intervalDens, this, h1, if_false, if_true]
    · rw [(hreal t ht).2]
      exact (hI t ht).2.1
  · rw [(hreal t ht).2]
    exact (h.2.1 t ht).2

end PersuadeLearn


open MeasureTheory ProbabilityTheory

open PersuadeLearn in
theorem solution (l : ℝ) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) (h : IsFeasibleSeq l μ₁ σ T μ ν) (hI : IsIntervalSeq l T μ ν) :
    ∃ τ, IsIntervalRule l μ₁ σ T τ ∧ IsFeasibleRule l μ₁ σ T τ ∧
      ∀ t, InHorizon T t → contLaw μ₁ σ τ t = μ t ∧ stopLaw μ₁ σ τ t = ν t :=
  interval_seq_to_rule_aux l μ₁ σ T μ ν h hI
