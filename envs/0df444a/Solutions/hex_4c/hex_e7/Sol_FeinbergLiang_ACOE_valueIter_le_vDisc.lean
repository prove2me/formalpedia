-- Prove2me | solution 1 for FeinbergLiang.ACOE.valueIter_le_vDisc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:09.051622+00:00
-- url     : https://prove2.me/submissions/e2e77e35-9d0b-4be5-9c53-6dac8d95e6c8

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal NNReal

namespace FLA_MDP
open FeinbergLiang.ACOE

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

instance instInitProb (π : Policy X A) (x : X) : IsProbabilityMeasure (initMeasure π x) := by
  unfold initMeasure; exact Measure.isProbabilityMeasure_map (by fun_prop)

instance instPathProb (M : MDP X A) (π : Policy X A) (x : X) :
    IsProbabilityMeasure (pathMeasure M π x) := by
  unfold pathMeasure; infer_instance

lemma step_lintegral (M : MDP X A) (π : Policy X A) (x : X) (n : ℕ) {g : X × A → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (ω (n + 1)) ∂(pathMeasure M π x) =
      ∫⁻ ω, ∫⁻ z, g z ∂(stepKernel M π n (frestrictLe n ω)) ∂(pathMeasure M π x) := by
  have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X × A) (μ₀ := initMeasure π x) (κ := stepKernel M π) (a := n)
  have e1 : ∫⁻ ω, g (ω (n + 1)) ∂(pathMeasure M π x) =
      ∫⁻ p, g p.2 ∂((pathMeasure M π x).map (fun ω => (frestrictLe n ω, ω (n + 1)))) := by
    rw [lintegral_map (f := fun p : (Finset.Iic n → X × A) × (X × A) => g p.2)
      (hg.comp measurable_snd) (by fun_prop)]
  rw [e1]
  unfold pathMeasure at *
  rw [← h1, Measure.lintegral_compProd (f := fun p : (Finset.Iic n → X × A) × (X × A) => g p.2)
    (hg.comp measurable_snd)]
  rw [lintegral_map (f := fun h => ∫⁻ z, g z ∂(stepKernel M π n h)) _ (by fun_prop)]
  exact (Measurable.lintegral_kernel hg)

lemma stepKernel_fst (M : MDP X A) (π : Policy X A) (n : ℕ) (h : Finset.Iic n → X × A)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.1 ∂(stepKernel M π n h) = ∫⁻ y, f y ∂(M.q (lastPair n h)) := by
  unfold stepKernel
  have : IsMarkovKernel (M.q.comap (lastPair (X := X) (A := A) n) (measurable_pi_apply _)) :=
    Kernel.IsMarkovKernel.comap _ _
  rw [Kernel.lintegral_compProd _ _ _ (f := fun z : X × A => f z.1) (hf.comp measurable_fst)]
  simp only [lintegral_const, measure_univ, mul_one]
  rfl

lemma stepKernel_stat (M : MDP X A) (φ : X → A) (hφ : Measurable φ) (n : ℕ)
    (h : Finset.Iic n → X × A) {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(stepKernel M (Policy.ofStationary φ hφ) n h) =
      ∫⁻ y, g (y, φ y) ∂(M.q (lastPair n h)) := by
  unfold stepKernel
  have : IsMarkovKernel (M.q.comap (lastPair (X := X) (A := A) n) (measurable_pi_apply _)) :=
    Kernel.IsMarkovKernel.comap _ _
  rw [Kernel.lintegral_compProd _ _ _ hg]
  simp only [Kernel.comap_apply]
  congr 1
  funext y
  unfold Policy.ofStationary
  simp only
  rw [Kernel.lintegral_deterministic' _ (by fun_prop)]

lemma lastPair_frestrictLe (n : ℕ) (ω : ℕ → X × A) : lastPair n (frestrictLe n ω) = ω n := rfl

lemma map_frestrictLe_zero (M : MDP X A) (π : Policy X A) (x : X) :
    (pathMeasure M π x).map (frestrictLe 0) =
      (initMeasure π x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X × A)).symm := by
  unfold pathMeasure Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp

lemma time0 (M : MDP X A) (π : Policy X A) (x : X) {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (ω 0) ∂(pathMeasure M π x) = ∫⁻ a, g (x, a) ∂(π.rule 0 (fun j => j.elim0, x)) := by
  have hm : Measurable (fun h : Finset.Iic 0 → X × A => g (h ⟨0, by simp⟩)) := by fun_prop
  have h1 := lintegral_map hm (measurable_frestrictLe 0) (μ := pathMeasure M π x)
  rw [show (∫⁻ ω, g (ω 0) ∂(pathMeasure M π x)) = ∫⁻ a,
    (fun h : Finset.Iic 0 → X × A => g (h ⟨0, by simp⟩)) (frestrictLe 0 a) ∂(pathMeasure M π x)
    from rfl, ← h1, map_frestrictLe_zero, lintegral_map hm (by fun_prop)]
  unfold initMeasure
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  rfl

lemma next_state (M : MDP X A) (π : Policy X A) (x : X) (n : ℕ) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f (ω (n + 1)).1 ∂(pathMeasure M π x) =
      ∫⁻ ω, ∫⁻ y, f y ∂(M.q (ω n)) ∂(pathMeasure M π x) := by
  rw [step_lintegral M π x n (g := fun z => f z.1) (hf.comp measurable_fst)]
  congr 1; funext ω; rw [stepKernel_fst M π n _ hf]; rfl

lemma next_stat (M : MDP X A) (φ : X → A) (hφ : Measurable φ) (x : X) (n : ℕ)
    {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (ω (n + 1)) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) =
      ∫⁻ ω, ∫⁻ y, g (y, φ y) ∂(M.q (ω n)) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) := by
  rw [step_lintegral M _ x n hg]
  congr 1; funext ω; rw [stepKernel_stat M φ hφ n _ hg]; rfl

lemma time0_fst (M : MDP X A) (π : Policy X A) (x : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0).1 ∂(pathMeasure M π x) = f x := by
  rw [time0 M π x (g := fun z => f z.1) (hf.comp measurable_fst)]
  simp

lemma time0_stat (M : MDP X A) (φ : X → A) (hφ : Measurable φ) (x : X)
    {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (ω 0) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) = g (x, φ x) := by
  rw [time0 M _ x hg]
  unfold Policy.ofStationary
  simp only
  rw [Kernel.lintegral_deterministic' _ (by fun_prop)]

lemma stat_replace (M : MDP X A) (φ : X → A) (hφ : Measurable φ) (x : X) (n : ℕ)
    {g : X × A → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (ω n) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) =
      ∫⁻ ω, g ((ω n).1, φ (ω n).1) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) := by
  have hg' : Measurable (fun z : X × A => g (z.1, φ z.1)) := by fun_prop
  cases n with
  | zero => rw [time0_stat M φ hφ x hg, time0_stat M φ hφ x hg']
  | succ n => rw [next_stat M φ hφ x n hg, next_stat M φ hφ x n hg']


noncomputable def ecost (M : MDP X A) (π : Policy X A) (x : X) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, M.cost (ω t).1 (ω t).2 ∂(pathMeasure M π x)

lemma meas_cost_t (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (t : ℕ) :
    Measurable (fun ω : ℕ → X × A => M.cost (ω t).1 (ω t).2) :=
  hc.comp (measurable_pi_apply t)

lemma vN_eq (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A)
    (N : ℕ) (α : ℝ) (x : X) :
    vN M π N α x = ∑ t ∈ Finset.range N, ENNReal.ofReal (α ^ t) * ecost M π x t := by
  unfold vN ecost
  rw [lintegral_finset_sum _ (fun t _ => (meas_cost_t M hc t).const_mul _)]
  congr 1; funext t
  rw [lintegral_const_mul _ (meas_cost_t M hc t)]

lemma vDisc_eq (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A)
    (α : ℝ) (x : X) :
    vDisc M π α x = ∑' t, ENNReal.ofReal (α ^ t) * ecost M π x t := by
  unfold vDisc ecost
  rw [lintegral_tsum (fun t => ((meas_cost_t M hc t).const_mul _).aemeasurable)]
  congr 1; funext t
  rw [lintegral_const_mul _ (meas_cost_t M hc t)]

lemma vDisc_eq_iSup (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A)
    (α : ℝ) (x : X) : vDisc M π α x = ⨆ N, vN M π N α x := by
  rw [vDisc_eq M hc, ENNReal.tsum_eq_iSup_nat]
  simp only [vN_eq M hc]

lemma vN_mono (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A)
    (α : ℝ) (x : X) : Monotone (fun N => vN M π N α x) := by
  intro a b hab
  simp only [vN_eq M hc]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

lemma ofReal_pow_succ {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    ENNReal.ofReal (α ^ (m + 1)) = ENNReal.ofReal (α ^ m) * ENNReal.ofReal α := by
  rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hα m)]

end FLA_MDP

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal NNReal

namespace FLA_MDP
open FeinbergLiang.ACOE
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

lemma T1_key (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (α : ℝ) (hα : 0 ≤ α)
    (W : ℕ → X → ℝ≥0∞) (hWm : ∀ N, Measurable (W N))
    (hW : ∀ N x a, W (N + 1) x ≤ M.cost x a + ENNReal.ofReal α * ∫⁻ y, W N y ∂(M.q (x, a)))
    (π : Policy X A) (x : X) (N : ℕ) : ∀ m, m ≤ N →
    W N x ≤ ∑ t ∈ Finset.range m, ENNReal.ofReal (α ^ t) * ecost M π x t +
      ENNReal.ofReal (α ^ m) * ∫⁻ ω, W (N - m) (ω m).1 ∂(pathMeasure M π x) := by
  intro m
  induction m with
  | zero => intro _; simp [time0_fst M π x (hWm N)]
  | succ m ih =>
    intro hm
    refine (ih (by omega)).trans ?_
    have hk : N - m = (N - (m + 1)) + 1 := by omega
    rw [Finset.sum_range_succ, add_assoc]
    gcongr
    have hmeasI : Measurable (fun ω : ℕ → X × A => ∫⁻ y, W (N - (m + 1)) y ∂(M.q (ω m))) :=
      (Measurable.lintegral_kernel (hWm _)).comp (measurable_pi_apply m)
    calc ENNReal.ofReal (α ^ m) * ∫⁻ ω, W (N - m) (ω m).1 ∂(pathMeasure M π x)
        ≤ ENNReal.ofReal (α ^ m) * ∫⁻ ω, (M.cost (ω m).1 (ω m).2 + ENNReal.ofReal α *
            ∫⁻ y, W (N - (m + 1)) y ∂(M.q (ω m))) ∂(pathMeasure M π x) := by
          gcongr with ω
          rw [hk]
          exact hW _ _ _
      _ = ENNReal.ofReal (α ^ m) * (ecost M π x m + ENNReal.ofReal α *
            ∫⁻ ω, W (N - (m + 1)) (ω (m + 1)).1 ∂(pathMeasure M π x)) := by
          rw [lintegral_add_left (meas_cost_t M hc m), lintegral_const_mul _ hmeasI,
            next_state M π x m (hWm _)]
          rfl
      _ = _ := by rw [mul_add, ofReal_pow_succ hα, mul_assoc]

theorem T1 (M : MDP X A)
    (hc : Measurable (Function.uncurry M.cost)) (α : ℝ) (hα : 0 ≤ α) (W : ℕ → X → ℝ≥0∞)
    (hWm : ∀ N, Measurable (W N)) (hW0 : ∀ x, W 0 x = 0)
    (hW : ∀ N x a, W (N + 1) x ≤ M.cost x a + ENNReal.ofReal α * ∫⁻ y, W N y ∂(M.q (x, a)))
    (π : Policy X A) (N : ℕ) (x : X) :
    W N x ≤ vN M π N α x ∧ W N x ≤ vDisc M π α x := by
  have h := T1_key M hc α hα W hWm hW π x N N le_rfl
  simp only [Nat.sub_self, hW0, lintegral_zero, mul_zero, add_zero] at h
  rw [← vN_eq M hc] at h
  refine ⟨h, h.trans ?_⟩
  rw [vDisc_eq_iSup M hc]
  exact le_iSup (fun N => vN M π N α x) N

end FLA_MDP

open FeinbergLiang.ACOE

theorem solution {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (M : MDP X A)
    (hc : Measurable (Function.uncurry M.cost)) (α : ℝ) (hα : 0 ≤ α) (W : ℕ → X → ℝ≥0∞)
    (hWm : ∀ N, Measurable (W N)) (hW0 : ∀ x, W 0 x = 0)
    (hW : ∀ N x a, W (N + 1) x ≤ M.cost x a + ENNReal.ofReal α * ∫⁻ y, W N y ∂(M.q (x, a)))
    (π : Policy X A) (N : ℕ) (x : X) :
    W N x ≤ vN M π N α x ∧ W N x ≤ vDisc M π α x := by
  exact FLA_MDP.T1 M hc α hα W hWm hW0 hW π N x
