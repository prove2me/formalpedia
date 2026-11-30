-- Prove2me | solution 1 for FeinbergLiang.ACOE.limsup_vDisc_le_avgCost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:15.353185+00:00
-- url     : https://prove2.me/submissions/cc06d929-9c24-4032-bc9a-9da6e196f6b3

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_ef.hex_29.Thm_SennottDP_Tauberian_abelian_inequalities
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

lemma tendsto_toNNReal_lt :
    Tendsto Real.toNNReal (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ≥0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (continuous_real_toNNReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using h
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
    simp only [Set.mem_Iio]
    rw [Real.toNNReal_lt_one]; exact hα.2

theorem T5 (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A) (x : X) :
    limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) ≤ avgCost M π x ∧
    wLower M ≤ avgCost M π x := by
  set e := ecost M π x with he_def
  have hcesaro : avgCost M π x = limsup (SennottDP.Tauberian.cesaroMean e) atTop := by
    unfold avgCost SennottDP.Tauberian.cesaroMean SennottDP.Tauberian.w
    congr 1; funext N
    rw [vN_eq M hc]
    simp [div_eq_mul_inv, mul_comm, he_def]
  have h1 : limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) ≤
      avgCost M π x := by
    by_cases he0 : e 0 = ⊤
    · suffices avgCost M π x = ⊤ by rw [this]; exact le_top
      rw [hcesaro]
      have hev : SennottDP.Tauberian.cesaroMean e =ᶠ[atTop] fun _ => ⊤ := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        unfold SennottDP.Tauberian.cesaroMean SennottDP.Tauberian.w
        have hs : (∑ k ∈ Finset.range N, e k) = ⊤ := by
          rw [ENNReal.sum_eq_top]
          exact ⟨0, by simp; omega, he0⟩
        rw [hs]
        exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top N)
      rw [limsup_congr hev, limsup_const]
    · have hS := (SennottDP.Tauberian.abelian_inequalities e he0).2.2
      rw [hcesaro]
      refine le_trans ?_ hS
      have hev : (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) =ᶠ[𝓝[<] 1]
          (SennottDP.Tauberian.abelMean e ∘ Real.toNNReal) := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
        simp only [Function.comp, SennottDP.Tauberian.abelMean, SennottDP.Tauberian.U]
        rw [vDisc_eq M hc]
        congr 1
        · rw [ENNReal.ofReal_sub _ hα.1.le, ENNReal.ofReal_one]; rfl
        · congr 1; funext t
          rw [ENNReal.ofReal_pow hα.1.le]; rfl
      rw [limsup_congr hev]
      exact Tendsto.limsup_comp_le_limsup tendsto_toNNReal_lt
  refine ⟨h1, ?_⟩
  calc wLower M ≤ liminf (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) := by
        unfold wLower
        refine liminf_le_liminf (Eventually.of_forall fun α => ?_)
        gcongr
        exact (iInf_le _ x).trans (iInf_le _ π)
    _ ≤ limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) :=
        liminf_le_limsup
    _ ≤ avgCost M π x := h1

end FLA_MDP

open FeinbergLiang.ACOE

theorem solution {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A) (x : X) :
    limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) ≤ avgCost M π x ∧
    wLower M ≤ avgCost M π x := by
  exact FLA_MDP.T5 M hc π x
