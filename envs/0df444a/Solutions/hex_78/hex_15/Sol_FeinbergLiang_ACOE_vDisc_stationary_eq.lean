-- Prove2me | solution 1 for FeinbergLiang.ACOE.vDisc_stationary_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:14.36506+00:00
-- url     : https://prove2.me/submissions/daa0426e-e6ae-41db-a58b-975e09403a5b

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

lemma stat_step (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A)
    (hφ : Measurable φ) (α : ℝ) (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) (m : ℕ) :
    ecost M (Policy.ofStationary φ hφ) x m + ENNReal.ofReal α *
        ∫⁻ ω, f (ω (m + 1)).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x) =
      ∫⁻ ω, (M.cost (ω m).1 (φ (ω m).1) + ENNReal.ofReal α *
        ∫⁻ y, f y ∂(M.q ((ω m).1, φ (ω m).1))) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) := by
  have hmeasI : Measurable (fun z : X × A => ∫⁻ y, f y ∂(M.q z)) :=
    Measurable.lintegral_kernel hf
  have hg : Measurable (fun z : X × A => M.cost z.1 z.2 + ENNReal.ofReal α *
      ∫⁻ y, f y ∂(M.q z)) := hc.add (hmeasI.const_mul _)
  rw [next_state M _ x m hf, ← lintegral_const_mul (f := fun ω : ℕ → X × A =>
      ∫⁻ y, f y ∂(M.q (ω m))) _ (hmeasI.comp (measurable_pi_apply m)),
    ecost, ← lintegral_add_left (meas_cost_t M hc m)]
  exact stat_replace M φ hφ x m hg

theorem T2 (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (α : ℝ) (hα : 0 ≤ α) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hsup : ∀ x, M.cost x (φ x) + ENNReal.ofReal α * ∫⁻ y, f y ∂(M.q (x, φ x)) ≤ f x) (x : X) :
    vDisc M (Policy.ofStationary φ hφ) α x ≤ f x := by
  have key : ∀ m, ∑ t ∈ Finset.range m, ENNReal.ofReal (α ^ t) * ecost M (Policy.ofStationary φ hφ) x t +
      ENNReal.ofReal (α ^ m) * ∫⁻ ω, f (ω m).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x) ≤ f x := by
    intro m
    induction m with
    | zero => simp [time0_fst M _ x hf]
    | succ m ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, add_assoc]
      gcongr
      rw [ofReal_pow_succ hα, mul_assoc, ← mul_add, stat_step M hc φ hφ α f hf x m]
      gcongr with ω
      exact hsup _
  rw [vDisc_eq M hc]
  refine ENNReal.tsum_le_of_sum_range_le (fun m => le_trans le_self_add (key m))

theorem T3 (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (w : ℝ≥0∞)
    (hsup : ∀ x, M.cost x (φ x) + ∫⁻ y, f y ∂(M.q (x, φ x)) ≤ w + f x) (x : X) (hx : f x ≠ ⊤) :
    avgCost M (Policy.ofStationary φ hφ) x ≤ w := by
  have key : ∀ m : ℕ, ∑ t ∈ Finset.range m, ecost M (Policy.ofStationary φ hφ) x t +
      ∫⁻ ω, f (ω m).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x) ≤ (m : ℝ≥0∞) * w + f x := by
    intro m
    induction m with
    | zero => simp [time0_fst M _ x hf]
    | succ m ih =>
      have h2 : ecost M (Policy.ofStationary φ hφ) x m +
          ∫⁻ ω, f (ω (m + 1)).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x) ≤
          w + ∫⁻ ω, f (ω m).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x) := by
        have := stat_step M hc φ hφ 1 f hf x m
        simp only [ENNReal.ofReal_one, one_mul] at this
        rw [this]
        calc _ ≤ ∫⁻ ω, (w + f (ω m).1) ∂(pathMeasure M (Policy.ofStationary φ hφ) x) :=
              lintegral_mono (fun ω => hsup _)
          _ = _ := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      calc ∑ t ∈ Finset.range (m + 1), ecost M (Policy.ofStationary φ hφ) x t +
            ∫⁻ ω, f (ω (m + 1)).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x)
          = ∑ t ∈ Finset.range m, ecost M (Policy.ofStationary φ hφ) x t +
            (ecost M (Policy.ofStationary φ hφ) x m +
            ∫⁻ ω, f (ω (m + 1)).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x)) := by
            rw [Finset.sum_range_succ, add_assoc]
        _ ≤ ∑ t ∈ Finset.range m, ecost M (Policy.ofStationary φ hφ) x t +
            (w + ∫⁻ ω, f (ω m).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x)) := by gcongr
        _ = (∑ t ∈ Finset.range m, ecost M (Policy.ofStationary φ hφ) x t +
            ∫⁻ ω, f (ω m).1 ∂(pathMeasure M (Policy.ofStationary φ hφ) x)) + w := by ring
        _ ≤ (m : ℝ≥0∞) * w + f x + w := by gcongr
        _ = ((m + 1 : ℕ) : ℝ≥0∞) * w + f x := by push_cast; ring
  have hvN : ∀ N : ℕ, vN M (Policy.ofStationary φ hφ) N 1 x ≤ (N : ℝ≥0∞) * w + f x := by
    intro N
    rw [vN_eq M hc]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact le_trans le_self_add (key N)
  unfold avgCost
  have hb : ∀ᶠ N : ℕ in atTop, (N : ℝ≥0∞)⁻¹ * vN M (Policy.ofStationary φ hφ) N 1 x ≤
      w + (N : ℝ≥0∞)⁻¹ * f x := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    calc (N : ℝ≥0∞)⁻¹ * vN M (Policy.ofStationary φ hφ) N 1 x
        ≤ (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * w + f x) := by gcongr; exact hvN N
      _ = w + (N : ℝ≥0∞)⁻¹ * f x := by
        rw [mul_add, ENNReal.inv_mul_cancel_left (by exact_mod_cast (show N ≠ 0 by omega))
          (ENNReal.natCast_ne_top N)]
  have ht : Tendsto (fun N : ℕ => w + (N : ℝ≥0∞)⁻¹ * f x) atTop (𝓝 (w + 0 * f x)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hx))
  rw [zero_mul, add_zero] at ht
  calc limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * vN M (Policy.ofStationary φ hφ) N 1 x) atTop
      ≤ limsup (fun N : ℕ => w + (N : ℝ≥0∞)⁻¹ * f x) atTop := limsup_le_limsup hb
    _ = w := ht.limsup_eq


noncomputable def Wp (M : MDP X A) (φ : X → A) (α : ℝ) : ℕ → X → ℝ≥0∞
  | 0 => fun _ => 0
  | N + 1 => fun x => M.cost x (φ x) + ENNReal.ofReal α * ∫⁻ y, Wp M φ α N y ∂(M.q (x, φ x))

lemma Wp_meas (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A)
    (hφ : Measurable φ) (α : ℝ) (N : ℕ) : Measurable (Wp M φ α N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    show Measurable (fun x => M.cost x (φ x) + ENNReal.ofReal α * ∫⁻ y, Wp M φ α N y ∂(M.q (x, φ x)))
    exact (hc.comp (measurable_id.prodMk hφ)).add
      (((Measurable.lintegral_kernel ih).comp (measurable_id.prodMk hφ)).const_mul _)

lemma Wp_eq_vN (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A)
    (hφ : Measurable φ) (α : ℝ) (hα : 0 ≤ α) (N : ℕ) (x : X) :
    Wp M φ α N x = vN M (Policy.ofStationary φ hφ) N α x := by
  have key : ∀ m, m ≤ N → Wp M φ α N x =
      ∑ t ∈ Finset.range m, ENNReal.ofReal (α ^ t) * ecost M (Policy.ofStationary φ hφ) x t +
      ENNReal.ofReal (α ^ m) * ∫⁻ ω, Wp M φ α (N - m) (ω m).1
        ∂(pathMeasure M (Policy.ofStationary φ hφ) x) := by
    intro m
    induction m with
    | zero => intro _; simp [time0_fst M _ x (Wp_meas M hc φ hφ α N)]
    | succ m ih =>
      intro hm
      rw [ih (by omega)]
      have hk : N - m = (N - (m + 1)) + 1 := by omega
      rw [Finset.sum_range_succ, add_assoc, ofReal_pow_succ hα, mul_assoc, ← mul_add,
        stat_step M hc φ hφ α _ (Wp_meas M hc φ hφ α _) x m, hk]
      rfl
  have h := key N le_rfl
  simp only [Nat.sub_self] at h
  rw [h, vN_eq M hc]
  simp [Wp]

theorem T4 (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (α : ℝ) (hα : 0 ≤ α) :
    Measurable (fun x => vDisc M (Policy.ofStationary φ hφ) α x) ∧
    ∀ x, vDisc M (Policy.ofStationary φ hφ) α x =
      M.cost x (φ x) + ENNReal.ofReal α *
        ∫⁻ y, vDisc M (Policy.ofStationary φ hφ) α y ∂(M.q (x, φ x)) := by
  have hV : ∀ x, vDisc M (Policy.ofStationary φ hφ) α x = ⨆ N, Wp M φ α N x := by
    intro x
    rw [vDisc_eq_iSup M hc]
    simp only [Wp_eq_vN M hc φ hφ α hα]
  have hmono : ∀ y, Monotone (fun N => Wp M φ α N y) := by
    intro y a b hab
    simp only [Wp_eq_vN M hc φ hφ α hα]
    exact vN_mono M hc _ α y hab
  refine ⟨?_, ?_⟩
  · simp only [hV]
    exact Measurable.iSup (fun N => Wp_meas M hc φ hφ α N)
  · intro x
    simp only [hV]
    rw [lintegral_iSup (fun N => Wp_meas M hc φ hφ α N) (fun a b hab y => hmono y hab),
      ENNReal.mul_iSup, ENNReal.add_iSup]
    apply le_antisymm
    · refine iSup_le (fun N => ?_)
      refine le_trans (hmono x (Nat.le_succ N)) ?_
      exact le_iSup (fun N => M.cost x (φ x) + ENNReal.ofReal α *
        ∫⁻ y, Wp M φ α N y ∂(M.q (x, φ x))) N
    · refine iSup_le (fun N => ?_)
      exact le_iSup (fun N => Wp M φ α N x) (N + 1)

end FLA_MDP

open FeinbergLiang.ACOE

theorem solution {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (α : ℝ) (hα : 0 ≤ α) :
    Measurable (fun x => vDisc M (Policy.ofStationary φ hφ) α x) ∧
    ∀ x, vDisc M (Policy.ofStationary φ hφ) α x =
      M.cost x (φ x) + ENNReal.ofReal α *
        ∫⁻ y, vDisc M (Policy.ofStationary φ hφ) α y ∂(M.q (x, φ x)) := by
  exact FLA_MDP.T4 M hc φ hφ α hα
