-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T00:57:41.195985+00:00
-- url     : https://prove2.me/submissions/b4457755-84ff-41b0-83b3-ad6f9bbdea30

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
import Definitions.hex_5c.hex_c7.Def_ConcurrentStochasticApprox_Approx_PowerSeries
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx

section MG
variable {mA mB : ℕ}

def pay (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) (x : Fin mB → ℝ) : ℝ :=
  ∑ a, ∑ b, y a * x b * M a b

lemma pay_lin_x (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) :
    (fun x : Fin mB → ℝ => pay M y x) =
      ⇑(∑ b, (∑ a, y a * M a b) • (LinearMap.proj b : (Fin mB → ℝ) →ₗ[ℝ] ℝ)) := by
  ext x
  simp only [pay, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pay_lin_y (M : Fin mA → Fin mB → ℝ) (x : Fin mB → ℝ) :
    (fun y : Fin mA → ℝ => pay M y x) =
      ⇑(∑ a, (∑ b, x b * M a b) • (LinearMap.proj a : (Fin mA → ℝ) →ₗ[ℝ] ℝ)) := by
  ext y
  simp only [pay, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma pay_cont (M : Fin mA → Fin mB → ℝ) : Continuous (fun p : (Fin mB → ℝ) × (Fin mA → ℝ) => pay M p.2 p.1) := by
  unfold pay; fun_prop

lemma pay_single_x (M : Fin mA → Fin mB → ℝ) (y : Fin mA → ℝ) (b : Fin mB) :
    pay M y (Pi.single b 1) = ∑ a, y a * M a b := by
  unfold pay
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Pi.single_apply]

lemma pay_single_y (M : Fin mA → Fin mB → ℝ) (x : Fin mB → ℝ) (a : Fin mA) :
    pay M (Pi.single a 1) x = ∑ b, x b * M a b := by
  unfold pay
  simp [Pi.single_apply]

lemma single_mem {k : ℕ} (i : Fin k) : (Pi.single i 1 : Fin k → ℝ) ∈ stdSimplex ℝ (Fin k) :=
  ⟨fun j => by by_cases h : j = i <;> simp [Pi.single_apply, h], by simp⟩

lemma matrix_game (M : Fin mA → Fin mB → ℝ) (hA : 0 < mA) (hB : 0 < mB) :
    ∃ v : ℝ, (∃ σ : Dist mA, ∀ b, v ≤ ∑ a, σ.1 a * M a b) ∧
      (∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * M a b ≤ v) := by
  have hXne : (stdSimplex ℝ (Fin mB)).Nonempty := ⟨_, single_mem ⟨0, hB⟩⟩
  have hYne : (stdSimplex ℝ (Fin mA)).Nonempty := ⟨_, single_mem ⟨0, hA⟩⟩
  have key := Sion.exists_isSaddlePointOn' (E := Fin mB → ℝ) (F := Fin mA → ℝ) (β := ℝ)
    (X := stdSimplex ℝ (Fin mB)) (Y := stdSimplex ℝ (Fin mA)) (f := fun x y => pay M y x)
    (ne_X := hXne) (cX := convex_stdSimplex ℝ (Fin mB)) (kX := isCompact_stdSimplex ℝ (Fin mB))
    (hfy := fun y _ => ?_) (hfy' := fun y _ => ?_) (cY := convex_stdSimplex ℝ (Fin mA)) (ne_Y := hYne)
    (kY := isCompact_stdSimplex ℝ (Fin mA)) (hfx := fun x _ => ?_) (hfx' := fun x _ => ?_)
  · obtain ⟨xs, hxs, ys, hys, hsad⟩ := key
    refine ⟨pay M ys xs, ⟨⟨ys, hys⟩, fun b => ?_⟩, ⟨⟨xs, hxs⟩, fun a => ?_⟩⟩
    · have := hsad _ (single_mem b) ys hys
      beta_reduce at this; rwa [pay_single_x] at this
    · have := hsad xs hxs _ (single_mem a)
      beta_reduce at this; rwa [pay_single_y] at this
  · have : Continuous (fun x : Fin mB → ℝ => pay M y x) := by unfold pay; fun_prop
    exact this.lowerSemicontinuous.lowerSemicontinuousOn _
  · rw [pay_lin_x M y]
    exact (LinearMap.convexOn _ (convex_stdSimplex ℝ (Fin mB))).quasiconvexOn
  · have : Continuous (fun y : Fin mA → ℝ => pay M y x) := by unfold pay; fun_prop
    exact this.upperSemicontinuous.upperSemicontinuousOn _
  · rw [pay_lin_y M x]
    exact (LinearMap.concaveOn _ (convex_stdSimplex ℝ (Fin mA))).quasiconcaveOn

end MG

section RD

lemma round_dist {k : ℕ} (hk : 0 < k) (μ : Dist k) (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / (k : ℝ)) :
    ∃ μ' : Dist k, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin k → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, μ.1 i * g i - k * p ≤ ∑ i, μ'.1 i * g i := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨a0, _, ha0⟩ := Finset.exists_max_image Finset.univ μ.1 hne
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmax : 1 / (k : ℝ) ≤ μ.1 a0 := by
    rw [div_le_iff₀ hkpos]
    calc (1 : ℝ) = ∑ i, μ.1 i := μ.2.2.symm
      _ ≤ ∑ _i : Fin k, μ.1 a0 := Finset.sum_le_sum fun i _ => ha0 i (Finset.mem_univ _)
      _ = μ.1 a0 * k := by simp [mul_comm]
  set c : Fin k → ℝ := fun i => if μ.1 i < p then μ.1 i else 0 with hc
  set R : ℝ := ∑ i, c i with hR
  have hc0 : ∀ i, 0 ≤ c i := fun i => by simp only [hc]; split_ifs <;> [exact μ.2.1 i; exact le_rfl]
  have hcp : ∀ i, c i ≤ p := fun i => by
    simp only [hc]; split_ifs with h <;> [exact h.le; exact hp0.le]
  have hRk : R ≤ k * p := by
    calc R ≤ ∑ _i : Fin k, p := Finset.sum_le_sum fun i _ => hcp i
      _ = k * p := by simp
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => hc0 i
  have ha0c : c a0 = 0 := by
    simp only [hc]; rw [if_neg]; push Not; exact hp.trans hmax
  let f : Fin k → ℝ := fun i => μ.1 i - c i + (if i = a0 then R else 0)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    have : 0 ≤ μ.1 i - c i := by
      simp only [hc]; split_ifs <;> simp [μ.2.1 i]
    have h2 : 0 ≤ (if i = a0 then R else 0) := by split_ifs <;> simp [hR0]
    exact add_nonneg this h2
  have hfs : ∑ i, f i = 1 := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, μ.2.2]
    rw [← hR]; ring
  refine ⟨⟨f, hf0, hfs⟩, fun i hi => ?_, fun g hg => ?_⟩
  · show p ≤ f i
    by_cases h : i = a0
    · subst h
      have : f i = μ.1 i - c i + R := by simp [f]
      rw [this, ha0c]; linarith [hp.trans hmax]
    · have : f i = μ.1 i - c i := by simp [f, h]
      by_contra hlt
      push_neg at hlt
      have hi' : f i ≠ 0 := hi
      rw [this] at hlt hi'
      by_cases hh : μ.1 i < p
      · have : c i = μ.1 i := by simp [hc, hh]
        rw [this] at hi'; simp at hi'
      · have : c i = 0 := by simp [hc, hh]
        rw [this] at hlt; linarith [not_lt.mp hh]
  · show _ ≤ ∑ i, f i * g i
    have h1 : ∑ i, f i * g i = ∑ i, (μ.1 i * g i - c i * g i) + R * g a0 := by
      simp only [f, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      simp [ite_mul]
    rw [h1, Finset.sum_sub_distrib]
    have h2 : ∑ i, c i * g i ≤ R := Finset.sum_le_sum fun i _ => by
      calc c i * g i ≤ c i * 1 := mul_le_mul_of_nonneg_left (hg i).2 (hc0 i)
        _ = c i := mul_one _
    have h3 : 0 ≤ R * g a0 := mul_nonneg hR0 (hg a0).1
    linarith

end RD
section S1
variable {n mA mB : ℕ}

lemma stepKernel_fst (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n mA mB) (s' : Fin n) :
    stepKernel G σ τ t y {w | w.1 = s'} =
      ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s') := by
  have h1 : stepKernel G σ τ t y =
      (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  have hm : MeasurableSet {z : Stage n mA mB | z.1 = s'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [h1, stepPMF, PMF.toMeasure_bind_apply _ _ _ hm]
  have key : ∀ s'' : Fin n,
      ((σ (histOf y) s'').toPMF.bind fun a => (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).toMeasure
        {z | z.1 = s'} = if s'' = s' then 1 else 0 := by
    intro s''
    have hsup : ∀ w ∈ ((σ (histOf y) s'').toPMF.bind fun a =>
        (τ (histOf y) s'').toPMF.map fun b => (s'', a, b)).support, w.1 = s'' := by
      intro w hw
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
      obtain ⟨a, _, b, _, rfl⟩ := hw
      rfl
    by_cases h : s'' = s'
    · rw [if_pos h]
      refine (PMF.toMeasure_apply_eq_one_iff _ hm).mpr ?_
      intro w hw; simp [hsup w hw, h]
    · rw [if_neg h]
      refine (PMF.toMeasure_apply_eq_zero_iff _ hm).mpr ?_
      rw [Set.disjoint_left]
      intro w hw hw'; exact h ((hsup w hw).symm.trans hw')
  simp_rw [key]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq]
  simp [Dist.toPMF, PMF.ofFintype_apply]

end S1

instance playMeasure_prob' {n mA mB : ℕ} (G : CSG n mA mB) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) : IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

section S1b
variable {n mA mB : ℕ}

lemma prod_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB)) (hA : MeasurableSet A) :
    playMeasure G σ τ s {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} =
      ∫⁻ y, stepKernel G σ τ t y (Prod.mk y ⁻¹' A)
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t)) := by
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n mA mB)
    (μ₀ := (initPMF σ τ s).toMeasure) (κ := stepKernel G σ τ) (a := t)
  have hg : Measurable (fun x : Play n mA mB =>
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1))) := by fun_prop
  have hT' : playMeasure G σ τ s = Kernel.trajMeasure (initPMF σ τ s).toMeasure (stepKernel G σ τ) := rfl
  rw [← hT'] at hlem
  show playMeasure G σ τ s (_ ⁻¹' A) = _
  rw [← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]

lemma joint_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (z : Stage n mA mB) (s' : Fin n) :
    playMeasure G σ τ s {ω | ω t = z ∧ (ω (t + 1)).1 = s'} =
      ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s') * playMeasure G σ τ s {ω | ω t = z} := by
  set A : Set (((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB) :=
    {p | p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z ∧ p.2.1 = s'} with hAdef
  have hA : MeasurableSet A := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB |
        p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
      measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈ A} := by
    ext ω; simp [hAdef, Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) := by fun_prop
  have hB : MeasurableSet {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have e2 : {ω : Play n mA mB | ω t = z} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) ⁻¹'
        {y | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z} := by
    ext ω; simp [Preorder.frestrictLe]
  rw [e, prod_step G σ τ s t A hA, e2, ← Measure.map_apply hf hB]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n mA mB,
      stepKernel G σ τ t y (Prod.mk y ⁻¹' A) =
      {y : (i : Finset.Iic t) → Stage n mA mB | y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z}.indicator
        (fun _ => ENNReal.ofReal ((G.δ z.1 z.2.1 z.2.2).1 s')) y := by
    intro y
    by_cases h : y ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = z
    · have : Prod.mk y ⁻¹' A = {w | w.1 = s'} := by ext w; simp [hAdef, h]
      rw [this, stepKernel_fst, Set.indicator_of_mem (by exact h)]
      rw [h]
    · have : Prod.mk y ⁻¹' A = ∅ := by ext w; simp [hAdef, h]
      rw [this, Set.indicator_of_notMem (by exact h)]; simp
  simp_rw [h2]
  rw [lintegral_indicator hB, setLIntegral_const]

lemma bad_step (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Stage n mA mB)) (hW : ∀ y, stepKernel G σ τ t y W = 0) :
    playMeasure G σ τ s {ω | ω (t + 1) ∈ W} = 0 := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W} :=
    hWm.preimage measurable_snd
  have e : {ω : Play n mA mB | ω (t + 1) ∈ W} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
        {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W}} := rfl
  rw [e, prod_step G σ τ s t _ hA]
  simp [hW]

lemma init_marg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (W : Set (Stage n mA mB)) :
    playMeasure G σ τ s {ω | ω 0 ∈ W} = (initPMF σ τ s).toMeasure W := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  unfold playMeasure Kernel.trajMeasure
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) := by fun_prop
  have e : {ω : Play n mA mB | ω 0 ∈ W} =
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) ⁻¹'
        {y | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} := by
    ext ω; simp [Preorder.frestrictLe]
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n mA mB | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ W} :=
    hWm.preimage (measurable_pi_apply _)
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_apply (by fun_prop) hm2]
  congr 1

end S1b

section S2
variable {n mA mB : ℕ}

lemma meas_stage (t : ℕ) : Measurable (fun ω : Play n mA mB => ω t) := by fun_prop

lemma integrable_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    Integrable (fun ω : Play n mA mB => φ (ω t)) (playMeasure G σ τ s) := by
  have h : Integrable φ ((playMeasure G σ τ s).map (fun ω : Play n mA mB => ω t)) := Integrable.of_finite
  exact (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
    (meas_stage t).aemeasurable).mp h

lemma E_stage (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ τ s) =
      ∑ z, φ z * (playMeasure G σ τ s {ω | ω t = z}).toReal := by
  set P := playMeasure G σ τ s with hP
  have : ∫ ω, φ (ω t) ∂P = ∫ x, φ x ∂(P.map (fun a : Play n mA mB => a t)) := by
    rw [integral_map (meas_stage t).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [this, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.real, Measure.map_apply (meas_stage t) (measurableSet_singleton _), smul_eq_mul, mul_comm]
  rfl

lemma E_succ (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) (t : ℕ) :
    ∫ ω, u (ω (t + 1)).1 ∂(playMeasure G σ τ s) =
      ∫ ω, (∑ s', (G.δ (ω t).1 (ω t).2.1 (ω t).2.2).1 s' * u s') ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have hs : Measurable (fun a : Play n mA mB => (a (t + 1)).1) := by fun_prop
  have h1 : ∫ ω, u (ω (t + 1)).1 ∂P = ∫ x, u x ∂(P.map (fun a : Play n mA mB => (a (t + 1)).1)) := by
    rw [integral_map hs.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rw [h1, integral_fintype (Integrable.of_finite)]
  have h3 : ∀ s' : Fin n, (P.map (fun a : Play n mA mB => (a (t + 1)).1)).real {s'} =
      ∑ z : Stage n mA mB, (G.δ z.1 z.2.1 z.2.2).1 s' * (P {ω | ω t = z}).toReal := by
    intro s'
    rw [Measure.real, Measure.map_apply hs (measurableSet_singleton _)]
    have e : (fun a : Play n mA mB => (a (t + 1)).1) ⁻¹' {s'} =
        ⋃ z ∈ (Finset.univ : Finset (Stage n mA mB)), {ω : Play n mA mB | ω t = z ∧ (ω (t + 1)).1 = s'} := by
      ext ω; simp
    rw [e, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hP, joint_gen, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((G.δ z.1 z.2.1 z.2.2).2.1 s')]
      · intro z _
        exact ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    · intro z _ z' _ hzz
      refine Set.disjoint_left.mpr fun ω h h' => hzz (h.1.symm.trans h'.1)
    · intro z _
      exact (measurableSet_eq_fun (meas_stage t) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  simp_rw [smul_eq_mul, h3]
  rw [E_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') t]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s' _ => by ring

end S2

section S3
variable {n mA mB : ℕ}

/-- one-step defect of `u` at stage `z` -/
def Dst (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (z : Stage n mA mB) : ℝ :=
  (1 - lam) * r z.1 z.2.1 z.2.2 + lam * (∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') - u z.1

lemma E_init (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (u : Fin n → ℝ) :
    ∫ ω, u (ω 0).1 ∂(playMeasure G σ τ s) = u s := by
  set P := playMeasure G σ τ s with hP
  have h0 : P {ω | ω 0 ∈ {z : Stage n mA mB | z.1 ≠ s}} = 0 := by
    rw [hP, init_marg]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [initPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, _, b, _, rfl⟩ := hw
    exact hw' rfl
  have hae : ∀ᵐ ω ∂P, (ω 0).1 = s := by
    rw [ae_iff]; simpa using h0
  rw [integral_congr_ae (g := fun _ => u s) (hae.mono fun ω h => by simp [h])]
  simp

lemma ident (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ N * u (ω N).1) ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have iS : ∀ M : ℕ, Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range M, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) P := fun M =>
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : ∀ M : ℕ, Integrable (fun ω : Play n mA mB => u (ω M).1) P := fun M =>
    integrable_stage G σ τ s (fun z => u z.1) M
  induction N with
  | zero => simpa using E_init G σ τ s u
  | succ N ih =>
    have iD : Integrable (fun ω : Play n mA mB => Dst G r lam u (ω N)) P := integrable_stage G σ τ s _ N
    have iDU : Integrable (fun ω : Play n mA mB => ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') P :=
      integrable_stage G σ τ s (fun z => ∑ s', (G.δ z.1 z.2.1 z.2.2).1 s' * u s') N
    have e : ∀ ω : Play n mA mB, (∑ t ∈ Finset.range (N + 1), (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 +
        lam ^ (N + 1) * u (ω (N + 1)).1) =
        (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N * u (ω N).1)
        + lam ^ N * Dst G r lam u (ω N) +
        lam ^ (N + 1) * (u (ω (N + 1)).1 - ∑ s', (G.δ (ω N).1 (ω N).2.1 (ω N).2.2).1 s' * u s') := by
      intro ω; rw [Finset.sum_range_succ]; simp only [Dst]; ring
    simp_rw [e]
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_sub (iU _) iDU,
      E_succ, ih, Finset.sum_range_succ]
    · ring
    · exact (iS N).add ((iU N).const_mul _)
    · exact iD.const_mul _
    · exact ((iS N).add ((iU N).const_mul _)).add (iD.const_mul _)
    · exact ((iU _).sub iDU).const_mul _

end S3


section SPA
variable {n mA mB : ℕ}
lemma stepPMF_apply (H : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (h : List (Stage n mA mB)) (cur : Stage n mA mB) (z : Stage n mA mB) :
    stepPMF H σ τ h cur z =
      ENNReal.ofReal ((H.δ cur.1 cur.2.1 cur.2.2).1 z.1) *
        (ENNReal.ofReal ((σ h z.1).1 z.2.1) * ENNReal.ofReal ((τ h z.1).1 z.2.2)) := by
  obtain ⟨s', a, b⟩ := z
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply, Dist.toPMF, PMF.ofFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · simp
    · intro a' _ ha'
      simp [Finset.sum_eq_zero, Ne.symm ha']
    · simp
  · intro s'' _ hs''
    simp [hs'', Ne.symm hs'']
  · simp


end SPA

section ST
variable {n mA mB : ℕ}

lemma step_marg (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Stage n mA mB)) :
    playMeasure G σ τ s {ω | ω (t + 1) ∈ W} =
      ∫⁻ y, stepKernel G σ τ t y W
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t)) := by
  have hWm : MeasurableSet W := (Set.toFinite W).measurableSet
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W} :=
    hWm.preimage measurable_snd
  have e : {ω : Play n mA mB | ω (t + 1) ∈ W} =
      {ω | (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ω, ω (t + 1)) ∈
        {p : ((i : Finset.Iic t) → Stage n mA mB) × Stage n mA mB | p.2 ∈ W}} := rfl
  rw [e, prod_step G σ τ s t _ hA]
  rfl

lemma initPMF_apply (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) (z : Stage n mA mB) :
    initPMF σ τ s z = if z.1 = s then
      ENNReal.ofReal ((σ [] s).1 z.2.1) * ENNReal.ofReal ((τ [] s).1 z.2.2) else 0 := by
  obtain ⟨s', a, b⟩ := z
  simp only [initPMF, PMF.bind_apply, PMF.map_apply, Dist.toPMF, PMF.ofFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h : s' = s <;> simp [h]
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  · intro a' _ ha'
    simp [Finset.sum_eq_zero, Ne.symm ha']
  · simp

/-- law of the stage at time `t` when Player 1 is stationary: the `a`-coordinate factors out. -/
lemma law_fact1 (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Strategy₂ n mA mB) (s0 : Fin n) (t : ℕ) :
    ∃ Q : Fin n → Fin mB → ℝ, ∀ s a b,
      (playMeasure G (σ.toStrategy mB) τ s0 {ω | ω t = (s, a, b)}).toReal = (σ s).1 a * Q s b := by
  cases t with
  | zero =>
    refine ⟨fun s b => if s = s0 then (τ [] s0).1 b else 0, fun s a b => ?_⟩
    have := init_marg G (σ.toStrategy mB) τ s0 {(s, a, b)}
    have e : {ω : Play n mA mB | ω 0 = (s, a, b)} = {ω | ω 0 ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by
      ext ω; simp
    rw [e, this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), initPMF_apply]
    by_cases h : s = s0
    · simp [h, Stationary₁.toStrategy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((σ s0).2.1 a),
        ENNReal.toReal_ofReal ((τ [] s0).2.1 b)]
    · simp [h]
  | succ t =>
    set μ := (playMeasure G (σ.toStrategy mB) τ s0).map
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) with hμ
    refine ⟨fun s b => (∫⁻ y, ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((τ (histOf y) s).1 b) ∂μ).toReal, fun s a b => ?_⟩
    have e : {ω : Play n mA mB | ω (t + 1) = (s, a, b)} =
        {ω | ω (t + 1) ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by ext ω; simp
    rw [e, step_marg]
    have h2 : ∀ y, stepKernel G (σ.toStrategy mB) τ t y {(s, a, b)} =
        ENNReal.ofReal ((σ s).1 a) * (ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((τ (histOf y) s).1 b)) := by
      intro y
      have h1 : stepKernel G (σ.toStrategy mB) τ t y =
        (stepPMF G (σ.toStrategy mB) τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
      rw [h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
      simp only [Stationary₁.toStrategy]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((σ s).2.1 a)]

lemma law_fact2 (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Stationary₂ n mB) (s0 : Fin n) (t : ℕ) :
    ∃ Q : Fin n → Fin mA → ℝ, ∀ s a b,
      (playMeasure G σ (τ.toStrategy mA) s0 {ω | ω t = (s, a, b)}).toReal = (τ s).1 b * Q s a := by
  cases t with
  | zero =>
    refine ⟨fun s a => if s = s0 then (σ [] s0).1 a else 0, fun s a b => ?_⟩
    have := init_marg G σ (τ.toStrategy mA) s0 {(s, a, b)}
    have e : {ω : Play n mA mB | ω 0 = (s, a, b)} = {ω | ω 0 ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by
      ext ω; simp
    rw [e, this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), initPMF_apply]
    by_cases h : s = s0
    · simp [h, Stationary₂.toStrategy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((τ s0).2.1 b),
        ENNReal.toReal_ofReal ((σ [] s0).2.1 a), mul_comm]
    · simp [h]
  | succ t =>
    set μ := (playMeasure G σ (τ.toStrategy mA) s0).map
      (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) with hμ
    refine ⟨fun s a => (∫⁻ y, ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((σ (histOf y) s).1 a) ∂μ).toReal, fun s a b => ?_⟩
    have e : {ω : Play n mA mB | ω (t + 1) = (s, a, b)} =
        {ω | ω (t + 1) ∈ ({(s, a, b)} : Set (Stage n mA mB))} := by ext ω; simp
    rw [e, step_marg]
    have h2 : ∀ y, stepKernel G σ (τ.toStrategy mA) t y {(s, a, b)} =
        ENNReal.ofReal ((τ s).1 b) * (ENNReal.ofReal ((G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s) *
      ENNReal.ofReal ((σ (histOf y) s).1 a)) := by
      intro y
      have h1 : stepKernel G σ (τ.toStrategy mA) t y =
        (stepPMF G σ (τ.toStrategy mA) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
      rw [h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
      simp only [Stationary₂.toStrategy]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ((τ s).2.1 b)]

lemma E_stat1 (G : CSG n mA mB) (σ : Stationary₁ n mA) (τ : Strategy₂ n mA mB) (s0 : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G (σ.toStrategy mB) τ s0) =
      ∫ ω, (∑ a, (σ (ω t).1).1 a * φ ((ω t).1, a, (ω t).2.2)) ∂(playMeasure G (σ.toStrategy mB) τ s0) := by
  obtain ⟨Q, hQ⟩ := law_fact1 G σ τ s0 t
  rw [E_stage G _ τ s0 (fun z => φ z) t,
    E_stage G _ τ s0 (fun z => ∑ a, (σ z.1).1 a * φ (z.1, a, z.2.2)) t]
  simp only [Fintype.sum_prod_type, hQ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∑ a', (∑ a, (σ s).1 a * φ (s, a, b)) * ((σ s).1 a' * Q s b) =
      (∑ a, (σ s).1 a * φ (s, a, b)) * Q s b := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, (σ s).2.2, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma E_stat2 (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Stationary₂ n mB) (s0 : Fin n)
    (φ : Stage n mA mB → ℝ) (t : ℕ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ (τ.toStrategy mA) s0) =
      ∫ ω, (∑ b, (τ (ω t).1).1 b * φ ((ω t).1, (ω t).2.1, b)) ∂(playMeasure G σ (τ.toStrategy mA) s0) := by
  obtain ⟨Q, hQ⟩ := law_fact2 G σ τ s0 t
  rw [E_stage G σ _ s0 (fun z => φ z) t,
    E_stage G σ _ s0 (fun z => ∑ b, (τ z.1).1 b * φ (z.1, z.2.1, b)) t]
  simp only [Fintype.sum_prod_type, hQ]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ b', (∑ b, (τ s).1 b * φ (s, a, b)) * ((τ s).1 b' * Q s a) =
      (∑ b, (τ s).1 b * φ (s, a, b)) * Q s a := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, (τ s).2.2, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

end ST
section S4
variable {n mA mB : ℕ}

lemma disc_bounds (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (ω : Play n mA mB) (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 ≤ discObj r lam ω ∧
    discObj r lam ω ≤ ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N := by
  set f : ℕ → ℝ := fun t => lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (pow_nonneg h0 t) (hr _ _ _).1
  have hfl : ∀ t, f t ≤ lam ^ t := fun t => mul_le_of_le_one_right (pow_nonneg h0 t) (hr _ _ _).2
  have hg : Summable (fun t : ℕ => lam ^ t) := summable_geometric_of_lt_one h0 h1
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hfl hg
  have hsum := hs.sum_add_tsum_nat_add N
  have ht0 : 0 ≤ ∑' i, f (i + N) := tsum_nonneg fun i => hf0 _
  have hsN : Summable (fun i : ℕ => f (i + N)) := (summable_nat_add_iff N).mpr hs
  have ht1 : ∑' i, f (i + N) ≤ lam ^ N / (1 - lam) := by
    have : ∑' i : ℕ, lam ^ (i + N) = lam ^ N / (1 - lam) := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; field_simp
    rw [← this]
    exact Summable.tsum_le_tsum (fun i => hfl _) hsN ((summable_nat_add_iff N).mpr hg)
  have hd : discObj r lam ω = (1 - lam) * ∑' t, f t := rfl
  have hps : ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 =
      (1 - lam) * ∑ t ∈ Finset.range N, f t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; simp only [hf]; ring
  have h1' : 0 < 1 - lam := by linarith
  rw [hps, hd, ← hsum]
  constructor
  · nlinarith
  · have : (1 - lam) * ∑' i, f (i + N) ≤ lam ^ N := by
      calc (1 - lam) * ∑' i, f (i + N) ≤ (1 - lam) * (lam ^ N / (1 - lam)) :=
            mul_le_mul_of_nonneg_left ht1 h1'.le
        _ = lam ^ N := by field_simp
    nlinarith

lemma disc_integrable (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Integrable (discObj r lam) (playMeasure G σ τ s) := by
  have hm : Measurable (discObj r lam) := by
    refine measurable_of_tendsto_metrizable (f := fun N ω => ∑ t ∈ Finset.range N,
      (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (fun N => ?_) ?_
    · refine Finset.measurable_sum _ fun t _ => ?_
      exact (Measurable.of_discrete (f := fun z : Stage n mA mB => (1 - lam) * lam ^ t * r z.1 z.2.1 z.2.2)).comp
        (meas_stage t)
    · rw [tendsto_pi_nhds]
      intro ω
      have hl : Filter.Tendsto (fun N : ℕ => lam ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => discObj r lam ω - lam ^ N)
        (h := fun _ => discObj r lam ω) ?_ tendsto_const_nhds (fun N => ?_) (fun N => ?_)
      · simpa using (tendsto_const_nhds (x := discObj r lam ω)).sub hl
      · linarith [(disc_bounds r hr lam h0 h1 ω N).2]
      · exact (disc_bounds r hr lam h0 h1 ω N).1
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  have := disc_bounds r hr lam h0 h1 ω 0
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero] at this
  have hn : 0 ≤ discObj r lam ω := this.1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]; linarith [this.2]

end S4

section S5
variable {n mA mB : ℕ}

lemma ps_split (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (N : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
        ∂(playMeasure G σ τ s) =
      u s + ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)
      - lam ^ N * ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := by
  have h := ident G σ τ s r lam u N
  have iS : Integrable (fun ω : Play n mA mB =>
      ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
    integrable_finsetSum _ fun t _ =>
      (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
  have iU : Integrable (fun ω : Play n mA mB => u (ω N).1) (playMeasure G σ τ s) :=
    integrable_stage G σ τ s (fun z => u z.1) N
  rw [integral_add iS (iU.const_mul _), integral_const_mul] at h
  linarith

lemma upper_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu0 : ∀ s, 0 ≤ u s) (hD : ∀ t, ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0) :
    expect G σ τ s (discObj r lam) ≤ u s := by
  have key : ∀ N : ℕ, expect G σ τ s (discObj r lam) ≤ u s + lam ^ N := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : expect G σ τ s (discObj r lam) ≤
        ∫ ω, (∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2 + lam ^ N)
          ∂(playMeasure G σ τ s) :=
      integral_mono (disc_integrable G σ τ s r hr lam h0 h1) (iS.add (integrable_const _))
        fun ω => (disc_bounds r hr lam h0 h1 ω N).2
    rw [integral_add iS (integrable_const _), ps_split G σ τ s r lam u N] at hle
    have hu1 : (playMeasure G σ τ s).real Set.univ = 1 := by simp
    simp only [integral_const, hu1, smul_eq_mul, one_mul] at hle
    have h2 : 0 ≤ ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) := integral_nonneg fun ω => hu0 _
    have h3 : ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) ≤ 0 :=
      Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 t) (hD t)
    nlinarith [mul_nonneg (pow_nonneg h0 N) h2]
  refine ge_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s + lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).add (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

lemma lower_bound (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (u : Fin n → ℝ)
    (hu1 : ∀ s, u s ≤ 1) (hD : ∀ t, 0 ≤ ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s)) :
    u s ≤ expect G σ τ s (discObj r lam) := by
  have key : ∀ N : ℕ, u s - lam ^ N ≤ expect G σ τ s (discObj r lam) := by
    intro N
    have iS : Integrable (fun ω : Play n mA mB =>
        ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2) (playMeasure G σ τ s) :=
      integrable_finsetSum _ fun t _ =>
        (integrable_stage G σ τ s (fun z => r z.1 z.2.1 z.2.2) t).const_mul ((1 - lam) * lam ^ t)
    have hle : ∫ ω, ∑ t ∈ Finset.range N, (1 - lam) * lam ^ t * r (ω t).1 (ω t).2.1 (ω t).2.2
          ∂(playMeasure G σ τ s) ≤ expect G σ τ s (discObj r lam) :=
      integral_mono iS (disc_integrable G σ τ s r hr lam h0 h1) fun ω => (disc_bounds r hr lam h0 h1 ω N).1
    rw [ps_split G σ τ s r lam u N] at hle
    have h2 : ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ 1 := by
      calc ∫ ω, u (ω N).1 ∂(playMeasure G σ τ s) ≤ ∫ ω, (1 : ℝ) ∂(playMeasure G σ τ s) :=
            integral_mono (integrable_stage G σ τ s (fun z => u z.1) N) (integrable_const _) fun ω => hu1 _
        _ = 1 := by simp
    have h3 : 0 ≤ ∑ t ∈ Finset.range N, lam ^ t * ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg h0 t) (hD t)
    nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 N)]
  refine le_of_tendsto' (x := Filter.atTop) (f := fun N : ℕ => u s - lam ^ N) ?_ key
  simpa using (tendsto_const_nhds (x := u s)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

end S5




section S6
variable {n : ℕ}
lemma dsum_le {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (M : ℝ) (h : ∀ i, ρ i ≤ M) : ∑ i, μ.1 i * ρ i ≤ M := by
  calc ∑ i, μ.1 i * ρ i ≤ ∑ i, μ.1 i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = M := by rw [← Finset.sum_mul, μ.2.2, one_mul]

lemma dsum_ge {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (m : ℝ) (h : ∀ i, m ≤ ρ i) : m ≤ ∑ i, μ.1 i * ρ i := by
  calc m = ∑ i, μ.1 i * m := by rw [← Finset.sum_mul, μ.2.2, one_mul]
    _ ≤ ∑ i, μ.1 i * ρ i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)

lemma dsum_dist {k : ℕ} (μ : Dist k) (ρ ρ' : Fin k → ℝ) (d : ℝ) (h : ∀ i, |ρ i - ρ' i| ≤ d) :
    |∑ i, μ.1 i * ρ i - ∑ i, μ.1 i * ρ' i| ≤ d := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (μ.1 i * ρ i - μ.1 i * ρ' i)| ≤ ∑ i, |μ.1 i * ρ i - μ.1 i * ρ' i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, μ.1 i * d := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (μ.2.1 i)]
        exact mul_le_mul_of_nonneg_left (h i) (μ.2.1 i)
    _ = d := by rw [← Finset.sum_mul, μ.2.2, one_mul]

/-- abstract Banach fixed point with `[0,1]` range -/
lemma fix_exists (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) (hN : 0 < n) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (hd : ∀ ρ ρ' s, |Ψ ρ s - Ψ ρ' s| ≤ lam * dist ρ ρ')
    (hle : ∀ ρ M s, (∀ s', ρ s' ≤ M) → Ψ ρ s ≤ (1 - lam) + lam * M)
    (hge : ∀ ρ m s, (∀ s', m ≤ ρ s') → lam * m ≤ Ψ ρ s) :
    ∃ u : Fin n → ℝ, Ψ u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  have : Nonempty (Fin n → ℝ) := ⟨fun _ => 0⟩
  have hK : ((Real.toNNReal lam : NNReal) : ℝ) = lam := Real.coe_toNNReal _ h0
  have hc : ContractingWith (Real.toNNReal lam) Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hK]; simpa using h1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [hK]
    refine (dist_pi_le_iff (by positivity)).mpr fun s => ?_
    rw [Real.dist_eq]; exact hd x y s
  refine ⟨ContractingWith.fixedPoint Ψ hc, ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc, ?_⟩
  set u := ContractingWith.fixedPoint Ψ hc
  have hfix : Ψ u = u := ContractingWith.fixedPoint_isFixedPt (f := Ψ) hc
  have : Nonempty (Fin n) := ⟨⟨0, hN⟩⟩
  obtain ⟨smax, _, hmax⟩ := Finset.exists_max_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨smin, _, hmin⟩ := Finset.exists_min_image Finset.univ u ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hM : u smax ≤ 1 := by
    have := hle u (u smax) smax fun s' => hmax s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  have hm : 0 ≤ u smin := by
    have := hge u (u smin) smin fun s' => hmin s' (Finset.mem_univ _)
    rw [hfix] at this
    nlinarith
  intro s
  exact ⟨le_trans hm (hmin s (Finset.mem_univ _)), le_trans (hmax s (Finset.mem_univ _)) hM⟩

end S6

section SH
variable {n mA mB : ℕ}

def mval (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) : ℝ :=
  Classical.choose (matrix_game M hA hB)

lemma mval_spec (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) :
    (∃ σ : Dist mA, ∀ b, mval hA hB M ≤ ∑ a, σ.1 a * M a b) ∧
      (∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * M a b ≤ mval hA hB M) :=
  Classical.choose_spec (matrix_game M hA hB)

lemma guar_le (M : Fin mA → Fin mB → ℝ) (σ : Dist mA) (τ : Dist mB) (x y : ℝ)
    (hσ : ∀ b, x ≤ ∑ a, σ.1 a * M a b) (hτ : ∀ a, ∑ b, τ.1 b * M a b ≤ y) : x ≤ y := by
  have h1 : x ≤ ∑ b, τ.1 b * ∑ a, σ.1 a * M a b := by
    calc x = ∑ b, τ.1 b * x := by rw [← Finset.sum_mul, τ.2.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hσ b) (τ.2.1 b)
  have h2 : ∑ b, τ.1 b * ∑ a, σ.1 a * M a b = ∑ a, σ.1 a * ∑ b, τ.1 b * M a b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, σ.1 a * ∑ b, τ.1 b * M a b ≤ y := dsum_le σ _ y hτ
  linarith

lemma mval_lip (hA : 0 < mA) (hB : 0 < mB) (M M' : Fin mA → Fin mB → ℝ) (d : ℝ)
    (h : ∀ a b, |M a b - M' a b| ≤ d) : mval hA hB M ≤ mval hA hB M' + d := by
  obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec hA hB M
  obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec hA hB M'
  refine guar_le M' σ τ (mval hA hB M - d) _ (fun b => ?_) hτ |> fun h' => by linarith
  have := dsum_dist σ (fun a => M a b) (fun a => M' a b) d (fun a => h a b)
  have h2 := (abs_le.mp this).2
  linarith [hσ b]

lemma mval_le_const (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) (c : ℝ)
    (h : ∀ a b, M a b ≤ c) : mval hA hB M ≤ c := by
  obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec hA hB M
  refine le_trans (hσ ⟨0, hB⟩) (dsum_le σ _ c fun a => h a _)

lemma mval_ge_const (hA : 0 < mA) (hB : 0 < mB) (M : Fin mA → Fin mB → ℝ) (c : ℝ)
    (h : ∀ a b, c ≤ M a b) : c ≤ mval hA hB M := by
  obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec hA hB M
  refine le_trans (dsum_ge τ _ c fun b => h ⟨0, hA⟩ b) (hτ ⟨0, hA⟩)

/-- the Shapley matrix at `s` for the vector `ρ` -/
def Mρ (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (ρ : Fin n → ℝ) (s : Fin n) :
    Fin mA → Fin mB → ℝ :=
  fun a b => (1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ s'

theorem shapley_fix (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ u : Fin n → ℝ, (∀ s, 0 ≤ u s ∧ u s ≤ 1) ∧
      (∃ σ : Stationary₁ n mA, ∀ s b, u s ≤ ∑ a, (σ s).1 a * Mρ G r lam u s a b) ∧
      (∃ τ : Stationary₂ n mB, ∀ s a, ∑ b, (τ s).1 b * Mρ G r lam u s a b ≤ u s) := by
  set Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun ρ s => mval G.hA G.hB (Mρ G r lam ρ s) with hΨ
  have hL : ∀ ρ ρ' s, |Ψ ρ s - Ψ ρ' s| ≤ lam * dist ρ ρ' := by
    intro ρ ρ' s
    have hd : ∀ a b, |Mρ G r lam ρ s a b - Mρ G r lam ρ' s a b| ≤ lam * dist ρ ρ' := by
      intro a b
      simp only [Mρ]
      have := dsum_dist (G.δ s a b) ρ ρ' (dist ρ ρ') (fun i => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist ρ ρ' i)
      have e : (1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ s' -
          ((1 - lam) * r s a b + lam * ∑ s', (G.δ s a b).1 s' * ρ' s') =
          lam * (∑ s', (G.δ s a b).1 s' * ρ s' - ∑ s', (G.δ s a b).1 s' * ρ' s') := by ring
      rw [e, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left this h0
    rw [abs_le]
    constructor
    · have := mval_lip G.hA G.hB (Mρ G r lam ρ' s) (Mρ G r lam ρ s) (lam * dist ρ ρ')
        (fun a b => by rw [abs_sub_comm]; exact hd a b)
      simp only [hΨ]; linarith
    · have := mval_lip G.hA G.hB (Mρ G r lam ρ s) (Mρ G r lam ρ' s) (lam * dist ρ ρ') hd
      simp only [hΨ]; linarith
  have hU : ∀ ρ M s, (∀ s', ρ s' ≤ M) → Ψ ρ s ≤ (1 - lam) + lam * M := by
    intro ρ M s hM
    refine mval_le_const G.hA G.hB _ _ fun a b => ?_
    simp only [Mρ]
    have := dsum_le (G.δ s a b) ρ M hM
    have := (hr s a b).2
    nlinarith
  have hD : ∀ ρ m s, (∀ s', m ≤ ρ s') → lam * m ≤ Ψ ρ s := by
    intro ρ m s hm
    refine mval_ge_const G.hA G.hB _ _ fun a b => ?_
    simp only [Mρ]
    have := dsum_ge (G.δ s a b) ρ m hm
    have := (hr s a b).1
    nlinarith
  obtain ⟨u, hu, hu01⟩ := fix_exists Ψ G.hN lam h0 h1 hL hU hD
  refine ⟨u, hu01, ?_, ?_⟩
  · have : ∀ s, ∃ σ : Dist mA, ∀ b, u s ≤ ∑ a, σ.1 a * Mρ G r lam u s a b := fun s => by
      obtain ⟨⟨σ, hσ⟩, _⟩ := mval_spec G.hA G.hB (Mρ G r lam u s)
      refine ⟨σ, fun b => ?_⟩
      have := hσ b
      have e : mval G.hA G.hB (Mρ G r lam u s) = u s := congrFun hu s
      rwa [e] at this
    choose σ hσ using this
    exact ⟨σ, hσ⟩
  · have : ∀ s, ∃ τ : Dist mB, ∀ a, ∑ b, τ.1 b * Mρ G r lam u s a b ≤ u s := fun s => by
      obtain ⟨_, ⟨τ, hτ⟩⟩ := mval_spec G.hA G.hB (Mρ G r lam u s)
      refine ⟨τ, fun a => ?_⟩
      have := hτ a
      have e : mval G.hA G.hB (Mρ G r lam u s) = u s := congrFun hu s
      rwa [e] at this
    choose τ hτ using this
    exact ⟨τ, hτ⟩

end SH

section MAIN
variable {n mA mB : ℕ}

lemma expect_mem (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 ≤ expect G σ τ s (discObj r lam) ∧ expect G σ τ s (discObj r lam) ≤ 1 := by
  have hb : ∀ ω, 0 ≤ discObj r lam ω ∧ discObj r lam ω ≤ 1 := fun ω => by
    have := disc_bounds r hr lam h0 h1 ω 0
    simpa using this
  refine ⟨integral_nonneg fun ω => (hb ω).1, ?_⟩
  calc expect G σ τ s (discObj r lam) ≤ ∫ ω, (1 : ℝ) ∂(playMeasure G σ τ s) :=
        integral_mono (disc_integrable G σ τ s r hr lam h0 h1) (integrable_const _) fun ω => (hb ω).2
    _ = 1 := by simp

lemma Dst_sub (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (c : ℝ)
    (z : Stage n mA mB) :
    Dst G r lam (fun s => u s - c) z = Mρ G r lam u z.1 z.2.1 z.2.2 - u z.1 + (1 - lam) * c := by
  simp only [Dst, Mρ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (G.δ z.1 z.2.1 z.2.2).2.2]
  ring

lemma Dst_add (G : CSG n mA mB) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (c : ℝ)
    (z : Stage n mA mB) :
    Dst G r lam (fun s => u s + c) z = Mρ G r lam u z.1 z.2.1 z.2.2 - u z.1 - (1 - lam) * c := by
  simp only [Dst, Mρ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (G.δ z.1 z.2.1 z.2.2).2.2]
  ring

lemma lowerS (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu1 : ∀ s, u s ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (σ : Stationary₁ n mA)
    (hσ : ∀ s b, u s - (1 - lam) * c ≤ ∑ a, (σ s).1 a * Mρ G r lam u s a b)
    (τ : Strategy₂ n mA mB) (s0 : Fin n) :
    u s0 - c ≤ expect G (σ.toStrategy mB) τ s0 (discObj r lam) := by
  refine lower_bound G (σ.toStrategy mB) τ s0 r hr lam h0 h1 (fun s => u s - c)
    (fun s => by linarith [hu1 s]) (fun t => ?_)
  rw [E_stat1 G σ τ s0 (Dst G r lam (fun s => u s - c)) t]
  refine integral_nonneg fun ω => ?_
  show (0 : ℝ) ≤ _
  simp only [Dst_sub]
  have e : ∑ a, (σ (ω t).1).1 a * (Mρ G r lam u (ω t).1 a (ω t).2.2 - u (ω t).1 + (1 - lam) * c) =
      ∑ a, (σ (ω t).1).1 a * Mρ G r lam u (ω t).1 a (ω t).2.2 - u (ω t).1 + (1 - lam) * c := by
    have hs := (σ (ω t).1).2.2
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    ring
  rw [e]
  linarith [hσ (ω t).1 (ω t).2.2]

lemma upperS (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu0 : ∀ s, 0 ≤ u s) (c : ℝ) (hc : 0 ≤ c)
    (τ : Stationary₂ n mB)
    (hτ : ∀ s a, ∑ b, (τ s).1 b * Mρ G r lam u s a b ≤ u s + (1 - lam) * c)
    (σ : Strategy₁ n mA mB) (s0 : Fin n) :
    expect G σ (τ.toStrategy mA) s0 (discObj r lam) ≤ u s0 + c := by
  refine upper_bound G σ (τ.toStrategy mA) s0 r hr lam h0 h1 (fun s => u s + c)
    (fun s => by linarith [hu0 s]) (fun t => ?_)
  rw [E_stat2 G σ τ s0 (Dst G r lam (fun s => u s + c)) t]
  refine integral_nonpos fun ω => ?_
  show _ ≤ (0 : ℝ)
  simp only [Dst_add]
  have e : ∑ b, (τ (ω t).1).1 b * (Mρ G r lam u (ω t).1 (ω t).2.1 b - u (ω t).1 - (1 - lam) * c) =
      ∑ b, (τ (ω t).1).1 b * Mρ G r lam u (ω t).1 (ω t).2.1 b - u (ω t).1 - (1 - lam) * c := by
    have hs := (τ (ω t).1).2.2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    ring
  rw [e]
  linarith [hτ (ω t).1 (ω t).2.1]

lemma Mρ_mem (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam < 1) (u : Fin n → ℝ) (hu : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (s : Fin n) (a : Fin mA) (b : Fin mB) :
    0 ≤ Mρ G r lam u s a b ∧ Mρ G r lam u s a b ≤ 1 := by
  simp only [Mρ]
  have h2 := dsum_le (G.δ s a b) u 1 (fun i => (hu i).2)
  have h3 := dsum_ge (G.δ s a b) u 0 (fun i => (hu i).1)
  have := hr s a b
  constructor <;> nlinarith [this.1, this.2]

lemma dsum_one_sub {k : ℕ} (μ : Dist k) (M : Fin k → ℝ) :
    ∑ i, μ.1 i * (1 - M i) = 1 - ∑ i, μ.1 i * M i := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, μ.2.2]

theorem main {n mA mB : ℕ} (G : CSG n mA mB) (r : Reward n mA mB) (hr : IsReward r)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (σ : Stationary₁ n mA) (τ : Stationary₂ n mB),
      IsEpsOptimal₁ G (discObj r lam) ε (σ.toStrategy mB) ∧
      IsEpsOptimal₂ G (discObj r lam) ε (τ.toStrategy mA) ∧
      (∀ s a, (σ s).1 a ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (σ s).1 a) ∧
      (∀ s b, (τ s).1 b ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (τ s).1 b) ∧
      patienceStat σ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) ∧
      patienceStat τ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) := by
  obtain ⟨u, hu01, ⟨σ0, hσ0⟩, ⟨τ0, hτ0⟩⟩ := shapley_fix G r hr lam hlam0 hlam1
  have hmA : (0 : ℝ) < mA := by exact_mod_cast G.hA
  have hmB : (0 : ℝ) < mB := by exact_mod_cast G.hB
  set m : ℕ := max mA mB with hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hmA (by exact_mod_cast le_max_left mA mB)
  have hmAm : (mA : ℝ) ≤ m := by exact_mod_cast le_max_left mA mB
  have hmBm : (mB : ℝ) ≤ m := by exact_mod_cast le_max_right mA mB
  have h1l : 0 < 1 - lam := by linarith
  set p : ℝ := (1 - lam) * ε / (2 * (m : ℝ)) with hp
  have hp0 : 0 < p := by positivity
  have hpm : (m : ℝ) * p = (1 - lam) * ε / 2 := by
    rw [hp]; field_simp
  have hpA : p ≤ 1 / (mA : ℝ) := by
    rw [le_div_iff₀ hmA]
    nlinarith [mul_nonneg h1l.le hε0.le, mul_le_mul_of_nonneg_left hmAm hp0.le, mul_pos h1l hε0]
  have hpB : p ≤ 1 / (mB : ℝ) := by
    rw [le_div_iff₀ hmB]
    nlinarith [mul_nonneg h1l.le hε0.le, mul_le_mul_of_nonneg_left hmBm hp0.le, mul_pos h1l hε0]
  have hc0 : 0 ≤ ε / 2 := by positivity
  -- rounded strategies
  have hσr : ∀ s, ∃ μ' : Dist mA, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin mA → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, (σ0 s).1 i * g i - mA * p ≤ ∑ i, μ'.1 i * g i := fun s =>
    round_dist G.hA (σ0 s) p hp0 hpA
  have hτr : ∀ s, ∃ μ' : Dist mB, (∀ i, μ'.1 i ≠ 0 → p ≤ μ'.1 i) ∧
      ∀ g : Fin mB → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
        ∑ i, (τ0 s).1 i * g i - mB * p ≤ ∑ i, μ'.1 i * g i := fun s =>
    round_dist G.hB (τ0 s) p hp0 hpB
  choose σ' hσ'1 hσ'2 using hσr
  choose τ' hτ'1 hτ'2 using hτr
  have hMm := Mρ_mem G r hr lam hlam0 hlam1 u hu01
  have hσ'c : ∀ s b, u s - (1 - lam) * (ε / 2) ≤ ∑ a, (σ' s).1 a * Mρ G r lam u s a b := by
    intro s b
    have := hσ'2 s (fun a => Mρ G r lam u s a b) (fun a => hMm s a b)
    have h2 : (mA : ℝ) * p ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right hmAm hp0.le
    have h3 := hσ0 s b
    nlinarith
  have hτ'c : ∀ s a, ∑ b, (τ' s).1 b * Mρ G r lam u s a b ≤ u s + (1 - lam) * (ε / 2) := by
    intro s a
    have := hτ'2 s (fun b => 1 - Mρ G r lam u s a b) (fun b => by
      have := hMm s a b; constructor <;> linarith [this.1, this.2])
    rw [dsum_one_sub, dsum_one_sub] at this
    have h2 : (mB : ℝ) * p ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right hmBm hp0.le
    have h3 := hτ0 s a
    nlinarith
  have hu1 : ∀ s, u s ≤ 1 := fun s => (hu01 s).2
  have hu0 : ∀ s, 0 ≤ u s := fun s => (hu01 s).1
  -- value equals u
  have hlow0 : ∀ τ s0, u s0 ≤ expect G (σ0.toStrategy mB) τ s0 (discObj r lam) := fun τ s0 => by
    have := lowerS G r hr lam hlam0 hlam1 u hu1 0 le_rfl σ0 (fun s b => by simpa using hσ0 s b) τ s0
    simpa using this
  have hup0 : ∀ σ s0, expect G σ (τ0.toStrategy mA) s0 (discObj r lam) ≤ u s0 := fun σ s0 => by
    have := upperS G r hr lam hlam0 hlam1 u hu0 0 le_rfl τ0 (fun s a => by simpa using hτ0 s a) σ s0
    simpa using this
  have hne1 : Nonempty (Strategy₁ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hA⟩⟩
  have hne2 : Nonempty (Strategy₂ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hB⟩⟩
  have hval : ∀ s, value G (discObj r lam) s = u s := by
    intro s
    have hbdd : ∀ σ : Strategy₁ n mA mB, BddBelow (Set.range fun τ : Strategy₂ n mA mB =>
        expect G σ τ s (discObj r lam)) := fun σ =>
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact (expect_mem G σ τ s r hr lam hlam0 hlam1).1⟩
    apply le_antisymm
    · refine Real.iSup_le (fun σ => ?_) (hu0 s)
      exact (ciInf_le (hbdd σ) (τ0.toStrategy mA)).trans (hup0 σ s)
    · have h1 : u s ≤ ⨅ τ : Strategy₂ n mA mB, expect G (σ0.toStrategy mB) τ s (discObj r lam) :=
        le_ciInf fun τ => hlow0 τ s
      refine h1.trans (le_ciSup (f := fun σ : Strategy₁ n mA mB =>
        ⨅ τ : Strategy₂ n mA mB, expect G σ τ s (discObj r lam)) ⟨1, ?_⟩ (σ0.toStrategy mB))
      rintro _ ⟨σ, rfl⟩
      exact (ciInf_le (hbdd σ) (τ0.toStrategy mA)).trans
        (expect_mem G σ _ s r hr lam hlam0 hlam1).2
  refine ⟨σ', τ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [hval s]
    refine le_ciInf fun τ => ?_
    have := lowerS G r hr lam hlam0 hlam1 u hu1 (ε / 2) hc0 σ' hσ'c τ s
    linarith
  · intro s
    rw [hval s]
    refine Real.iSup_le (fun σ => ?_) (by linarith [hu0 s])
    have := upperS G r hr lam hlam0 hlam1 u hu0 (ε / 2) hc0 τ' hτ'c σ s
    linarith
  · intro s a ha; exact hσ'1 s a ha
  · intro s b hb; exact hτ'1 s b hb
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨s, rfl⟩
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < (σ' s).1 i := hi
    exact one_div_le_one_div_of_le hp0 (hσ'1 s i hpos.ne')
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨s, rfl⟩
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < (τ' s).1 i := hi
    exact one_div_le_one_div_of_le hp0 (hτ'1 s i hpos.ne')

end MAIN
end ConcurrentStochasticApprox.Approx

theorem solution {n mA mB : ℕ} (G : ConcurrentStochasticApprox.Approx.CSG n mA mB)
    (r : ConcurrentStochasticApprox.Approx.Reward n mA mB) (hr : ConcurrentStochasticApprox.Approx.IsReward r)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (σ : ConcurrentStochasticApprox.Approx.Stationary₁ n mA) (τ : ConcurrentStochasticApprox.Approx.Stationary₂ n mB),
      ConcurrentStochasticApprox.Approx.IsEpsOptimal₁ G (ConcurrentStochasticApprox.Approx.discObj r lam) ε (σ.toStrategy mB) ∧
      ConcurrentStochasticApprox.Approx.IsEpsOptimal₂ G (ConcurrentStochasticApprox.Approx.discObj r lam) ε (τ.toStrategy mA) ∧
      (∀ s a, (σ s).1 a ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (σ s).1 a) ∧
      (∀ s b, (τ s).1 b ≠ 0 → (1 - lam) * ε / (2 * (max mA mB : ℕ)) ≤ (τ s).1 b) ∧
      ConcurrentStochasticApprox.Approx.patienceStat σ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) ∧
      ConcurrentStochasticApprox.Approx.patienceStat τ ≤ 1 / ((1 - lam) * ε / (2 * (max mA mB : ℕ))) :=
  ConcurrentStochasticApprox.Approx.main G r hr lam hlam0 hlam1 ε hε0 hε1
