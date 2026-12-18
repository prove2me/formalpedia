-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T00:45:57.919862+00:00
-- url     : https://prove2.me/submissions/e08f679a-2e81-4218-9cb1-9e3203a7e0f4

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx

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
variable {n mA mB : ℕ}

lemma ae_good (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (W : Set (Stage n mA mB))
    (hW : ∀ h s' a b, a ∈ (σ h s').toPMF.support → b ∈ (τ h s').toPMF.support → (s', a, b) ∉ W) (t : ℕ) :
    playMeasure G σ τ s {ω | ω t ∈ W} = 0 := by
  cases t with
  | zero =>
    rw [init_marg]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [initPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact hW [] s a b ha hb hw'
  | succ t =>
    refine bad_step G σ τ s t W fun y => ?_
    have h1 : stepKernel G σ τ t y =
      (stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
    rw [h1]
    refine (PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet).mpr ?_
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [stepPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨s', _, a, ha, b, hb, rfl⟩ := hw
    exact hW _ s' a b ha hb hw'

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

section S7
variable {n m : ℕ}

instance dist1_subsingleton' : Subsingleton (Dist 1) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have ha := a.2.2
  have hb := b.2.2
  simp at ha hb
  rw [ha, hb]

lemma toPMF_dirac_support {k : ℕ} (i a : Fin k) (h : a ∈ (Dist.dirac i).toPMF.support) : a = i := by
  by_contra hne
  simp [Dist.toPMF, Dist.dirac, PMF.mem_support_iff, hne] at h

lemma sup'_close {ι : Type*} [Fintype ι] (H : (Finset.univ : Finset ι).Nonempty) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ a, |f a - g a| ≤ c) :
    |Finset.univ.sup' H f - Finset.univ.sup' H g| ≤ c := by
  have key : ∀ f g : ι → ℝ, (∀ a, |f a - g a| ≤ c) → Finset.univ.sup' H f ≤ Finset.univ.sup' H g + c := by
    intro f g h
    refine Finset.sup'_le _ _ fun a _ => ?_
    have := (abs_le.mp (h a)).2
    have h2 : g a ≤ Finset.univ.sup' H g := Finset.le_sup' g (Finset.mem_univ a)
    linarith
  rw [abs_le]
  have h' : ∀ a, |g a - f a| ≤ c := fun a => by rw [abs_sub_comm]; exact h a
  constructor
  · linarith [key g f h']
  · linarith [key f g h]

lemma inf'_close {ι : Type*} [Fintype ι] (H : (Finset.univ : Finset ι).Nonempty) (f g : ι → ℝ) (c : ℝ)
    (h : ∀ a, |f a - g a| ≤ c) :
    |Finset.univ.inf' H f - Finset.univ.inf' H g| ≤ c := by
  have key : ∀ f g : ι → ℝ, (∀ a, |f a - g a| ≤ c) → Finset.univ.inf' H g - c ≤ Finset.univ.inf' H f := by
    intro f g h
    refine Finset.le_inf' _ _ fun a _ => ?_
    have := (abs_le.mp (h a)).2
    have h2 : Finset.univ.inf' H g ≤ g a := Finset.inf'_le g (Finset.mem_univ a)
    have := (abs_le.mp (h a)).1
    linarith
  rw [abs_le]
  have h' : ∀ a, |g a - f a| ≤ c := fun a => by rw [abs_sub_comm]; exact h a
  constructor
  · linarith [key f g h]
  · linarith [key g f h']

lemma bell1_fix (P : CSG n m 1) (r : Reward n m 1) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ u : Fin n → ℝ, bellman₁ P r lam u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  refine fix_exists (bellman₁ P r lam) P.hN lam h0 h1 ?_ ?_ ?_
  · intro ρ ρ' s
    refine sup'_close _ _ _ _ fun a => ?_
    have : (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * ρ s' -
        ((1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * ρ' s') =
        lam * (∑ s', (P.δ s a 0).1 s' * ρ s' - ∑ s', (P.δ s a 0).1 s' * ρ' s') := by ring
    rw [this, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (dsum_dist _ _ _ _ fun i => by
      have := dist_le_pi_dist ρ ρ' i
      rwa [Real.dist_eq] at this) h0
  · intro ρ M s hM
    refine Finset.sup'_le _ _ fun a _ => ?_
    have := dsum_le (P.δ s a 0) ρ M hM
    have hr1 := (hr s a 0).2
    nlinarith
  · intro ρ mm s hm
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, P.hA⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun a => (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * ρ s')
    show lam * mm ≤ Finset.univ.sup' _ _
    rw [ha]
    have := dsum_ge (P.δ s a 0) ρ mm hm
    have hr1 := (hr s a 0).1
    nlinarith

lemma bell2_fix (P : CSG n 1 m) (r : Reward n 1 m) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ u : Fin n → ℝ, bellman₂ P r lam u = u ∧ ∀ s, 0 ≤ u s ∧ u s ≤ 1 := by
  refine fix_exists (bellman₂ P r lam) P.hN lam h0 h1 ?_ ?_ ?_
  · intro ρ ρ' s
    refine inf'_close _ _ _ _ fun a => ?_
    have : (1 - lam) * r s 0 a + lam * ∑ s', (P.δ s 0 a).1 s' * ρ s' -
        ((1 - lam) * r s 0 a + lam * ∑ s', (P.δ s 0 a).1 s' * ρ' s') =
        lam * (∑ s', (P.δ s 0 a).1 s' * ρ s' - ∑ s', (P.δ s 0 a).1 s' * ρ' s') := by ring
    rw [this, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (dsum_dist _ _ _ _ fun i => by
      have := dist_le_pi_dist ρ ρ' i
      rwa [Real.dist_eq] at this) h0
  · intro ρ M s hM
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, P.hB⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun a => (1 - lam) * r s 0 a + lam * ∑ s', (P.δ s 0 a).1 s' * ρ s')
    show Finset.univ.inf' _ _ ≤ _
    rw [ha]
    have := dsum_le (P.δ s 0 a) ρ M hM
    have hr1 := (hr s 0 a).2
    nlinarith
  · intro ρ mm s hm
    refine Finset.le_inf' _ _ fun a _ => ?_
    have := dsum_ge (P.δ s 0 a) ρ mm hm
    have hr1 := (hr s 0 a).1
    nlinarith

end S7

section S8
variable {n m : ℕ}

lemma int_Dst_zero {mA mB : ℕ} (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (s : Fin n) (r : Reward n mA mB) (lam : ℝ) (u : Fin n → ℝ) (W : Set (Stage n mA mB))
    (hW : ∀ h s' a b, a ∈ (σ h s').toPMF.support → b ∈ (τ h s').toPMF.support → (s', a, b) ∉ W)
    (hz : ∀ z, z ∉ W → Dst G r lam u z = 0) (t : ℕ) :
    ∫ ω, Dst G r lam u (ω t) ∂(playMeasure G σ τ s) = 0 := by
  have h0 := ae_good G σ τ s W hW t
  have : ∀ᵐ ω ∂(playMeasure G σ τ s), ω t ∉ W := by
    rw [ae_iff]; simpa using h0
  exact integral_eq_zero_of_ae (this.mono fun ω h => hz _ h)

theorem val1 (P : CSG n m 1) (r : Reward n m 1) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (u : Fin n → ℝ) (hu : bellman₁ P r lam u = u) (hb : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (s : Fin n) :
    discValue P r lam s = u s := by
  have hq : ∀ s a, (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s' ≤ u s := by
    intro s a
    have : (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s' ≤ bellman₁ P r lam u s :=
      Finset.le_sup' (fun a => (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s') (Finset.mem_univ a)
    rwa [hu] at this
  have hτ : ∀ τ : Strategy₂ n m 1, τ = trivial₂ n m := fun τ => Subsingleton.elim _ _
  have _ne1 : Nonempty (Strategy₂ n m 1) := ⟨trivial₂ n m⟩
  have _ne2 : Nonempty (Strategy₁ n m 1) := ⟨fun _ _ => Dist.dirac ⟨0, P.hA⟩⟩
  have hinf : ∀ σ : Strategy₁ n m 1, (⨅ τ : Strategy₂ n m 1, expect P σ τ s (discObj r lam)) =
      expect P σ (trivial₂ n m) s (discObj r lam) := by
    intro σ
    have : (fun τ : Strategy₂ n m 1 => expect P σ τ s (discObj r lam)) =
        fun _ => expect P σ (trivial₂ n m) s (discObj r lam) := funext fun τ => by rw [hτ τ]
    rw [this]; exact ciInf_const
  have hup : ∀ σ : Strategy₁ n m 1, expect P σ (trivial₂ n m) s (discObj r lam) ≤ u s := by
    intro σ
    refine upper_bound P σ _ s r hr lam h0 h1 u (fun s => (hb s).1) fun t => ?_
    refine integral_nonpos fun ω => ?_
    show Dst P r lam u (ω t) ≤ 0
    have e : (ω t).2.2 = 0 := Subsingleton.elim _ _
    simp only [Dst, e]
    linarith [hq (ω t).1 (ω t).2.1]
  -- greedy
  have hg : ∀ s, ∃ a, (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s' = u s := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, P.hA⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun a => (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s')
    refine ⟨a, ?_⟩
    have : bellman₁ P r lam u s = _ := ha
    rw [← this, hu]
  choose g hg using hg
  let σs : Strategy₁ n m 1 := fun _ s => Dist.dirac (g s)
  have hlow : u s ≤ expect P σs (trivial₂ n m) s (discObj r lam) := by
    refine lower_bound P σs _ s r hr lam h0 h1 u (fun s => (hb s).2) fun t => ?_
    refine le_of_eq (Eq.symm (int_Dst_zero P σs _ s r lam u {z | z.2.1 ≠ g z.1} ?_ ?_ t))
    · intro h s' a b ha _ hne
      exact hne (toPMF_dirac_support _ _ ha)
    · intro z hz
      have hz' : z.2.1 = g z.1 := by simpa using hz
      have e : z.2.2 = 0 := Subsingleton.elim _ _
      simp only [Dst, e, hz']
      linarith [hg z.1]
  unfold discValue value
  simp_rw [hinf]
  refine le_antisymm (ciSup_le hup) ?_
  exact le_ciSup_of_le ⟨u s, by rintro _ ⟨σ, rfl⟩; exact hup σ⟩ σs hlow

theorem val2 (P : CSG n 1 m) (r : Reward n 1 m) (hr : IsReward r) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (u : Fin n → ℝ) (hu : bellman₂ P r lam u = u) (hb : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (s : Fin n) :
    discValue P r lam s = u s := by
  have hq : ∀ s b, u s ≤ (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s' := by
    intro s b
    have : bellman₂ P r lam u s ≤ (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s' :=
      Finset.inf'_le (fun b => (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s') (Finset.mem_univ b)
    rwa [hu] at this
  have hσ : ∀ σ : Strategy₁ n 1 m, σ = trivial₁ n m := fun σ => Subsingleton.elim _ _
  have _ne1 : Nonempty (Strategy₁ n 1 m) := ⟨trivial₁ n m⟩
  have _ne2 : Nonempty (Strategy₂ n 1 m) := ⟨fun _ _ => Dist.dirac ⟨0, P.hB⟩⟩
  have hsup : (⨆ σ : Strategy₁ n 1 m, ⨅ τ : Strategy₂ n 1 m, expect P σ τ s (discObj r lam)) =
      ⨅ τ : Strategy₂ n 1 m, expect P (trivial₁ n m) τ s (discObj r lam) := by
    have : (fun σ : Strategy₁ n 1 m => ⨅ τ : Strategy₂ n 1 m, expect P σ τ s (discObj r lam)) =
        fun _ => ⨅ τ : Strategy₂ n 1 m, expect P (trivial₁ n m) τ s (discObj r lam) :=
      funext fun σ => by rw [hσ σ]
    rw [this]; exact ciSup_const
  have hlo : ∀ τ : Strategy₂ n 1 m, u s ≤ expect P (trivial₁ n m) τ s (discObj r lam) := by
    intro τ
    refine lower_bound P _ τ s r hr lam h0 h1 u (fun s => (hb s).2) fun t => ?_
    refine integral_nonneg fun ω => ?_
    show 0 ≤ Dst P r lam u (ω t)
    have e : (ω t).2.1 = 0 := Subsingleton.elim _ _
    simp only [Dst, e]
    linarith [hq (ω t).1 (ω t).2.2]
  have hg : ∀ s, ∃ b, (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s' = u s := by
    intro s
    obtain ⟨b, _, hb'⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, P.hB⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun b => (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s')
    refine ⟨b, ?_⟩
    have : bellman₂ P r lam u s = _ := hb'
    rw [← this, hu]
  choose g hg using hg
  let τs : Strategy₂ n 1 m := fun _ s => Dist.dirac (g s)
  have hhi : expect P (trivial₁ n m) τs s (discObj r lam) ≤ u s := by
    refine upper_bound P _ τs s r hr lam h0 h1 u (fun s => (hb s).1) fun t => ?_
    refine le_of_eq (int_Dst_zero P _ τs s r lam u {z | z.2.2 ≠ g z.1} ?_ ?_ t)
    · intro h s' a b _ hb' hne
      exact hne (toPMF_dirac_support _ _ hb')
    · intro z hz
      have hz' : z.2.2 = g z.1 := by simpa using hz
      have e : z.2.1 = 0 := Subsingleton.elim _ _
      simp only [Dst, e, hz']
      linarith [hg z.1]
  unfold discValue value
  rw [hsup]
  refine le_antisymm ?_ (le_ciInf hlo)
  exact (ciInf_le ⟨u s, by rintro _ ⟨τ, rfl⟩; exact hlo τ⟩ τs).trans hhi

end S8

section S9
variable {n m : ℕ}

lemma mix_mem {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (lam r : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ (1 - lam) * r + lam * ∑ i, μ.1 i * ρ i ∧ (1 - lam) * r + lam * ∑ i, μ.1 i * ρ i ≤ 1 := by
  have a := dsum_le μ ρ 1 fun i => (hρ i).2
  have b := dsum_ge μ ρ 0 fun i => (hρ i).1
  constructor <;> nlinarith [hr.1, hr.2]

lemma jensen_step {k : ℕ} (μ : Dist k) (ρ : Fin k → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (lam r : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (hr : 0 ≤ r ∧ r ≤ 1) (f : ℝ → ℝ)
    (hc : ConvexOn ℝ (Set.Icc 0 1) f) (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ x) :
    f ((1 - lam) * r + lam * ∑ i, μ.1 i * ρ i) ≤ (1 - lam) * r + lam * ∑ i, μ.1 i * f (ρ i) := by
  have hy : (∑ i, μ.1 i * ρ i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨dsum_ge μ ρ 0 fun i => (hρ i).1, dsum_le μ ρ 1 fun i => (hρ i).2⟩
  have hJ : f (∑ i, μ.1 i * ρ i) ≤ ∑ i, μ.1 i * f (ρ i) := by
    have := hc.map_sum_le (t := Finset.univ) (w := μ.1) (p := ρ) (fun i _ => μ.2.1 i) μ.2.2
      (fun i _ => ⟨(hρ i).1, (hρ i).2⟩)
    simpa [smul_eq_mul] using this
  have h2 := hc.2 (show r ∈ Set.Icc (0 : ℝ) 1 from hr) hy (show 0 ≤ 1 - lam by linarith) h0 (by ring)
  simp only [smul_eq_mul] at h2
  have h3 := hf r hr
  nlinarith

theorem main :
    (∀ {n m : ℕ} (P : CSG n m 1) (r : Reward n m 1), IsReward r → ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 0 1) → ConvexOn ℝ (Set.Icc 0 1) f →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ x) →
        (fun s => f (discValue P r lam s)) ≤ bellman₁ P r lam (fun s => f (discValue P r lam s))) ∧
    (∀ {n m : ℕ} (P : CSG n 1 m) (r : Reward n 1 m), IsReward r → ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 0 1) → ConvexOn ℝ (Set.Icc 0 1) f →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ x) →
        (fun s => f (discValue P r lam s)) ≤ bellman₂ P r lam (fun s => f (discValue P r lam s))) := by
  refine ⟨?_, ?_⟩
  · intro n m P r hr lam h0 h1 f hm hc hf
    obtain ⟨u, hu, hb⟩ := bell1_fix P r hr lam h0 h1
    have hv : (fun s => discValue P r lam s) = u := funext (val1 P r hr lam h0 h1 u hu hb)
    simp only [hv]
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, P.hA⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun a => (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s')
    have hus : u s = (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * u s' := by
      have : bellman₁ P r lam u s = _ := ha
      rw [← this, hu]
    have := jensen_step (P.δ s a 0) u hb lam (r s a 0) h0 h1 (hr s a 0) f hc hf
    show f (u s) ≤ bellman₁ P r lam (fun s => f (u s)) s
    calc f (u s) ≤ (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * f (u s') := by rw [hus]; exact this
      _ ≤ _ := Finset.le_sup' (fun a => (1 - lam) * r s a 0 + lam * ∑ s', (P.δ s a 0).1 s' * f (u s'))
          (Finset.mem_univ a)
  · intro n m P r hr lam h0 h1 f hm hc hf
    obtain ⟨u, hu, hb⟩ := bell2_fix P r hr lam h0 h1
    have hv : (fun s => discValue P r lam s) = u := funext (val2 P r hr lam h0 h1 u hu hb)
    simp only [hv]
    intro s
    show f (u s) ≤ bellman₂ P r lam (fun s => f (u s)) s
    refine Finset.le_inf' _ _ fun b _ => ?_
    have hq : u s ≤ (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s' := by
      have : bellman₂ P r lam u s ≤ (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s' :=
        Finset.inf'_le (fun b => (1 - lam) * r s 0 b + lam * ∑ s', (P.δ s 0 b).1 s' * u s')
          (Finset.mem_univ b)
      rwa [hu] at this
    have hmem := mix_mem (P.δ s 0 b) u hb lam (r s 0 b) h0 h1 (hr s 0 b)
    have := jensen_step (P.δ s 0 b) u hb lam (r s 0 b) h0 h1 (hr s 0 b) f hc hf
    exact (hm ⟨(hb s).1, (hb s).2⟩ hmem hq).trans this

end S9

end ConcurrentStochasticApprox.Approx

theorem solution :
    (∀ {n m : ℕ} (P : ConcurrentStochasticApprox.Approx.CSG n m 1) (r : ConcurrentStochasticApprox.Approx.Reward n m 1), ConcurrentStochasticApprox.Approx.IsReward r → ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 0 1) → ConvexOn ℝ (Set.Icc 0 1) f →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ x) →
        (fun s => f (ConcurrentStochasticApprox.Approx.discValue P r lam s)) ≤ ConcurrentStochasticApprox.Approx.bellman₁ P r lam (fun s => f (ConcurrentStochasticApprox.Approx.discValue P r lam s))) ∧
    (∀ {n m : ℕ} (P : ConcurrentStochasticApprox.Approx.CSG n 1 m) (r : ConcurrentStochasticApprox.Approx.Reward n 1 m), ConcurrentStochasticApprox.Approx.IsReward r → ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 0 1) → ConvexOn ℝ (Set.Icc 0 1) f →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ x) →
        (fun s => f (ConcurrentStochasticApprox.Approx.discValue P r lam s)) ≤ ConcurrentStochasticApprox.Approx.bellman₂ P r lam (fun s => f (ConcurrentStochasticApprox.Approx.discValue P r lam s))) :=
  ConcurrentStochasticApprox.Approx.main
