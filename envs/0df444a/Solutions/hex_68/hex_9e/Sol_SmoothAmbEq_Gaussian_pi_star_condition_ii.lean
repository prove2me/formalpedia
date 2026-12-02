-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.pi_star_condition_ii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:26:43.402839+00:00
-- url     : https://prove2.me/submissions/e87b7ca4-2ffc-4f5e-95b7-d9f2608b734e

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_1c.hex_2a.Thm_SmoothAmbEq_Gaussian_ito_integral_unique
import Theorems.hex_7e.hex_b3.Thm_SmoothAmbEq_Gaussian_ito_integral_affine
import Theorems.hex_f1.hex_94.Thm_SmoothAmbEq_Gaussian_lemma_C_1

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace PiI

open SmoothAmbEq.Gaussian


/-! ## General tools -/

section Tools

/-- Left-endpoint Riemann sums of a continuous function converge to its integral. -/
lemma riemann (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      (b - a) / (n + 1) * f (a + i * ((b - a) / (n + 1)))) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := by linarith
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set k := (b - a) / (n + 1) with hk
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hk0 : 0 < k := by positivity
  have hkδ : k < δ := by
    rw [hk, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  set x : ℕ → ℝ := fun i => a + i * k with hx
  have hxmem : ∀ i, i ≤ n + 1 → x i ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    constructor
    · simp only [hx]; have : (0:ℝ) ≤ i * k := by positivity
      linarith
    · simp only [hx]
      have : (i : ℝ) * k ≤ (n + 1) * k := mul_le_mul_of_nonneg_right hi' hk0.le
      have h2 : (n + 1 : ℝ) * k = b - a := by rw [hk]; field_simp
      linarith
  have hxsucc : ∀ i : ℕ, x (i + 1) = x i + k := by
    intro i; simp only [hx]; push_cast; ring
  have hxlast : x (n + 1) = b := by
    simp only [hx]; push_cast; rw [hk]; field_simp; ring
  have hsub : ∀ i, i < n + 1 → uIcc (x i) (x (i + 1)) ⊆ Icc a b := by
    intro i hi
    rw [uIcc_of_le (by rw [hxsucc]; linarith)]
    exact Icc_subset_Icc (hxmem i hi.le).1 (hxmem (i + 1) hi).2
  have hint : ∀ i < n + 1, IntervalIntegrable f MeasureTheory.volume (x i) (x (i + 1)) :=
    fun i hi => (hf.mono (hsub i hi)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hx0 : x 0 = a := by simp [hx]
  rw [hx0, hxlast] at hsum
  rw [← hsum, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ ≤ ε / (2 * (b - a)) * k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hconst : k * f (a + i * k) = ∫ _ in x i..x (i + 1), f (x i) := by
      rw [intervalIntegral.integral_const, hxsucc]; simp [hx, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i) (b := x (i + 1))
      (C := ε / (2 * (b - a))) (f := fun u => f (x i) - f u) ?_
    · rw [hxsucc, add_sub_cancel_left, abs_of_pos hk0] at this
      rw [hxsucc]; exact this
    · intro u hu
      rw [uIoc_of_le (by rw [hxsucc]; linarith)] at hu
      rw [hxsucc] at hu
      have hu' : u ∈ Icc a b := hsub i hi (by
        rw [uIcc_of_le (by rw [hxsucc]; linarith), hxsucc]; exact ⟨hu.1.le, hu.2⟩)
      have := hδf (x i) (hxmem i hi.le) u hu' (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      rw [Real.dist_eq] at this
      exact this.le
  calc ‖∑ i ∈ Finset.range (n + 1), (k * f (a + i * k) - ∫ u in x i..x (i + 1), f u)‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ε / (2 * (b - a)) * k := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk]; push_cast; field_simp
    _ < ε := by linarith

/-- An a.e. limit of a.e.-strongly measurable functions (w.r.t. a sub-σ-algebra `m`, not
necessarily contained in the ambient one) is a.e.-strongly measurable w.r.t. `m`. -/
lemma aesm_lim {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable[m] (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[m] g P := by
  classical
  set G : ℕ → Ω → ℝ := fun n => (hf n).mk (f n) with hG
  have hGm : ∀ n, Measurable[m] (G n) := fun n => (hf n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    have : ∀ᵐ ω ∂P, ∀ n, f n ω = G n ω := ae_all_iff.2 fun n => (hf n).ae_eq_mk
    filter_upwards [this, hlim] with ω h1 h2
    have : (fun n => G n ω) = fun n => f n ω := funext fun n => (h1 n).symm
    rw [this]; exact h2
  set S : Set Ω := {ω | ∃ l, Tendsto (fun n => G n ω) atTop (𝓝 l)} with hSdef
  have hS : MeasurableSet[m] S := measurableSet_exists_tendsto hGm
  set L : Ω → ℝ := fun ω => if ω ∈ S then limUnder atTop (fun n => G n ω) else 0 with hLdef
  set H : ℕ → Ω → ℝ := fun n ω => if ω ∈ S then G n ω else 0 with hHdef
  have hHm : ∀ n, Measurable[m] (H n) := fun n => Measurable.ite hS (hGm n) measurable_const
  have hHL : Tendsto H atTop (𝓝 L) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [hHdef, hLdef, if_pos hω]
      exact tendsto_nhds_limUnder hω
    · simp only [hHdef, hLdef, if_neg hω]
      exact tendsto_const_nhds
  have hL : Measurable[m] L := measurable_of_tendsto_metrizable hHm hHL
  refine ⟨L, hL.stronglyMeasurable, ?_⟩
  filter_upwards [hae] with ω hω
  have hω' : ω ∈ S := ⟨_, hω⟩
  simp only [hLdef, if_pos hω']
  exact tendsto_nhds_unique hω (tendsto_nhds_limUnder hω')

lemma aesm_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) P) :
    AEStronglyMeasurable[m] (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Time integrals of a.e.-continuous processes are measurable w.r.t. any σ-algebra to which
the process is adapted (Riemann sums). -/
lemma integral_aesm {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (F : ℝ → Ω → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hF : ∀ u ∈ Icc c d, AEStronglyMeasurable[m] (F u) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Icc c d)) :
    AEStronglyMeasurable[m] (fun ω => ∫ u in c..d, F u ω) P := by
  rcases hcd.eq_or_lt with h | h
  · subst h
    simp only [intervalIntegral.integral_same]
    exact aestronglyMeasurable_const
  refine aesm_lim m P (fun (n : ℕ) ω => ∑ i ∈ Finset.range (n + 1),
      (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω) _ (fun n => ?_) ?_
  · refine aesm_sum m P _ (fun (i : ℕ) ω => (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω)
      fun i hi => ?_
    refine (hF _ ⟨?_, ?_⟩).const_mul _
    · have : (0 : ℝ) ≤ i * ((d - c) / (n + 1)) := by
        have : 0 ≤ d - c := by linarith
        positivity
      linarith
    · have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : (i : ℝ) * ((d - c) / (n + 1)) ≤ d - c := by
        rw [mul_div_assoc', div_le_iff₀ hn]
        nlinarith
      linarith
  · filter_upwards [hcont] with ω hω
    exact riemann (fun u => F u ω) h hω


variable {Ω : Type*} [MeasurableSpace Ω]

lemma filt_mono (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {v w : ℝ≥0} (h : v ≤ w) :
    shiftFiltration W t v ≤ shiftFiltration W t w := by
  unfold shiftFiltration
  exact iSup₂_le fun u hu => le_iSup₂ (f := fun u (_ : u ≤ w) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u (hu.trans h)

lemma shiftBM_meas (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {u v : ℝ≥0} (h : u ≤ v) :
    Measurable[shiftFiltration W t v] (shiftBM W t u) := by
  apply Measurable.of_comap_le
  unfold shiftFiltration
  exact le_iSup₂ (f := fun u (_ : u ≤ v) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u h


end Tools

lemma ftc_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Icc a b) t := by
  set g : ℝ → ℝ := fun s => f (max a (min s b)) with hg_def
  have hgc : Continuous g := by
    apply hf.comp_continuous (by fun_prop)
    intro s; exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hgf : EqOn g f (Icc a b) := by
    intro s hs; simp [hg_def, min_eq_left hs.2, max_eq_right hs.1]
  have hd : HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  rw [← hgf ht]
  refine hd.hasDerivWithinAt.congr_of_mem ?_ ht
  intro u hu
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.1] at hs
  exact (hgf ⟨hs.1, hs.2.trans hu.2⟩).symm

/-- Uniqueness for the linear integral equation `f(s) = x₀ + ∫_{t₀}^s r f`. -/

lemma lin_unique {f : ℝ → ℝ} {t₀ T x₀ r : ℝ} (hT : t₀ ≤ T) (hf : ContinuousOn f (Icc t₀ T))
    (h : ∀ s ∈ Icc t₀ T, f s = x₀ + ∫ u in t₀..s, r * f u) :
    ∀ s ∈ Icc t₀ T, f s = x₀ * Real.exp (r * (s - t₀)) := by
  set F : ℝ → ℝ := fun s => ∫ u in t₀..s, f u with hF
  have hFd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt F (f s) (Icc t₀ T) s :=
    fun s hs => ftc_right hT hf hs
  have hFeq : ∀ s ∈ Icc t₀ T, f s = x₀ + r * F s := by
    intro s hs
    rw [h s hs, hF, intervalIntegral.integral_const_mul]
  set K : ℝ → ℝ := fun s => Real.exp (-(r * (s - t₀))) * (x₀ + r * F s) with hK
  have hKd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt K 0 (Icc t₀ T) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (-(r * (s - t₀))))
        (Real.exp (-(r * (s - t₀))) * (-(r * 1))) s := by
      have := ((((hasDerivAt_id' s).sub_const t₀).const_mul r).neg).exp
      simpa using this
    have := he.hasDerivWithinAt.mul (((hFd s hs).const_mul r).const_add x₀)
    refine this.congr_deriv ?_
    rw [hFeq s hs]; ring
  have hKc : ContinuousOn K (Icc t₀ T) := fun s hs => (hKd s hs).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hKc (fun x hx =>
    (hKd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)))
  intro s hs
  have h1 := hconst s hs
  have hK0 : K t₀ = x₀ := by simp [hK, hF]
  rw [hK0] at h1
  simp only [hK] at h1
  rw [hFeq s hs]
  have hpos := Real.exp_pos (r * (s - t₀))
  have : Real.exp (-(r * (s - t₀))) * Real.exp (r * (s - t₀)) = 1 := by
    rw [← Real.exp_add]; simp
  calc x₀ + r * F s = Real.exp (r * (s - t₀)) *
        (Real.exp (-(r * (s - t₀))) * (x₀ + r * F s)) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (Real.exp _), this, one_mul]
    _ = x₀ * Real.exp (r * (s - t₀)) := by rw [h1]; ring



/-! ## C¹ functions on a closed interval -/

/-- `g` is `C¹` on `[a, b]` (one-sided derivatives at the endpoints). -/
def C1On (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g' : ℝ → ℝ, ContinuousOn g' (Icc a b) ∧ ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s

lemma C1On.cont {g : ℝ → ℝ} {a b : ℝ} (h : C1On g a b) : ContinuousOn g (Icc a b) := by
  obtain ⟨g', -, hd⟩ := h
  exact fun s hs => (hd s hs).continuousWithinAt

lemma c1_const (c a b : ℝ) : C1On (fun _ => c) a b :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => hasDerivWithinAt_const _ _ _⟩

lemma c1_id (a b : ℝ) : C1On (fun s => s) a b :=
  ⟨fun _ => 1, continuousOn_const, fun s _ => hasDerivWithinAt_id _ _⟩

lemma c1_add {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s + g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s + g' s, hf'c.add hg'c, fun s hs => (hf' s hs).add (hg' s hs)⟩

lemma c1_sub {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s - g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s - g' s, hf'c.sub hg'c, fun s hs => (hf' s hs).sub (hg' s hs)⟩

lemma c1_mul {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s * g s) a b := by
  have hfc := hf.cont
  have hgc := hg.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s * g s + f s * g' s, (hf'c.mul hgc).add (hfc.mul hg'c),
    fun s hs => (hf' s hs).mul (hg' s hs)⟩

lemma c1_inv {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (h0 : ∀ s ∈ Icc a b, f s ≠ 0) :
    C1On (fun s => (f s)⁻¹) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => -f' s / f s ^ 2,
    hf'c.neg.div (hfc.pow 2) (fun s hs => pow_ne_zero 2 (h0 s hs)),
    fun s hs => (hf' s hs).inv (h0 s hs)⟩

lemma c1_div {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b)
    (h0 : ∀ s ∈ Icc a b, g s ≠ 0) : C1On (fun s => f s / g s) a b := by
  simp only [div_eq_mul_inv]
  exact c1_mul hf (c1_inv hg h0)

lemma c1_exp {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) : C1On (fun s => Real.exp (f s)) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => Real.exp (f s) * f' s,
    (Real.continuous_exp.comp_continuousOn hfc).mul hf'c, fun s hs => (hf' s hs).exp⟩

lemma c1_shift {g : ℝ → ℝ} {a b : ℝ} (hg : C1On g a b) (t a' b' : ℝ) (h1 : a ≤ t + a')
    (h2 : t + b' ≤ b) : C1On (fun v => g (t + v)) a' b' := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  have hmap : MapsTo (fun v => t + v) (Icc a' b') (Icc a b) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨fun v => g' (t + v), hg'c.comp (continuousOn_const.add continuousOn_id) hmap,
    fun v hv => ?_⟩
  have := (hg' (t + v) (hmap hv)).comp v ((hasDerivWithinAt_id v (Icc a' b')).const_add t) hmap
  rw [mul_one] at this
  exact this

lemma ftc_icc {g g' : ℝ → ℝ} {a b : ℝ} (hg'c : ContinuousOn g' (Icc a b))
    (hg' : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) {u : ℝ} (hu : u ∈ Icc a b) :
    ∫ w in a..u, g' w = g u - g a := by
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (hg' s hs).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hcont.mono (Icc_subset_Icc le_rfl hu.2))
  · intro x hx
    have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le hu.2⟩
    exact ((hg' x (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
  · exact (hg'c.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)).intervalIntegrable

/-- A `C¹` function on `[a, b]` extends to a globally `C¹` function. -/
lemma c1_extend {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : C1On g a b) :
    ∃ p p' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧ EqOn p g (Icc a b) := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  set cl : ℝ → ℝ := fun u => max a (min u b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclm : ∀ u, cl u ∈ Icc a b := fun u => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcli : ∀ u ∈ Icc a b, cl u = u := fun u hu => by
    simp [hcl, min_eq_left hu.2, max_eq_right hu.1]
  have hk : Continuous fun u => g' (cl u) :=
    hg'c.comp_continuous hclc hclm
  refine ⟨fun u => g a + ∫ w in a..u, g' (cl w), fun u => g' (cl u), fun u => ?_, hk, ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add _
  · intro u hu
    simp only
    have : ∫ w in a..u, g' (cl w) = ∫ w in a..u, g' w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hu.1] at hw
      simp only [hcli w ⟨hw.1, hw.2.trans hu.2⟩]
    rw [this, ftc_icc hg'c hg' hu]
    ring

/-! ## The coefficients of `π*` are `C¹` -/

section Coef

variable (M : Model) (c : Coeffs)

lemma zeta_pos {s : ℝ} (hs : 0 ≤ s) : 0 < M.ζ s := by
  have h1 := M.hσ
  have h2 := M.hσ₀
  have : 0 < M.σ ^ 2 + s * M.σ₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _))
  unfold Model.ζ
  positivity

lemma c1_zeta : C1On M.ζ 0 M.T := by
  have h : C1On (fun s => M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + s * M.σ₀ ^ 2)) 0 M.T :=
    c1_div (c1_const _ _ _) (c1_add (c1_const _ _ _) (c1_mul (c1_id _ _) (c1_const _ _ _)))
      (fun s hs => (add_pos_of_pos_of_nonneg (by have := M.hσ; positivity)
        (mul_nonneg hs.1 (sq_nonneg _))).ne')
  exact h

lemma c1_zinv : C1On (fun s => (M.ζ s)⁻¹) 0 M.T :=
  c1_inv (c1_zeta M) (fun _ hs => (zeta_pos M hs.1).ne')

variable {M c}

lemma m_cont (hc : SolvesODE510 M c) : ContinuousOn c.m₁ (Icc 0 M.T) ∧
    ContinuousOn c.m₂ (Icc 0 M.T) ∧ ContinuousOn c.m₃ (Icc 0 M.T) :=
  ⟨fun s hs => (hc.2.1 s hs).continuousWithinAt, fun s hs => (hc.2.2.1 s hs).continuousWithinAt,
    fun s hs => (hc.2.2.2.1 s hs).continuousWithinAt⟩

lemma a1_cont (hc : SolvesODE510 M c) :
    ContinuousOn (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) (Icc 0 M.T) := by
  obtain ⟨-, h2, h3⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  have hzi := (c1_zinv M).cont
  show ContinuousOn (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
    ((M.ζ s)⁻¹ - M.α * c.m₃ s)) _
  exact ((continuousOn_const.add (hz.mul h2)).mul (hzi.add (continuousOn_const.mul h2))).div
    (hzi.sub (continuousOn_const.mul h3)) (fun s hs => (hc.1 s hs).ne')

lemma c1_m2 (hc : SolvesODE510 M c) : C1On c.m₂ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, ((((continuousOn_const.add (hz.mul h2)).mul (a1_cont hc)).add (hz.mul h2)).div_const _),
    hc.2.2.1⟩

lemma c1_m3 (hc : SolvesODE510 M c) : C1On c.m₃ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h2).sub ((hz.pow 2).mul (h2.pow 2))).div_const _,
    hc.2.2.2.1⟩

lemma c1_m1 (hc : SolvesODE510 M c) : C1On c.m₁ 0 M.T := by
  obtain ⟨h1, -, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h1).sub ((a1_cont hc).pow 2)).div_const _,
    hc.2.1⟩

lemma c1_a1 (hc : SolvesODE510 M c) : C1On (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) 0 M.T := by
  have h : C1On (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
      ((M.ζ s)⁻¹ - M.α * c.m₃ s)) 0 M.T :=
    c1_div (c1_mul (c1_add (c1_const _ _ _) (c1_mul (c1_zeta M) (c1_m2 hc)))
      (c1_add (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m2 hc))))
      (c1_sub (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m3 hc))) (fun s hs => (hc.1 s hs).ne')
  exact h

variable (M c)

/-- the feedback coefficient: `π*(s, x, b) = AA(s) (b - r)` -/
noncomputable def AA (s : ℝ) : ℝ :=
  Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) * (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)

lemma piStar_eq (s x b : ℝ) : piStar M c s x b = AA M c s * (b - M.r) := rfl

variable {M c}

lemma c1_AA (hc : SolvesODE510 M c) : C1On (AA M c) 0 M.T := by
  have hk : M.k * M.σ ^ 2 ≠ 0 := by have := M.hk; have := M.hσ; positivity
  have h : C1On (fun s => Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) *
      (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)) 0 M.T :=
    c1_mul (c1_div (c1_exp (c1_mul (c1_const _ _ _) (c1_sub (c1_const _ _ _) (c1_id _ _))))
      (c1_const _ _ _) (fun _ _ => hk)) (c1_add (c1_a1 hc) (c1_mul (c1_zeta M) (c1_m1 hc)))
  exact h

variable (M c)

/-- deterministic part of the diffusion integrand, in elapsed time -/
noncomputable def PP (t z β v : ℝ) : ℝ :=
  M.σ * (AA M c (t + v) * (M.ζ (t + v) * (β / M.ζ t + z * ((t + v) - t) / M.σ ^ 2) - M.r))

/-- coefficient of the Brownian increment in the diffusion integrand -/
noncomputable def QQ (t v : ℝ) : ℝ := AA M c (t + v) * M.ζ (t + v)

variable {M c}

lemma c1_PP (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) (z β : ℝ) :
    C1On (PP M c t z β) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hs : M.σ ^ 2 ≠ 0 := by have := M.hσ; positivity
  exact c1_mul (c1_const _ _ _) (c1_mul hA (c1_sub (c1_mul hZ (c1_add (c1_const _ _ _)
    (c1_div (c1_mul (c1_const _ _ _) (c1_sub (c1_add (c1_const _ _ _) (c1_id _ _))
      (c1_const _ _ _))) (c1_const _ _ _) (fun _ _ => hs)))) (c1_const _ _ _)))

lemma c1_QQ (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    C1On (QQ M c t) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  exact c1_mul hA hZ

end Coef

/-! ## Paths -/

section Path

variable {Ω : Type*} [MeasurableSpace Ω]

lemma toNN_shift {t : ℝ} (ht : 0 ≤ t) (v : ℝ≥0) : (t + v).toNNReal = t.toNNReal + v := by
  ext
  simp [Real.coe_toNNReal _ (by positivity : 0 ≤ t + v), Real.coe_toNNReal _ ht]

lemma toNN_split {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) :
    w.toNNReal = t.toNNReal + (w - t).toNNReal := by
  ext
  simp [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.2 hw),
    Real.coe_toNNReal _ (ht.trans hw)]

lemma W_diff (W : ℝ≥0 → Ω → ℝ) {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) (ω : Ω) :
    W w.toNNReal ω - W t.toNNReal ω = shiftBM W t (w - t).toNNReal ω := by
  unfold shiftBM
  rw [← toNN_split ht hw]

variable (M : Model) (c : Coeffs)

lemma integrand_eq (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (z β x : ℝ) (v : ℝ≥0) (ω : Ω) :
    piStar M c (t + v) x (betaZ M W z t β (t + v) ω) * M.σ =
      PP M c t z β v + QQ M c t v * shiftBM W t v ω := by
  rw [piStar_eq]
  unfold betaZ PP QQ shiftBM
  rw [toNN_shift ht v]
  have := M.hσ.ne'
  field_simp
  ring

variable {M c}

lemma betaZ_cont (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => betaZ M W z t β u ω) (Icc 0 M.T) := by
  unfold betaZ
  have hW' : Continuous fun u : ℝ => W u.toNNReal ω := hω.comp continuous_real_toNNReal
  exact (c1_zeta M).cont.mul (Continuous.continuousOn (by fun_prop))

lemma pi_cont (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω)
    (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω)) (Icc 0 M.T) := by
  show ContinuousOn (fun u => AA M c u * (betaZ M W z t β u ω - M.r)) _
  exact (c1_AA hc).cont.mul ((betaZ_cont W z t β ω hω).sub continuousOn_const)

lemma betaZ_meas (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ht : 0 ≤ t) {u : ℝ} (hu : t ≤ u)
    {w : ℝ≥0} (hw : (u - t).toNNReal ≤ w) :
    Measurable[shiftFiltration W t w] (fun ω => betaZ M W z t β u ω) := by
  unfold betaZ
  have h : (fun ω => W u.toNNReal ω - W t.toNNReal ω) = shiftBM W t (u - t).toNNReal :=
    funext fun ω => W_diff W ht hu ω
  have hm : Measurable[shiftFiltration W t w] (fun ω => W u.toNNReal ω - W t.toNNReal ω) := by
    rw [h]; exact shiftBM_meas W t hw
  exact measurable_const.mul ((measurable_const.add measurable_const).add (hm.div_const _))

end Path

/-! ## The explicit Itô integral -/

section JR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The explicit Itô integral of `ito_integral_affine`, at real elapsed time `s'`. -/
noncomputable def JR (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (s' : ℝ) (ω : Ω) : ℝ :=
  (p (min s' τ) * shiftBM W t (min s' τ).toNNReal ω +
      1 / 2 * q (min s' τ) * shiftBM W t (min s' τ).toNNReal ω ^ 2)
    - ((∫ u in (0 : ℝ)..min s' τ, p' u * shiftBM W t u.toNNReal ω) +
        1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q' u * shiftBM W t u.toNNReal ω ^ 2)
    - 1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q u

lemma bbf_cont (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
  unfold shiftBM
  exact (hω.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const

lemma JR_cont (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (hp : Continuous p)
    (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q') (ω : Ω)
    (hω : Continuous fun s => W s ω) : Continuous fun s' => JR W t τ p p' q q' s' ω := by
  have hb := bbf_cont W t ω hω
  have hmin : Continuous fun s' : ℝ => min s' τ := continuous_id.min continuous_const
  have i1 : Continuous fun m => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω :=
    intervalIntegral.continuous_primitive (fun a b => (hp'.mul hb).intervalIntegrable a b) 0
  have i2 : Continuous fun m => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2 :=
    intervalIntegral.continuous_primitive (fun a b => (hq'.mul (hb.pow 2)).intervalIntegrable a b) 0
  have i3 : Continuous fun m => ∫ u in (0 : ℝ)..m, q u :=
    intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) 0
  unfold JR
  exact (((hp.comp hmin).mul (hb.comp hmin)).add ((continuous_const.mul (hq.comp hmin)).mul
    ((hb.comp hmin).pow 2))).sub ((i1.comp hmin).add (continuous_const.mul (i2.comp hmin)))
    |>.sub (continuous_const.mul (i3.comp hmin))

lemma JR_aesm (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t τ : ℝ)
    (hτ : 0 ≤ τ) (p p' q q' : ℝ → ℝ) (hp' : Continuous p') (hq' : Continuous q') {s' : ℝ}
    (hs' : 0 ≤ s') {w : ℝ≥0} (hw : s'.toNNReal ≤ w) :
    AEStronglyMeasurable[shiftFiltration W t w] (JR W t τ p p' q q' s') P := by
  set m := min s' τ with hm
  have hm0 : 0 ≤ m := le_min hs' hτ
  have hmw : ∀ u ∈ Icc 0 m, u.toNNReal ≤ w := fun u hu =>
    (Real.toNNReal_le_toNNReal (hu.2.trans (min_le_left _ _))).trans hw
  have hB : ∀ u ∈ Icc 0 m, Measurable[shiftFiltration W t w] (shiftBM W t u.toNNReal) :=
    fun u hu => shiftBM_meas W t (hmw u hu)
  have hBm := hB m ⟨hm0, le_rfl⟩
  have hc : ∀ᵐ ω ∂P, Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
    filter_upwards [hW.cont] with ω hω
    exact bbf_cont W t ω hω
  have i1 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => p' u * shiftBM W t u.toNNReal ω) hm0
      (fun u hu => ((hB u hu).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hp'.mul hω).continuousOn
  have i2 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => q' u * shiftBM W t u.toNNReal ω ^ 2) hm0
      (fun u hu => (((hB u hu).pow_const 2).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hq'.mul (hω.pow 2)).continuousOn
  have h0 : Measurable[shiftFiltration W t w] (fun ω => p m * shiftBM W t m.toNNReal ω +
      1 / 2 * q m * shiftBM W t m.toNNReal ω ^ 2) :=
    (hBm.const_mul _).add ((hBm.pow_const 2).const_mul _)
  unfold JR
  exact ((h0.aestronglyMeasurable.sub (i1.add (i2.const_mul _))).sub
    aestronglyMeasurable_const)

end JR

/-! ## The wealth process under `π*` -/

section Wealth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `π*` along the posterior mean (it does not depend on wealth). -/
noncomputable def πp (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β : ℝ) (u : ℝ)
    (ω : Ω) : ℝ :=
  piStar M c u 0 (betaZ M W z t β u ω)

/-- the forcing term `x + ∫ π*(z - r) + I` -/
noncomputable def GG (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r)) + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω

/-- `e^{rs} ∫_t^s e^{-ru} G_u du` -/
noncomputable def YY (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (M.r * s) * ∫ u in t..s, Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω

/-- the wealth `X = G + r Y` (variation of constants) -/
noncomputable def XX (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  GG M c W t z β x τ p p' q q' s ω + M.r * YY M c W t z β x τ p p' q q' s ω

variable {M : Model} {c : Coeffs} {W : ℝ≥0 → Ω → ℝ} {t z β x τ : ℝ} {p p' q q' : ℝ → ℝ}

section Cont

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hp : Continuous p) (hp' : Continuous p')
  (hq : Continuous q) (hq' : Continuous q') {ω : Ω} (hω : Continuous fun s => W s ω)
include hc ht hp hp' hq hq' hω

lemma GG_cont : ContinuousOn (fun s => GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) := by
  have h1 : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have h2 : ContinuousOn (fun s => ∫ u in t..s, πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    fun s hs => (ftc_right ht.2 h1 hs).continuousWithinAt
  have h3 : Continuous (fun s : ℝ => JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω) :=
    (JR_cont W t τ p p' q q' hp hp' hq hq' ω hω).comp
      (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const)))
  exact (continuousOn_const.add h2).add h3.continuousOn

lemma YY_deriv : ∀ s ∈ Icc t M.T, HasDerivWithinAt (fun s => YY M c W t z β x τ p p' q q' s ω)
    (M.r * YY M c W t z β x τ p p' q q' s ω + GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) s := by
  intro s hs
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hf : ContinuousOn (fun u => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω)
      (Icc t M.T) :=
    (Continuous.continuousOn (by fun_prop)).mul hG
  have h1 := ftc_right ht.2 hf hs
  have h2 : HasDerivAt (fun s => Real.exp (M.r * s)) (Real.exp (M.r * s) * M.r) s := by
    simpa using ((hasDerivAt_id s).const_mul M.r).exp
  have h3 := h2.hasDerivWithinAt.mul h1
  refine h3.congr_deriv ?_
  have : Real.exp (M.r * s) * Real.exp (-(M.r * s)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold YY
  linear_combination (GG M c W t z β x τ p p' q q' s ω) * this

lemma YY_cont : ContinuousOn (fun s => YY M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  fun s hs => (YY_deriv (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω s hs).continuousWithinAt

lemma XX_cont : ContinuousOn (fun s => XX M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  (GG_cont hc ht hp hp' hq hq' hω).add (continuousOn_const.mul (YY_cont hc ht hp hp' hq hq' hω))

/-- the wealth equation (5.2), pathwise -/
lemma XX_eq {s : ℝ} (hs : s ∈ Icc t M.T) :
    XX M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r)))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := by
  have hsub : uIcc t s ⊆ Icc t M.T := by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
  have ii : ∀ f : ℝ → ℝ, ContinuousOn f (Icc t M.T) → IntervalIntegrable f volume t s :=
    fun f hf => (hf.mono hsub).intervalIntegrable
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hY := YY_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hX := XX_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hπ : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have hftc : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω) = YY M c W t z β x τ p p' q q' s ω
        - YY M c W t z β x τ p p' q q' t ω :=
    ftc_icc ((continuousOn_const.mul hY).add hG) (YY_deriv hc ht hp hp' hq hq' hω) hs
  have hYt : YY M c W t z β x τ p p' q q' t ω = 0 := by simp [YY]
  have e1 : ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r))
      = M.r * (∫ u in t..s, XX M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, πp M c W t z β u ω * (z - M.r) := by
    show ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω + πp M c W t z β u ω * (z - M.r))
      = _
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * XX M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hX)) (ii _ hπ),
      intervalIntegral.integral_const_mul]
  have e2 : ∫ u in t..s, XX M c W t z β x τ p p' q q' u ω
      = (∫ u in t..s, GG M c W t z β x τ p p' q q' u ω)
        + M.r * ∫ u in t..s, YY M c W t z β x τ p p' q q' u ω := by
    unfold XX
    rw [intervalIntegral.integral_add (ii _ hG)
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)),
      intervalIntegral.integral_const_mul]
  have e3 : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω)
      = M.r * (∫ u in t..s, YY M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, GG M c W t z β x τ p p' q q' u ω := by
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)) (ii _ hG),
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hGs : GG M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := rfl
  rw [show XX M c W t z β x τ p p' q q' s ω = GG M c W t z β x τ p p' q q' s ω
      + M.r * YY M c W t z β x τ p p' q q' s ω from rfl, hGs]
  rw [e3, hYt, sub_zero] at hftc
  linear_combination (-M.r) * hftc

end Cont

section Adapted

variable (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
  (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hτ : 0 ≤ τ) (hp : Continuous p)
  (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q')
include hW hc ht hτ hp' hq'

lemma GG_aesm {s : ℝ} (hs : s ∈ Icc t M.T) {u : ℝ} (hu : u ∈ Icc t s) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (GG M c W t z β x τ p p' q q' u) P := by
  have hπm : ∀ w ∈ Icc t u, AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (fun ω => πp M c W t z β w ω * (z - M.r)) P := by
    intro w hw
    have hmeas := betaZ_meas (M := M) W z t β ht.1 hw.1 (w := (s - t).toNNReal)
      (Real.toNNReal_le_toNNReal (by linarith [hw.2, hu.2]))
    show AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (fun ω => AA M c w * (betaZ M W z t β w ω - M.r) * (z - M.r)) P
    exact ((measurable_const.mul (hmeas.sub measurable_const)).mul
      measurable_const).aestronglyMeasurable
  have hint := integral_aesm (shiftFiltration W t (s - t).toNNReal) P (fun w ω => πp M c W t z β w ω * (z - M.r)) hu.1 hπm (by
    filter_upwards [hW.cont] with ω hω
    exact ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 (hu.2.trans hs.2))).mul
      continuousOn_const)
  have hJ := JR_aesm P W hW t τ hτ p p' q q' hp' hq' (s' := ((u - t).toNNReal : ℝ))
    (NNReal.coe_nonneg _) (w := (s - t).toNNReal)
    (by rw [Real.toNNReal_coe]; exact Real.toNNReal_le_toNNReal (by linarith [hu.2]))
  unfold GG
  exact (aestronglyMeasurable_const.add hint).add hJ

include hp hq in
lemma XX_aesm {s : ℝ} (hs : s ∈ Icc t M.T) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (XX M c W t z β x τ p p' q q' s) P := by
  have hY : AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (YY M c W t z β x τ p p' q q' s) P := by
    unfold YY
    refine AEStronglyMeasurable.const_mul ?_ _
    refine integral_aesm (shiftFiltration W t (s - t).toNNReal) P
      (fun u ω => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω) hs.1
      (fun u hu => (GG_aesm P hW hc ht hτ hp' hq' hs hu).const_mul _) ?_
    filter_upwards [hW.cont] with ω hω
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((GG_cont hc ht hp hp' hq hq' hω).mono (Icc_subset_Icc le_rfl hs.2))
  exact (GG_aesm P hW hc ht hτ hp' hq' hs ⟨hs.1, le_rfl⟩).add (hY.const_mul _)

end Adapted

section Integrand

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T)
include hc ht

lemma pi_ii {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ) :
    IntervalIntegrable (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T := by
  have h := ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).pow 2
  exact ContinuousOn.intervalIntegrable
    (u := fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2)
    (by rw [uIcc_of_le ht.2]; exact h)

lemma wI_eq {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ)
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t)))
    (w : ℝ≥0) : wealthIntegrand M W (piStar M c) z t β X w ω =
      if (w : ℝ) ≤ M.T - t then p w + q w * shiftBM W t w ω else 0 := by
  have hII := pi_ii (z := z) (β := β) hc ht hω X
  unfold wealthIntegrand
  by_cases hw : (w : ℝ) ≤ M.T - t
  · have hmem : (w : ℝ) ∈ Icc 0 (M.T - t) := ⟨w.2, hw⟩
    rw [if_pos ⟨by linarith, hII⟩, if_pos hw, integrand_eq M c W ht.1 z β _ w ω,
      ← hpe hmem, ← hqe hmem]
  · rw [if_neg (fun h => hw (by linarith [h.1])), if_neg hw]

omit hc in
lemma wI_sq_ii (X : ℝ → Ω → ℝ) (t' : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2)
      volume 0 t'.val := by
  by_cases hII : IntervalIntegrable
      (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T
  · have hg : IntervalIntegrable (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2) volume 0 (M.T - t) := by
      have := (hII.comp_add_right t).const_mul (M.σ ^ 2)
      simpa using this
    have hgo := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 ht.2)).1 hg
    have hind : IntegrableOn ((Iic (M.T - t)).indicator (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2)) (Ioc 0 t'.val) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hgo.mono_set (fun u hu => ⟨hu.2.1, hu.1⟩)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t'.2]
    refine hind.congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hu0 : ((u.toNNReal : ℝ)) = u := Real.coe_toNNReal _ hu.1.le
    unfold wealthIntegrand
    rw [hu0]
    by_cases h : u ≤ M.T - t
    · rw [indicator_of_mem (show u ∈ Iic (M.T - t) from h), if_pos ⟨by linarith, hII⟩,
        add_comm u t]
      ring
    · rw [indicator_of_notMem (show u ∉ Iic (M.T - t) from h),
        if_neg (fun h' => h (by linarith [h'.1]))]
      simp
  · have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2) =
        fun _ => 0 := by
      funext u
      unfold wealthIntegrand
      rw [if_neg (fun h => hII h.2)]
      simp
    rw [this]
    exact intervalIntegrable_const

end Integrand

end Wealth

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

lemma extensions {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (z β : ℝ) : ∃ p p' q q' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧ EqOn p (PP M c t z β) (Icc 0 (M.T - t)) ∧
      EqOn q (QQ M c t) (Icc 0 (M.T - t)) := by
  obtain ⟨p, p', hp, hp', hpe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_PP hc ht z β)
  obtain ⟨q, q', hq, hq', hqe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_QQ hc ht)
  exact ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩

theorem XX_inside (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (p p' q q' : ℝ → ℝ) (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp' : Continuous p') (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : Continuous q')
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t))) :
    IsInsideWealth M P W (piStar M c) z t x β (XX M c W t z β x (M.T - t) p p' q q') := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hτ : 0 ≤ M.T - t := sub_nonneg.2 ht.2
  refine ⟨fun s hs => XX_aesm P hW hc ht hτ hpc hp' hqc hq' hs,
    ?_, ?_, fun v ω => JR W t (M.T - t) p p' q q' (v : ℝ) ω, ?_, ?_⟩
  · filter_upwards [hW.cont] with ω hω
    exact XX_cont hc ht hpc hp' hqc hq' hω
  · filter_upwards [hW.cont] with ω hω
    exact pi_ii hc ht hω _
  · exact SmoothAmbEq.Gaussian.ito_integral_affine P W hW t (M.T - t) hτ p p' q q' hp hq hp' hq'
      _ (fun t' ω => wI_sq_ii ht _ t' ω)
      (by filter_upwards [hW.cont] with ω hω; exact wI_eq hc ht hω _ hpe hqe)
  · intro s hs
    filter_upwards [hW.cont] with ω hω
    exact XX_eq hc ht hpc hp' hqc hq' hω hs

theorem pi_exists (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) : ∃ X, IsInsideWealth M P W (piStar M c) z t x β X := by
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  exact ⟨_, XX_inside M c hc P W hW z ht x β p p' q q' hp hp' hq hq' hpe hqe⟩

theorem pi_unique (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (X Y : ℝ → Ω → ℝ)
    (hX : IsInsideWealth M P W (piStar M c) z t x β X)
    (hY : IsInsideWealth M P W (piStar M c) z t x β Y) :
    ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T, X s ω = Y s ω := by
  obtain ⟨-, hXc, -, IX, hIX, hXeq⟩ := hX
  obtain ⟨-, hYc, -, IY, hIY, hYeq⟩ := hY
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hHeq : wealthIntegrand M W (piStar M c) z t β Y =
      wealthIntegrand M W (piStar M c) z t β X := rfl
  rw [hHeq] at hIY
  have hHm : ∀ᵐ ω ∂P, AEStronglyMeasurable
      (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) volume := by
    filter_upwards [hW.cont] with ω hω
    have h := wI_eq hc ht hω X hpe hqe
    have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) =
        fun u => if ((u.toNNReal : ℝ)) ≤ M.T - t then
          p u.toNNReal + q u.toNNReal * shiftBM W t u.toNNReal ω else 0 :=
      funext fun u => h u.toNNReal
    rw [this]
    have hb := bbf_cont W t ω hω
    have hcoe : Continuous fun u : ℝ => ((u.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (Measurable.ite (measurableSet_le hcoe.measurable measurable_const)
      ((hpc.comp hcoe).add ((hqc.comp hcoe).mul hb)).measurable
      measurable_const).aestronglyMeasurable
  have hI : ∀ v, IX v =ᵐ[P] IY v := fun v =>
    SmoothAmbEq.Gaussian.ito_integral_unique P W hW t _ IX IY hHm hIX hIY v
  have hT : t ≤ M.T := ht.2
  set D : Set ℝ := insert t (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) with hD
  have hDc : D.Countable :=
    ((Set.countable_range _).mono Set.inter_subset_right).insert t
  have hDsub : D ⊆ Icc t M.T := by
    intro s hs
    rcases hs with rfl | ⟨hs, -⟩
    · exact ⟨le_rfl, hT⟩
    · exact ⟨hs.1.le, hs.2.le⟩
  have hclos : Icc t M.T ⊆ closure D := by
    by_cases h : t < M.T
    · have h1 : Ioo t M.T ⊆ closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      rw [← closure_Ioo h.ne]
      calc closure (Ioo t M.T) ⊆ closure (closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ))) :=
            closure_mono h1
        _ = closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) := closure_closure
        _ ⊆ closure D := closure_mono (Set.subset_insert _ _)
    · intro s hs
      have : s = t := le_antisymm (by linarith [hs.2, not_lt.mp h]) hs.1
      rw [this]
      exact subset_closure (Set.mem_insert _ _)
  have hae : ∀ᵐ ω ∂P, ∀ s ∈ D, X s ω - Y s ω = 0 + ∫ u in t..s, M.r * (X u ω - Y u ω) := by
    rw [ae_ball_iff hDc]
    intro s hs
    have hs' := hDsub hs
    filter_upwards [hXeq s hs', hYeq s hs', hI (s - t).toNNReal, hXc, hYc, hW.cont]
      with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3]
    have hsub : uIcc t s ⊆ Icc t M.T := by
      rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc le_rfl hs'.2
    have hπ : ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω) * (z - M.r))
        (Icc t M.T) :=
      ((pi_cont hc W z t β ω h6).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
    have i1 : IntervalIntegrable (fun u => M.r * X u ω +
        piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h4).add hπ).mono hsub)
    have i2 : IntervalIntegrable (fun u => M.r * Y u ω +
        piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h5).add hπ).mono hsub)
    have e := intervalIntegral.integral_sub i1 i2
    have e2 : ∫ u in t..s, ((M.r * X u ω + piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r))
        - (M.r * Y u ω + piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)))
        = ∫ u in t..s, M.r * (X u ω - Y u ω) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [piStar_eq]
      ring
    rw [e2] at e
    linarith
  filter_upwards [hae, hXc, hYc] with ω h1 h2 h3
  have hDf : ContinuousOn (fun s => X s ω - Y s ω) (Icc t M.T) := h2.sub h3
  have hF : ContinuousOn (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω)) (Icc t M.T) :=
    fun s hs => ((ftc_right hT (continuousOn_const.mul hDf) hs).const_add 0).continuousWithinAt
  have hEq : EqOn (fun s => X s ω - Y s ω) (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω))
      (Icc t M.T) :=
    Set.EqOn.of_subset_closure (fun s hs => h1 s hs) hDf hF hDsub hclos
  have hlin := lin_unique hT hDf hEq
  intro s hs
  have := hlin s hs
  simp only [zero_mul] at this
  linarith

end Main

end PiI

namespace SmoothAmbEq.Gaussian

theorem pi_star_condition_i' (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleI M P W (piStar M c) := by
  intro z t ht x β
  exact ⟨PiI.pi_exists M c hc P W hW z ht x β,
    fun X Y hX hY => PiI.pi_unique M c hc P W hW z ht x β X Y hX hY⟩

end SmoothAmbEq.Gaussian


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace PiII

open SmoothAmbEq.Gaussian PiI

/-! ## Splitting the drift-dependence of the integrand -/

section Split

variable (M : Model) (c : Coeffs)

/-- `z`-free part of `PP` -/
noncomputable def P1 (t β v : ℝ) : ℝ :=
  M.σ * (AA M c (t + v) * (M.ζ (t + v) * (β / M.ζ t) - M.r))

/-- coefficient of `z` in `PP` -/
noncomputable def P2 (t v : ℝ) : ℝ := AA M c (t + v) * M.ζ (t + v) * ((t + v) - t) / M.σ

lemma PP_split (t z β v : ℝ) : PP M c t z β v = P1 M c t β v + z * P2 M c t v := by
  unfold PP P1 P2
  have := M.hσ.ne'
  field_simp
  ring

variable {M c}

lemma c1_P1 (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) (β : ℝ) :
    C1On (P1 M c t β) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  exact c1_mul (c1_const _ _ _) (c1_mul hA (c1_sub (c1_mul hZ (c1_const _ _ _)) (c1_const _ _ _)))

lemma c1_P2 (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    C1On (P2 M c t) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hs : M.σ ≠ 0 := M.hσ.ne'
  exact c1_div (c1_mul (c1_mul hA hZ) (c1_sub (c1_add (c1_const _ _ _) (c1_id _ _))
    (c1_const _ _ _))) (c1_const _ _ _) (fun _ _ => hs)

/-- `|f| ≤ K` on a compact interval for a continuous `f` -/
lemma bdd_on {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ K, 0 ≤ K ∧ ∀ u ∈ Icc a b, |f u| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max K 0, le_max_right _ _, fun u hu => (by simpa using hK u hu : |f u| ≤ K).trans
    (le_max_left _ _)⟩

lemma zeta_ge {s : ℝ} (hs : s ∈ Icc 0 M.T) : M.ζ M.T ≤ M.ζ s := by
  unfold Model.ζ
  have h1 := M.hσ
  have h2 := M.hσ₀
  apply div_le_div_of_nonneg_left (by positivity)
    (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs.1 (sq_nonneg _)))
  nlinarith [hs.2, sq_nonneg M.σ₀]

end Split

/-! ## Pathwise estimates -/

section Est

lemma amgm (η : ℝ) (hη : 0 < η) (z y : ℝ) : |z| * |y| ≤ η * z ^ 2 + y ^ 2 / (4 * η) := by
  have h : 0 ≤ (2 * η * |z| - |y|) ^ 2 := sq_nonneg _
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h3 : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [show η * z ^ 2 + y ^ 2 / (4 * η) = (4 * η ^ 2 * z ^ 2 + y ^ 2) / (4 * η) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma abs_le_one_add_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
  nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)]

/-- Integral of a function dominated by `a + b f`, `f ≥ 0`, over a subinterval of length `≤ 1`. -/
lemma int_le {g f : ℝ → ℝ} {c d e a b : ℝ} (hcd : c ≤ d) (hde : d ≤ e) (he1 : e - c ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : ∀ w ∈ Icc c e, 0 ≤ f w) (hgc : ContinuousOn g (Icc c e))
    (hfc : ContinuousOn f (Icc c e)) (hg : ∀ w ∈ Icc c e, |g w| ≤ a + b * f w) :
    |∫ w in c..d, g w| ≤ a + b * ∫ w in c..e, f w := by
  have hsub : Icc c d ⊆ Icc c e := Icc_subset_Icc le_rfl hde
  have hgi : IntervalIntegrable (fun w => |g w|) volume c d :=
    (hgc.abs.mono hsub).intervalIntegrable_of_Icc hcd
  have hfi : IntervalIntegrable f volume c d := (hfc.mono hsub).intervalIntegrable_of_Icc hcd
  have hfi' : IntervalIntegrable f volume d e :=
    (hfc.mono (Icc_subset_Icc (hcd) le_rfl)).intervalIntegrable_of_Icc hde
  have h1 : ∫ w in c..d, (a + b * f w) = (d - c) * a + b * ∫ w in c..d, f w := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hfi.const_mul b),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have h2 : ∫ w in c..d, f w ≤ ∫ w in c..e, f w := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfi hfi']
    have : 0 ≤ ∫ w in d..e, f w :=
      intervalIntegral.integral_nonneg hde fun u hu => hf0 u ⟨hcd.trans hu.1, hu.2⟩
    linarith
  calc |∫ w in c..d, g w| ≤ ∫ w in c..d, |g w| := intervalIntegral.abs_integral_le_integral_abs hcd
    _ ≤ ∫ w in c..d, (a + b * f w) :=
        intervalIntegral.integral_mono_on hcd hgi (intervalIntegrable_const.add (hfi.const_mul b))
          (fun w hw => hg w (hsub hw))
    _ = (d - c) * a + b * ∫ w in c..d, f w := h1
    _ ≤ a + b * ∫ w in c..e, f w := by
        have : (d - c) * a ≤ a := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hb]

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model}

/-- the constant in `B_w² ≤ c_B (β_{t+w}² + β² + z² w²)` -/
noncomputable def cB (M : Model) (t : ℝ) : ℝ :=
  3 * (M.σ ^ 2 / M.ζ M.T ^ 2 + M.σ ^ 2 / M.ζ t ^ 2 + 1 / M.σ ^ 2)

lemma cB_nonneg (t : ℝ) : 0 ≤ cB M t := by unfold cB; positivity

lemma B_eq (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) (ω : Ω) :
    shiftBM W t w.toNNReal ω =
      M.σ * (betaZ M W z t β (t + w) ω / M.ζ (t + w) - β / M.ζ t) - z * w / M.σ := by
  have h1 := (zeta_pos M (by linarith : 0 ≤ t + w)).ne'
  have h2 := (zeta_pos M ht).ne'
  have h3 := M.hσ.ne'
  have hd := W_diff W ht (by linarith : t ≤ t + w) ω
  rw [add_sub_cancel_left] at hd
  unfold betaZ
  rw [hd, add_sub_cancel_left]
  field_simp
  ring

lemma B_sq (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w)
    (htw : t + w ≤ M.T) (ω : Ω) :
    shiftBM W t w.toNNReal ω ^ 2 ≤
      cB M t * (betaZ M W z t β (t + w) ω ^ 2 + β ^ 2 + z ^ 2 * w ^ 2) := by
  rw [B_eq W z β ht hw ω]
  have hz1 := zeta_pos M (by linarith : 0 ≤ t + w)
  have hzT := zeta_pos M (M.hT.le)
  have hz2 := zeta_pos M ht
  have hσ := M.hσ
  have hge : M.ζ M.T ≤ M.ζ (t + w) := zeta_ge ⟨by linarith, htw⟩
  set y := betaZ M W z t β (t + w) ω
  set a := M.σ * y / M.ζ (t + w)
  set b := M.σ * β / M.ζ t
  set d := z * w / M.σ
  have hrw : M.σ * (y / M.ζ (t + w) - β / M.ζ t) - z * w / M.σ = a - b - d := by
    simp only [a, b, d]; ring
  rw [hrw]
  have h3 : (a - b - d) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + d), sq_nonneg (b - d)]
  have ha : a ^ 2 ≤ M.σ ^ 2 / M.ζ M.T ^ 2 * y ^ 2 := by
    simp only [a]
    rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : M.ζ M.T ^ 2 ≤ M.ζ (t + w) ^ 2 := pow_le_pow_left₀ hzT.le hge 2
    nlinarith [mul_nonneg (sq_nonneg M.σ) (sq_nonneg y)]
  have hb : b ^ 2 = M.σ ^ 2 / M.ζ t ^ 2 * β ^ 2 := by simp only [b]; field_simp
  have hd : d ^ 2 = 1 / M.σ ^ 2 * (z ^ 2 * w ^ 2) := by simp only [d]; field_simp
  have c1 : M.σ ^ 2 / M.ζ M.T ^ 2 * y ^ 2 ≤ cB M t / 3 * y ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cB; have : 0 ≤ M.σ ^ 2 / M.ζ t ^ 2 + 1 / M.σ ^ 2 := by positivity
    linarith
  have c2 : M.σ ^ 2 / M.ζ t ^ 2 * β ^ 2 ≤ cB M t / 3 * β ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cB; have : 0 ≤ M.σ ^ 2 / M.ζ M.T ^ 2 + 1 / M.σ ^ 2 := by positivity
    linarith
  have c3 : 1 / M.σ ^ 2 * (z ^ 2 * w ^ 2) ≤ cB M t / 3 * (z ^ 2 * w ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold cB; have : 0 ≤ M.σ ^ 2 / M.ζ M.T ^ 2 + M.σ ^ 2 / M.ζ t ^ 2 := by positivity
    linarith
  nlinarith

end Est

section JRB

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model}

/-- uniform bounds for the (extended) coefficients on `[0, τ]` -/
structure CoefBd (P1e P1e' P2e P2e' q q' : ℝ → ℝ) (τ K : ℝ) : Prop where
  K0 : 0 ≤ K
  hP1 : ∀ w ∈ Icc 0 τ, |P1e w| ≤ K
  hP1' : ∀ w ∈ Icc 0 τ, |P1e' w| ≤ K
  hP2' : ∀ w ∈ Icc 0 τ, |P2e' w| ≤ K
  hP2 : ∀ w ∈ Icc 0 τ, |P2e w| ≤ K * w
  hq : ∀ w ∈ Icc 0 τ, |q w| ≤ K
  hq' : ∀ w ∈ Icc 0 τ, |q' w| ≤ K

lemma JR_bound (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    {P1e P1e' P2e P2e' q q' : ℝ → ℝ} {K : ℝ} (hb : CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K)
    (hc1' : Continuous P1e') (hc2' : Continuous P2e') (hcq : Continuous q) (hcq' : Continuous q')
    {ω : Ω} (hω : Continuous fun s => W s ω) {η : ℝ} (hη : 0 < η) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hvτ : v ≤ M.T - t) {v' : ℝ} (hv' : v' ∈ Icc 0 v) :
    |JR W t (M.T - t) (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w) q q' v' ω|
      ≤ 3 * K + 2 * K * η * z ^ 2 + 2 * (K * (1 + 1 / (4 * η)) * cB M t + K * cB M t) *
        (betaZ M W z t β (t + v') ω ^ 2 + (β ^ 2 + z ^ 2 * v ^ 2)
          + ∫ w in (0 : ℝ)..v, betaZ M W z t β (t + w) ω ^ 2) := by
  have K0 := hb.K0
  have hcB := cB_nonneg (M := M) t
  set κ := K * (1 + 1 / (4 * η)) * cB M t with hκ
  set A1 := K * cB M t with hA1
  have hκ0 : 0 ≤ κ := by positivity
  have hA10 : 0 ≤ A1 := by positivity
  set Bf : ℝ → ℝ := fun w => shiftBM W t w.toNNReal ω with hBf
  have hBc : Continuous Bf := bbf_cont W t ω hω
  set f : ℝ → ℝ := fun w => betaZ M W z t β (t + w) ω ^ 2 with hf
  have hmapsT : MapsTo (fun w => t + w) (Icc 0 v) (Icc 0 M.T) :=
    fun w hw => ⟨by linarith [ht.1, hw.1], by linarith [hw.2]⟩
  have hfc : ContinuousOn f (Icc 0 v) :=
    ((betaZ_cont W z t β ω hω).comp (continuousOn_const.add continuousOn_id) hmapsT).pow 2
  set Q := ∫ w in (0 : ℝ)..v, f w with hQ
  set E := β ^ 2 + z ^ 2 * v ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hQ0 : 0 ≤ Q := intervalIntegral.integral_nonneg hv0 (fun w _ => sq_nonneg _)
  have hmem : ∀ w ∈ Icc 0 v, w ∈ Icc 0 (M.T - t) := fun w hw => ⟨hw.1, hw.2.trans hvτ⟩
  have hBsq : ∀ w ∈ Icc 0 v, Bf w ^ 2 ≤ cB M t * (f w + E) := fun w hw => by
    have h1 := B_sq (M := M) W z β ht.1 hw.1 (by linarith [hw.2]) ω
    have hw2 : z ^ 2 * w ^ 2 ≤ z ^ 2 * v ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 2) (sq_nonneg z)
    calc Bf w ^ 2 ≤ cB M t * (f w + β ^ 2 + z ^ 2 * w ^ 2) := h1
      _ ≤ cB M t * (f w + E) := mul_le_mul_of_nonneg_left (by simp only [hE]; linarith) hcB
  -- pointwise bound `|p| ≤ K + |z| K`
  have hpb : ∀ w ∈ Icc 0 v, |P1e w + z * P2e w| ≤ K + |z| * K := fun w hw => by
    have h1 := hb.hP1 w (hmem w hw)
    have h2 := hb.hP2 w (hmem w hw)
    rw [abs_le] at h1 ⊢
    have h3 : |z * P2e w| ≤ |z| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h2.trans (by nlinarith [hw.2, hv1, hw.1])) (abs_nonneg _)
    rw [abs_le] at h3
    constructor <;> linarith [h3.1, h3.2]
  have hp'b : ∀ w ∈ Icc 0 v, |P1e' w + z * P2e' w| ≤ K + |z| * K := fun w hw => by
    have h1 := hb.hP1' w (hmem w hw)
    have h3 : |z * P2e' w| ≤ |z| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb.hP2' w (hmem w hw)) (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  -- `|(K + |z| K) y| ≤ K + K η z² + K (1 + 1/(4η)) y²`
  have hlin : ∀ (a y : ℝ), |a| ≤ K + |z| * K →
      |a * y| ≤ K + K * η * z ^ 2 + K * (1 + 1 / (4 * η)) * y ^ 2 := fun a y ha => by
    have h1 := abs_le_one_add_sq y
    have h2 := amgm η hη z y
    rw [abs_mul]
    calc |a| * |y| ≤ (K + |z| * K) * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = K * |y| + K * (|z| * |y|) := by ring
      _ ≤ K * (1 + y ^ 2) + K * (η * z ^ 2 + y ^ 2 / (4 * η)) := by
          gcongr
      _ = K + K * η * z ^ 2 + K * (1 + 1 / (4 * η)) * y ^ 2 := by ring
  have hv'1 : v' ∈ Icc 0 v := hv'
  -- the four pieces
  have hT1 : |(P1e v' + z * P2e v') * Bf v' + 1 / 2 * q v' * Bf v' ^ 2|
      ≤ K + K * η * z ^ 2 + (κ + A1) * (f v' + E) := by
    have h1 := hlin _ (Bf v') (hpb v' hv'1)
    have h2 : |1 / 2 * q v' * Bf v' ^ 2| ≤ K * Bf v' ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Bf v'))]
      have := hb.hq v' (hmem v' hv'1)
      have : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
      nlinarith [sq_nonneg (Bf v'), abs_nonneg (q v')]
    have h3 := hBsq v' hv'1
    have h4 : K * (1 + 1 / (4 * η)) * Bf v' ^ 2 + K * Bf v' ^ 2 ≤ (κ + A1) * (f v' + E) := by
      have : K * (1 + 1 / (4 * η)) * Bf v' ^ 2 + K * Bf v' ^ 2 =
          (K * (1 + 1 / (4 * η)) + K) * Bf v' ^ 2 := by ring
      rw [this, hκ, hA1]
      calc (K * (1 + 1 / (4 * η)) + K) * Bf v' ^ 2
          ≤ (K * (1 + 1 / (4 * η)) + K) * (cB M t * (f v' + E)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    calc _ ≤ |(P1e v' + z * P2e v') * Bf v'| + |1 / 2 * q v' * Bf v' ^ 2| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hT2 : |∫ w in (0 : ℝ)..v', (P1e' w + z * P2e' w) * Bf w|
      ≤ (K + K * η * z ^ 2 + κ * E) + κ * Q := by
    refine int_le hv'.1 hv'.2 (by linarith) (by positivity) hκ0 (fun w _ => sq_nonneg _)
      ((hc1'.add (continuous_const.mul hc2')).mul hBc).continuousOn hfc (fun w hw => ?_)
    have h1 := hlin _ (Bf w) (hp'b w hw)
    have h2 := mul_le_mul_of_nonneg_left (hBsq w hw) (by positivity : 0 ≤ K * (1 + 1 / (4 * η)))
    calc _ ≤ K + K * η * z ^ 2 + K * (1 + 1 / (4 * η)) * Bf w ^ 2 := h1
      _ ≤ K + K * η * z ^ 2 + K * (1 + 1 / (4 * η)) * (cB M t * (f w + E)) := by linarith
      _ = _ := by rw [hκ]; ring
  have hT3 : |∫ w in (0 : ℝ)..v', q' w * Bf w ^ 2| ≤ A1 * E + A1 * Q := by
    refine int_le hv'.1 hv'.2 (by linarith) (by positivity) hA10 (fun w _ => sq_nonneg _)
      (hcq'.mul (hBc.pow 2)).continuousOn hfc (fun w hw => ?_)
    have h1 := hb.hq' w (hmem w hw)
    have h2 := hBsq w hw
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Bf w))]
    calc |q' w| * Bf w ^ 2 ≤ K * Bf w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ K * (cB M t * (f w + E)) := mul_le_mul_of_nonneg_left h2 K0
      _ = _ := by rw [hA1]; ring
  have hT4 : |∫ w in (0 : ℝ)..v', q w| ≤ K + 0 * Q := by
    refine int_le hv'.1 hv'.2 (by linarith) K0 le_rfl (fun w _ => sq_nonneg _)
      hcq.continuousOn hfc (fun w hw => ?_)
    simpa using hb.hq w (hmem w hw)
  have hmin : min v' (M.T - t) = v' := min_eq_left (hv'.2.trans hvτ)
  have heq : JR W t (M.T - t) (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w) q q' v' ω
      = ((P1e v' + z * P2e v') * Bf v' + 1 / 2 * q v' * Bf v' ^ 2)
        - ((∫ w in (0 : ℝ)..v', (P1e' w + z * P2e' w) * Bf w)
          + 1 / 2 * ∫ w in (0 : ℝ)..v', q' w * Bf w ^ 2)
        - 1 / 2 * ∫ w in (0 : ℝ)..v', q w := by
    unfold JR; rw [hmin]
  rw [heq]
  have hfv' : f v' = betaZ M W z t β (t + v') ω ^ 2 := rfl
  have hab : ∀ a b c d : ℝ, |a - (b + 1 / 2 * c) - 1 / 2 * d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have h1 := abs_sub (a - (b + 1 / 2 * c)) (1 / 2 * d)
    have h2 := abs_sub a (b + 1 / 2 * c)
    have h3 := abs_add_le b (1 / 2 * c)
    have h4 : |1 / 2 * c| ≤ |c| := by rw [abs_mul]; norm_num; nlinarith [abs_nonneg c]
    have h5 : |1 / 2 * d| ≤ |d| := by rw [abs_mul]; norm_num; nlinarith [abs_nonneg d]
    linarith
  refine (hab _ _ _ _).trans ?_
  have hf0 : 0 ≤ f v' := sq_nonneg _
  have e1 := mul_nonneg (add_nonneg hκ0 hA10) hf0
  have e2 := mul_nonneg (add_nonneg hκ0 hA10) hQ0
  have e3 : 2 * (κ + A1) * (f v' + E + Q) = 2 * (κ + A1) * f v' + 2 * (κ + A1) * E
    + 2 * (κ + A1) * Q := by ring
  have e4 : (κ + A1) * (f v' + E) = (κ + A1) * f v' + (κ + A1) * E := by ring
  have e5 : 0 * Q = 0 := zero_mul Q
  rw [e3]
  rw [e4] at hT1
  rw [e5] at hT4
  linarith

end JRB

section XB

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model} {c : Coeffs}

lemma drift_pt (η : ℝ) (hη : 0 < η) (KA a z r b : ℝ) (hKA0 : 0 ≤ KA) (h1 : |a| ≤ KA) :
    |a * (b - r) * (z - r)| ≤ KA * (2 * η * z ^ 2 + 2 * η * r ^ 2 + r ^ 2 / (2 * η))
      + KA / (2 * η) * b ^ 2 := by
  have h2 := amgm η hη (z - r) (b - r)
  have e1 : (z - r) ^ 2 ≤ 2 * z ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (z + r)]
  have e2 : (b - r) ^ 2 ≤ 2 * b ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (b + r)]
  have e3 : (b - r) ^ 2 / (4 * η) ≤ (2 * b ^ 2 + 2 * r ^ 2) / (4 * η) :=
    div_le_div_of_nonneg_right e2 (by positivity)
  have e4 : (2 * b ^ 2 + 2 * r ^ 2) / (4 * η) = b ^ 2 / (2 * η) + r ^ 2 / (2 * η) := by
    field_simp; ring
  have e5 : η * (z - r) ^ 2 ≤ η * (2 * z ^ 2 + 2 * r ^ 2) := mul_le_mul_of_nonneg_left e1 hη.le
  have h4 : |z - r| * |b - r| ≤ 2 * η * z ^ 2 + 2 * η * r ^ 2 + r ^ 2 / (2 * η)
      + b ^ 2 / (2 * η) := by linarith
  have h3 : |a * (b - r) * (z - r)| = |a| * (|z - r| * |b - r|) := by
    rw [abs_mul, abs_mul]; ring
  rw [h3]
  calc |a| * (|z - r| * |b - r|)
      ≤ KA * (2 * η * z ^ 2 + 2 * η * r ^ 2 + r ^ 2 / (2 * η) + b ^ 2 / (2 * η)) :=
        mul_le_mul h1 h4 (by positivity) hKA0
    _ = _ := by ring

lemma D_bound (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (β z : ℝ) {KA : ℝ} (hKA : ∀ u ∈ Icc 0 M.T, |AA M c u| ≤ KA)
    {ω : Ω} (hω : Continuous fun s => W s ω) {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ∈ Icc t M.T)
    (hs1 : s - t ≤ 1) {u : ℝ} (hu : u ∈ Icc t s) :
    |∫ w in t..u, πp M c W t z β w ω * (z - M.r)|
      ≤ KA * (2 * η * z ^ 2 + 2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η))
        + KA / (2 * η) * ∫ w in t..s, betaZ M W z t β w ω ^ 2 := by
  have hKA0 : 0 ≤ KA := (abs_nonneg _).trans (hKA 0 ⟨le_rfl, M.hT.le⟩)
  have hsub : Icc t s ⊆ Icc 0 M.T := Icc_subset_Icc ht.1 hs.2
  have hπc : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t s) :=
    ((pi_cont hc W z t β ω hω).mono hsub).mul continuousOn_const
  refine int_le hu.1 hu.2 hs1 (by positivity) (by positivity) (fun w _ => sq_nonneg _)
    hπc (((betaZ_cont W z t β ω hω).mono hsub).pow 2) (fun w hw => ?_)
  exact drift_pt η hη KA (AA M c w) z M.r (betaZ M W z t β w ω) hKA0 (hKA w (hsub hw))

lemma G_bound (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (x β z : ℝ) {P1e P1e' P2e P2e' q q' : ℝ → ℝ} {K KA : ℝ}
    (hb : CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K) (hKA : ∀ u ∈ Icc 0 M.T, |AA M c u| ≤ KA)
    (hc1' : Continuous P1e') (hc2' : Continuous P2e') (hcq : Continuous q) (hcq' : Continuous q')
    {ω : Ω} (hω : Continuous fun s => W s ω) {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ∈ Icc t M.T)
    (hs1 : s - t ≤ 1) {u : ℝ} (hu : u ∈ Icc t s) :
    |GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' u ω|
      ≤ (|x| + KA * (2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η)) + 3 * K
          + 2 * (K * (1 + 1 / (4 * η)) * cB M t + K * cB M t) * β ^ 2)
        + (2 * (KA + K) * η + 2 * (K * (1 + 1 / (4 * η)) * cB M t + K * cB M t) * (s - t) ^ 2)
          * z ^ 2
        + (KA / (2 * η) + 2 * (K * (1 + 1 / (4 * η)) * cB M t + K * cB M t)) *
          (∫ w in t..s, betaZ M W z t β w ω ^ 2)
        + 2 * (K * (1 + 1 / (4 * η)) * cB M t + K * cB M t) * betaZ M W z t β u ω ^ 2 := by
  set κ := K * (1 + 1 / (4 * η)) * cB M t + K * cB M t with hκ
  set v := s - t with hv
  have hv0 : 0 ≤ v := by simp only [hv]; linarith [hs.1]
  have hvτ : v ≤ M.T - t := by simp only [hv]; linarith [hs.2]
  have hQeq : ∫ w in (0 : ℝ)..v, betaZ M W z t β (t + w) ω ^ 2 =
      ∫ w in t..s, betaZ M W z t β w ω ^ 2 := by
    have := intervalIntegral.integral_comp_add_left (fun u => betaZ M W z t β u ω ^ 2) t
      (a := 0) (b := v)
    simp only [add_zero, hv, add_sub_cancel] at this
    exact this
  have hu' : u - t ∈ Icc 0 v := ⟨by linarith [hu.1], by simp only [hv]; linarith [hu.2]⟩
  have hJ := JR_bound (M := M) W z β ht hb hc1' hc2' hcq hcq' hω hη hv0 hs1 hvτ hu'
  rw [hQeq, add_sub_cancel] at hJ
  have hDu := D_bound hc W ht β z hKA hω hη hs hs1 hu
  have hcoe : (((u - t).toNNReal : ℝ)) = u - t := Real.coe_toNNReal _ (by linarith [hu.1])
  have heq : GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' u ω = x + (∫ w in t..u, πp M c W t z β w ω * (z - M.r))
        + JR W t (M.T - t) (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w) q q'
          (u - t) ω := by
    unfold GG; rw [hcoe]
  rw [heq]
  have habs := abs_add_le (x + ∫ w in t..u, πp M c W t z β w ω * (z - M.r))
    (JR W t (M.T - t) (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w) q q' (u - t) ω)
  have habs2 := abs_add_le x (∫ w in t..u, πp M c W t z β w ω * (z - M.r))
  have e1 : 2 * κ * (betaZ M W z t β u ω ^ 2 + (β ^ 2 + z ^ 2 * v ^ 2)
      + ∫ w in t..s, betaZ M W z t β w ω ^ 2) =
      2 * κ * betaZ M W z t β u ω ^ 2 + 2 * κ * β ^ 2 + 2 * κ * v ^ 2 * z ^ 2
        + 2 * κ * ∫ w in t..s, betaZ M W z t β w ω ^ 2 := by ring
  rw [e1] at hJ
  have e2 : KA * (2 * η * z ^ 2 + 2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η)) =
      KA * 2 * η * z ^ 2 + KA * (2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η)) := by ring
  rw [e2] at hDu
  have e3 : (2 * (KA + K) * η + 2 * κ * v ^ 2) * z ^ 2 = KA * 2 * η * z ^ 2 + 2 * K * η * z ^ 2
      + 2 * κ * v ^ 2 * z ^ 2 := by ring
  have e4 : (KA / (2 * η) + 2 * κ) * ∫ w in t..s, betaZ M W z t β w ω ^ 2 =
      KA / (2 * η) * (∫ w in t..s, betaZ M W z t β w ω ^ 2)
        + 2 * κ * ∫ w in t..s, betaZ M W z t β w ω ^ 2 := by ring
  clear_value κ v
  calc _ ≤ _ := habs
    _ ≤ (|x| + |∫ w in t..u, πp M c W t z β w ω * (z - M.r)|) + |JR W t (M.T - t)
          (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w) q q' (u - t) ω| :=
        add_le_add habs2 le_rfl
    _ ≤ _ := add_le_add (add_le_add le_rfl hDu) hJ
    _ = _ := by ring

lemma Y_bound (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (x β z : ℝ) {P1e P1e' P2e P2e' q q' : ℝ → ℝ} {K KA : ℝ}
    (hb : CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K) (hKA : ∀ u ∈ Icc 0 M.T, |AA M c u| ≤ KA)
    (hc1 : Continuous P1e) (hc1' : Continuous P1e') (hc2 : Continuous P2e)
    (hc2' : Continuous P2e') (hcq : Continuous q) (hcq' : Continuous q')
    {ω : Ω} (hω : Continuous fun s => W s ω) {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ∈ Icc t M.T)
    (hs1 : s - t ≤ 1) {Gc Gz Gq κ' : ℝ} (hGc : 0 ≤ Gc) (hGz : 0 ≤ Gz) (hGq : 0 ≤ Gq)
    (hκ' : 0 ≤ κ')
    (hG : ∀ u ∈ Icc t s, |GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' u ω|
      ≤ Gc + Gz * z ^ 2 + Gq * (∫ w in t..s, betaZ M W z t β w ω ^ 2)
        + κ' * betaZ M W z t β u ω ^ 2) :
    |YY M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' s ω|
      ≤ Real.exp |M.r| * (Gc + Gz * z ^ 2 + Gq * (∫ w in t..s, betaZ M W z t β w ω ^ 2))
        + Real.exp |M.r| * κ' * (∫ w in t..s, betaZ M W z t β w ω ^ 2) := by
  have hsub : Icc t s ⊆ Icc 0 M.T := Icc_subset_Icc ht.1 hs.2
  have hQ0 : 0 ≤ ∫ w in t..s, betaZ M W z t β w ω ^ 2 :=
    intervalIntegral.integral_nonneg hs.1 (fun u _ => sq_nonneg _)
  have hGcont : ContinuousOn (fun u => GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' u ω) (Icc t s) :=
    (GG_cont hc ht (hc1.add (continuous_const.mul hc2)) (hc1'.add (continuous_const.mul hc2'))
      hcq hcq' hω).mono (Icc_subset_Icc le_rfl hs.2)
  have heq : YY M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' s ω = ∫ u in t..s, Real.exp (M.r * (s - u)) *
        GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
          (fun w => P1e' w + z * P2e' w) q q' u ω := by
    unfold YY
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    rw [← mul_assoc, ← Real.exp_add, show M.r * s + -(M.r * u) = M.r * (s - u) by ring]
  rw [heq]
  refine int_le hs.1 le_rfl hs1 (by positivity) (by positivity) (fun w _ => sq_nonneg _)
    ((Continuous.continuousOn (by fun_prop)).mul hGcont)
    (((betaZ_cont W z t β ω hω).mono hsub).pow 2) (fun u hu => ?_)
  have he : Real.exp (M.r * (s - u)) ≤ Real.exp |M.r| := by
    apply Real.exp_le_exp.2
    have : |M.r * (s - u)| ≤ |M.r| := by
      rw [abs_mul]
      have : |s - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      nlinarith [abs_nonneg M.r, abs_nonneg (s - u)]
    linarith [le_abs_self (M.r * (s - u))]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hG u hu
  calc Real.exp (M.r * (s - u)) * |GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
        (fun w => P1e' w + z * P2e' w) q q' u ω|
      ≤ Real.exp |M.r| * (Gc + Gz * z ^ 2 + Gq * (∫ w in t..s, betaZ M W z t β w ω ^ 2)
        + κ' * betaZ M W z t β u ω ^ 2) :=
        mul_le_mul he h1 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

lemma comb_arith {G Y r Gc Gz Gq κ Q b2 z : ℝ} (hGc : 0 ≤ Gc) (hGz : 0 ≤ Gz) (hGq : 0 ≤ Gq)
    (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hb2 : 0 ≤ b2)
    (hG : |G| ≤ Gc + Gz * z ^ 2 + Gq * Q + κ * b2)
    (hY : |Y| ≤ Real.exp |r| * (Gc + Gz * z ^ 2 + Gq * Q) + Real.exp |r| * κ * Q) :
    |G + r * Y| ≤ (1 + |r| * Real.exp |r|) * (Gc + Gz * z ^ 2 + (Gq + κ) * (b2 + Q)) := by
  have hL0 : 0 ≤ |r| := abs_nonneg _
  have he0 : 0 ≤ Real.exp |r| := (Real.exp_pos _).le
  have hz : 0 ≤ Gz * z ^ 2 := mul_nonneg hGz (sq_nonneg z)
  set S := Gc + Gz * z ^ 2 + (Gq + κ) * (b2 + Q) with hS
  have h1 : Gc + Gz * z ^ 2 + Gq * Q + κ * b2 ≤ S := by
    rw [hS]; nlinarith [mul_nonneg hGq hb2, mul_nonneg hκ hQ]
  have h2 : Real.exp |r| * (Gc + Gz * z ^ 2 + Gq * Q) + Real.exp |r| * κ * Q
      ≤ Real.exp |r| * S := by
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ he0
    rw [hS]; nlinarith [mul_nonneg hGq hb2, mul_nonneg hκ hb2]
  have h3 : |r * Y| ≤ |r| * (Real.exp |r| * S) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY.trans h2) hL0
  calc |G + r * Y| ≤ |G| + |r * Y| := abs_add_le _ _
    _ ≤ S + |r| * (Real.exp |r| * S) := add_le_add (hG.trans h1) h3
    _ = _ := by ring

lemma X_bound (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (x β z : ℝ) {P1e P1e' P2e P2e' q q' : ℝ → ℝ} {K KA : ℝ}
    (hb : CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K) (hKA : ∀ u ∈ Icc 0 M.T, |AA M c u| ≤ KA)
    (hc1 : Continuous P1e) (hc1' : Continuous P1e') (hc2 : Continuous P2e)
    (hc2' : Continuous P2e') (hcq : Continuous q) (hcq' : Continuous q')
    {ω : Ω} (hω : Continuous fun s => W s ω) {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ∈ Icc t M.T)
    (hs1 : s - t ≤ 1) {Gc Gz Gq κ' : ℝ} (hGc : 0 ≤ Gc) (hGz : 0 ≤ Gz) (hGq : 0 ≤ Gq)
    (hκ' : 0 ≤ κ')
    (hG : ∀ u ∈ Icc t s, |GG M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w)
      (fun w => P1e' w + z * P2e' w) q q' u ω|
      ≤ Gc + Gz * z ^ 2 + Gq * (∫ w in t..s, betaZ M W z t β w ω ^ 2)
        + κ' * betaZ M W z t β u ω ^ 2) :
    |XX M c W t z β x (M.T - t) (fun w => P1e w + z * P2e w) (fun w => P1e' w + z * P2e' w)
        q q' s ω|
      ≤ (1 + |M.r| * Real.exp |M.r|) * (Gc + Gz * z ^ 2 + (Gq + κ') *
          (betaZ M W z t β s ω ^ 2 + ∫ w in t..s, betaZ M W z t β w ω ^ 2)) := by
  have hY := Y_bound hc W ht x β z hb hKA hc1 hc1' hc2 hc2' hcq hcq' hω hη hs hs1 hGc hGz hGq
    hκ' hG
  have hQ0 : 0 ≤ ∫ w in t..s, betaZ M W z t β w ω ^ 2 :=
    intervalIntegral.integral_nonneg hs.1 (fun u _ => sq_nonneg _)
  exact comb_arith hGc hGz hGq hκ' hQ0 (sq_nonneg _) (hG s ⟨hs.1, le_rfl⟩) hY

end XB

section Coef

variable {M : Model} {c : Coeffs}

lemma glob_cont {p p' : ℝ → ℝ} (hp : ∀ u, HasDerivAt p (p' u) u) : Continuous p :=
  continuous_iff_continuousAt.2 fun u => (hp u).continuousAt

lemma coef_exists (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) (β : ℝ) :
    ∃ P1e P1e' P2e P2e' q q' : ℝ → ℝ, ∃ K : ℝ,
      (∀ u, HasDerivAt P1e (P1e' u) u) ∧ Continuous P1e' ∧
      (∀ u, HasDerivAt P2e (P2e' u) u) ∧ Continuous P2e' ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧
      EqOn P1e (P1 M c t β) (Icc 0 (M.T - t)) ∧ EqOn P2e (P2 M c t) (Icc 0 (M.T - t)) ∧
      EqOn q (QQ M c t) (Icc 0 (M.T - t)) ∧ CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K := by
  have hτ : 0 ≤ M.T - t := sub_nonneg.2 ht.2
  obtain ⟨P1e, P1e', h1, h1', e1⟩ := c1_extend hτ (c1_P1 hc ht β)
  obtain ⟨P2e, P2e', h2, h2', e2⟩ := c1_extend hτ (c1_P2 hc ht)
  obtain ⟨q, q', hq, hq', eq⟩ := c1_extend hτ (c1_QQ hc ht)
  obtain ⟨K1, K10, hK1⟩ := bdd_on (glob_cont h1).continuousOn (a := 0) (b := M.T - t)
  obtain ⟨K2, K20, hK2⟩ := bdd_on h1'.continuousOn (a := 0) (b := M.T - t)
  obtain ⟨K3, K30, hK3⟩ := bdd_on h2'.continuousOn (a := 0) (b := M.T - t)
  obtain ⟨K4, K40, hK4⟩ := bdd_on (glob_cont hq).continuousOn (a := 0) (b := M.T - t)
  obtain ⟨K5, K50, hK5⟩ := bdd_on hq'.continuousOn (a := 0) (b := M.T - t)
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  obtain ⟨K6, K60, hK6⟩ := bdd_on ((c1_mul hA hZ).cont.div_const M.σ)
  set K := max (max (max K1 K2) (max K3 K4)) (max K5 K6) with hK
  have l1 : K1 ≤ K := by simp only [hK]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have l2 : K2 ≤ K := by simp only [hK]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have l3 : K3 ≤ K := by simp only [hK]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have l4 : K4 ≤ K := by simp only [hK]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have l5 : K5 ≤ K := by simp only [hK]; exact le_max_of_le_right (le_max_left _ _)
  have l6 : K6 ≤ K := by simp only [hK]; exact le_max_of_le_right (le_max_right _ _)
  refine ⟨P1e, P1e', P2e, P2e', q, q', K, h1, h1', h2, h2', hq, hq', e1, e2, eq,
    ⟨K10.trans l1, fun w hw => (hK1 w hw).trans l1, fun w hw => (hK2 w hw).trans l2,
     fun w hw => (hK3 w hw).trans l3, fun w hw => ?_, fun w hw => (hK4 w hw).trans l4,
     fun w hw => (hK5 w hw).trans l5⟩⟩
  rw [e2 hw]
  have h6 := hK6 w hw
  have : P2 M c t w = (AA M c (t + w) * M.ζ (t + w) / M.σ) * w := by
    unfold P2; ring
  rw [this, abs_mul, abs_of_nonneg hw.1]
  exact mul_le_mul_of_nonneg_right (h6.trans l6) hw.1

end Coef

section Moments

lemma rpow_le_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ℝ) :
    |y| ^ ρ ≤ Real.exp (ρ ^ 2 / 4) * Real.exp (y ^ 2) := by
  rw [← Real.exp_add]
  rcases eq_or_lt_of_le (abs_nonneg y) with h0 | hpos
  · rw [← h0]
    exact (Real.zero_rpow_le_one ρ).trans (Real.one_le_exp (by positivity))
  · rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.2
    have hl : Real.log |y| ≤ |y| - 1 := Real.log_le_sub_one_of_pos hpos
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - ρ / 2), mul_le_mul_of_nonneg_left hl hρ]

lemma pi_rpow {ρ KA A b r : ℝ} (hρ : 0 ≤ ρ) (hA : |A| ≤ KA) :
    |A * (b - r)| ^ ρ ≤ KA ^ ρ * Real.exp (ρ ^ 2 / 4) * Real.exp (2 * r ^ 2) *
      Real.exp (2 * b ^ 2) := by
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h1 : |A| ^ ρ ≤ KA ^ ρ := Real.rpow_le_rpow (abs_nonneg _) hA hρ
  have h2 := rpow_le_exp hρ (b - r)
  have h3 : Real.exp ((b - r) ^ 2) ≤ Real.exp (2 * r ^ 2) * Real.exp (2 * b ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg (b + r)]
  have hKA : 0 ≤ KA ^ ρ := Real.rpow_nonneg ((abs_nonneg _).trans hA) _
  calc |A| ^ ρ * |b - r| ^ ρ ≤ KA ^ ρ * (Real.exp (ρ ^ 2 / 4) * Real.exp ((b - r) ^ 2)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg _) _) hKA
    _ ≤ KA ^ ρ * (Real.exp (ρ ^ 2 / 4) * (Real.exp (2 * r ^ 2) * Real.exp (2 * b ^ 2))) := by
        gcongr
    _ = _ := by ring

lemma exp_split (a b : ℝ) : Real.exp (a + b) ≤ 1 / 2 * Real.exp (2 * a) + 1 / 2 * Real.exp (2 * b) := by
  have e1 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
  rw [Real.exp_add, e1, e2]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

lemma first_pt {k r T s X XXv Λ L Gc Gz Gq b2 Q Qb z ε C₀ : ℝ} (hk : 0 < k) (hs0 : 0 ≤ s)
    (hsT : s ≤ T) (hX : X = XXv) (hΛ : 0 ≤ Λ) (hL : L = 3 * k * Real.exp (|r| * T) * Λ)
    (hXb : |XXv| ≤ Λ * (Gc + Gz * z ^ 2 + Gq * (b2 + Q)))
    (hGz : L * Gz ≤ 2 * ε / 3) (hGq : L * Gq ≤ C₀ / 2) (hGq0 : 0 ≤ Gq) (hb2 : 0 ≤ b2)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Qb) :
    Real.exp (-3 * k * Real.exp (r * (T - s)) * X) ≤
      Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) / 2 *
        (Real.exp (C₀ * b2) + Real.exp (C₀ * Qb)) := by
  have he : Real.exp (r * (T - s)) ≤ Real.exp (|r| * T) := by
    apply Real.exp_le_exp.2
    have : r * (T - s) ≤ |r| * (T - s) :=
      mul_le_mul_of_nonneg_right (le_abs_self r) (by linarith)
    nlinarith [abs_nonneg r]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h1 : -3 * k * Real.exp (r * (T - s)) * X ≤ 3 * k * Real.exp (|r| * T) * |XXv| := by
    rw [hX]
    have : -3 * k * Real.exp (r * (T - s)) * XXv ≤ 3 * k * Real.exp (r * (T - s)) * |XXv| := by
      have := neg_abs_le XXv
      have hp : 0 ≤ 3 * k * Real.exp (r * (T - s)) := by positivity
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _))
  have h2 : 3 * k * Real.exp (|r| * T) * |XXv| ≤ L * (Gc + Gz * z ^ 2 + Gq * (b2 + Q)) := by
    rw [hL, mul_assoc _ Λ]
    exact mul_le_mul_of_nonneg_left hXb (by positivity)
  have hz : L * Gz * z ^ 2 ≤ 2 * ε / 3 * z ^ 2 := mul_le_mul_of_nonneg_right hGz (sq_nonneg z)
  have hb : L * Gq * b2 ≤ C₀ / 2 * b2 := mul_le_mul_of_nonneg_right hGq hb2
  have hq1 : L * Gq * Q ≤ L * Gq * Qb := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hq2 : L * Gq * Qb ≤ C₀ / 2 * Qb := mul_le_mul_of_nonneg_right hGq (hQ0.trans hQ)
  have hexp : -3 * k * Real.exp (r * (T - s)) * X ≤
      (L * Gc + 2 * ε / 3 * z ^ 2) + (C₀ / 2 * b2 + C₀ / 2 * Qb) := by nlinarith
  calc Real.exp (-3 * k * Real.exp (r * (T - s)) * X)
      ≤ Real.exp ((L * Gc + 2 * ε / 3 * z ^ 2) + (C₀ / 2 * b2 + C₀ / 2 * Qb)) :=
        Real.exp_le_exp.2 hexp
    _ = Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) *
          Real.exp (C₀ / 2 * b2 + C₀ / 2 * Qb) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) *
          (1 / 2 * Real.exp (2 * (C₀ / 2 * b2)) + 1 / 2 * Real.exp (2 * (C₀ / 2 * Qb))) :=
        mul_le_mul_of_nonneg_left (exp_split _ _) (by positivity)
    _ = _ := by
        rw [show 2 * (C₀ / 2 * b2) = C₀ * b2 by ring, show 2 * (C₀ / 2 * Qb) = C₀ * Qb by ring]
        ring

variable {Ω : Type*} [MeasurableSpace Ω]

lemma lint_first {P : Measure Ω} {F f g : Ω → ℝ} {E A1 A2 : ℝ} (hE : 0 ≤ E)
    (hf : AEMeasurable f P) (hpt : ∀ᵐ ω ∂P, F ω ≤ E * (Real.exp (f ω) + Real.exp (g ω)))
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal A1)
    (h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (g ω)) ∂P ≤ ENNReal.ofReal A2)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (E * (A1 + A2)) := by
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal E * (ENNReal.ofReal (Real.exp (f ω)) +
          ENNReal.ofReal (Real.exp (g ω))) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hpt] with ω hω
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hE]
        exact ENNReal.ofReal_le_ofReal hω
    _ = ENNReal.ofReal E * (∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (g ω)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_left' (Real.measurable_exp.comp_aemeasurable hf).ennreal_ofReal _
    _ ≤ ENNReal.ofReal E * (ENNReal.ofReal A1 + ENNReal.ofReal A2) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hE, ENNReal.ofReal_add hA1 hA2]

lemma lint_second {P : Measure Ω} {F f : Ω → ℝ} {D A : ℝ} (hD : 0 ≤ D)
    (hpt : ∀ ω, F ω ≤ D * Real.exp (f ω))
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (D * A) := by
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal D * ENNReal.ofReal (Real.exp (f ω)) ∂P := by
        apply lintegral_mono
        intro ω
        simp only
        rw [← ENNReal.ofReal_mul hD]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal D * ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal A := by gcongr
    _ = _ := (ENNReal.ofReal_mul hD).symm

end Moments

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

lemma betaZ_aem {M : Model} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (z t β s : ℝ) : AEMeasurable (fun ω => betaZ M W z t β s ω) P := by
  have h1 := hW.aemeasurable s.toNNReal
  have h2 := hW.aemeasurable t.toNNReal
  unfold betaZ
  fun_prop

lemma choose_eta {L KA K ε : ℝ} (hL : 0 ≤ L) (hKA : 0 ≤ KA) (hK : 0 ≤ K) (hε : 0 < ε) :
    L * (2 * (KA + K) * (ε / (6 * (L * (KA + K) + 1)))) ≤ ε / 3 := by
  have hpos : 0 < L * (KA + K) + 1 := by positivity
  rw [show L * (2 * (KA + K) * (ε / (6 * (L * (KA + K) + 1)))) =
    ε / 3 * (L * (KA + K) / (L * (KA + K) + 1)) by field_simp; ring]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one hpos]; linarith

lemma choose_v {L κ ε v : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hε : 0 < ε) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hv : v ≤ ε / (6 * (κ * L + 1))) : L * (2 * κ * v ^ 2) ≤ ε / 3 := by
  have hpos : 0 < κ * L + 1 := by positivity
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have h1 : L * (2 * κ * v ^ 2) ≤ 2 * (κ * L) * (ε / (6 * (κ * L + 1))) := by
    have : L * (2 * κ * v ^ 2) = 2 * (κ * L) * v ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hv2.trans hv) (by positivity)
  refine h1.trans ?_
  rw [show 2 * (κ * L) * (ε / (6 * (κ * L + 1))) = ε / 3 * (κ * L / (κ * L + 1)) by
    field_simp; ring]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one hpos]; linarith

lemma pt_bound (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) {t : ℝ}
    (htI : t ∈ Icc 0 M.T) (x β z : ℝ) {P1e P1e' P2e P2e' q q' : ℝ → ℝ} {K KA : ℝ}
    (h1 : ∀ u, HasDerivAt P1e (P1e' u) u) (h1' : Continuous P1e')
    (h2 : ∀ u, HasDerivAt P2e (P2e' u) u) (h2' : Continuous P2e')
    (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : Continuous q')
    (e1 : EqOn P1e (P1 M c t β) (Icc 0 (M.T - t))) (e2 : EqOn P2e (P2 M c t) (Icc 0 (M.T - t)))
    (eq : EqOn q (QQ M c t) (Icc 0 (M.T - t)))
    (hb : CoefBd P1e P1e' P2e P2e' q q' (M.T - t) K) (hKA : ∀ u ∈ Icc 0 M.T, |AA M c u| ≤ KA)
    {η : ℝ} (hη0 : 0 < η) {X : ℝ → Ω → ℝ} (hX : IsInsideWealth M P W (piStar M c) z t x β X)
    {s m : ℝ} (hsI : s ∈ Icc t M.T) (hs1 : s - t ≤ 1) (hsm : s ≤ m) (hm : m ≤ M.T)
    {Λ L κ Gc Gq C₀ ε : ℝ} (hΛ : Λ = 1 + |M.r| * Real.exp |M.r|)
    (hL : L = 3 * M.k * Real.exp (|M.r| * M.T) * Λ)
    (hκ : κ = K * (1 + 1 / (4 * η)) * cB M t + K * cB M t)
    (hGc : Gc = |x| + KA * (2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η)) + 3 * K + 2 * κ * β ^ 2)
    (hGq : Gq = KA / (2 * η) + 2 * κ + 2 * κ)
    (hGz : L * (2 * (KA + K) * η + 2 * κ * (s - t) ^ 2) ≤ 2 * ε / 3) (hLGq : L * Gq ≤ C₀ / 2) :
    ∀ᵐ ω ∂P, Real.exp (-3 * M.k * Real.exp (M.r * (M.T - s)) * X s ω) ≤
        Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) / 2 *
          (Real.exp (C₀ * betaZ M W z t β s ω ^ 2) +
            Real.exp (C₀ * ∫ u in t..m, betaZ M W z t β u ω ^ 2)) := by
  have hXX := XX_inside M c hc P W hW z htI x β (fun w => P1e w + z * P2e w)
    (fun w => P1e' w + z * P2e' w) q q'
    (fun u => (h1 u).add ((h2 u).const_mul z)) (h1'.add (continuous_const.mul h2')) hq hq'
    (fun w hw => by simp only; rw [e1 hw, e2 hw, PP_split]) eq
  have hae := pi_unique M c hc P W hW z htI x β X _ hX hXX
  have hκ0 : 0 ≤ κ := by have := cB_nonneg (M := M) t; have := hb.K0; rw [hκ]; positivity
  have hKA0 : 0 ≤ KA := (abs_nonneg _).trans (hKA 0 ⟨le_rfl, M.hT.le⟩)
  have hGq0 : 0 ≤ Gq := by rw [hGq]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hs0 : s ∈ Icc 0 M.T := ⟨htI.1.trans hsI.1, hsI.2⟩
  have K0 := hb.K0
  have hcB := cB_nonneg (M := M) t
  filter_upwards [hae, hW.cont] with ω hω hωc
  have hXb := X_bound hc W htI x β z hb hKA (glob_cont h1) h1' (glob_cont h2) h2'
    (glob_cont hq) hq' hωc hη0 hsI hs1 (by positivity)
    (by positivity) (by positivity) (by positivity)
    (fun u hu => G_bound hc W htI x β z hb hKA h1' h2' (glob_cont hq) hq' hωc hη0 hsI hs1 hu)
  rw [← hκ, ← hGc] at hXb
  rw [← hGq, ← hΛ] at hXb
  have hsub : Icc 0 m ⊆ Icc 0 M.T := Icc_subset_Icc le_rfl hm
  have hcont := ((betaZ_cont (M := M) W z t β ω hωc).mono hsub).pow 2
  have hQ : (∫ u in t..s, betaZ M W z t β u ω ^ 2) ≤ ∫ u in t..m, betaZ M W z t β u ω ^ 2 := by
    apply intervalIntegral.integral_mono_interval le_rfl hsI.1 hsm
      (Eventually.of_forall fun u => sq_nonneg _)
    exact (hcont.mono (by
      rw [uIcc_of_le (hsI.1.trans hsm)]
      exact Icc_subset_Icc htI.1 le_rfl)).intervalIntegrable
  exact first_pt M.hk hs0.1 hs0.2 (hω s hsI) hΛ0 hL hXb hGz hLGq hGq0 (sq_nonneg _)
    (intervalIntegral.integral_nonneg hsI.1 (fun u _ => sq_nonneg _)) hQ

lemma first_final {Ca Cb L Gc ε z B1 β : ℝ}
    (hCa : Ca = Real.exp (L * Gc) / 2 *
      (Real.sqrt 2 * Real.exp B1 + 4 / 3 * Real.exp (ε / 3 * β ^ 2))) (hCb : 0 ≤ Cb) :
    Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) / 2 *
      (Real.sqrt 2 * Real.exp (ε / 3 * z ^ 2 + B1) + 4 / 3 * Real.exp (ε / 3 * (z ^ 2 + β ^ 2)))
      ≤ (Ca + Cb + 1) * Real.exp (ε * z ^ 2) := by
  have hez : Real.exp (ε * z ^ 2) = Real.exp (2 * ε / 3 * z ^ 2) * Real.exp (ε / 3 * z ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.exp_add, mul_add (ε / 3), Real.exp_add, hez]
  have : Real.exp (L * Gc) * Real.exp (2 * ε / 3 * z ^ 2) / 2 *
      (Real.sqrt 2 * (Real.exp (ε / 3 * z ^ 2) * Real.exp B1) +
        4 / 3 * (Real.exp (ε / 3 * z ^ 2) * Real.exp (ε / 3 * β ^ 2))) =
      Ca * (Real.exp (2 * ε / 3 * z ^ 2) * Real.exp (ε / 3 * z ^ 2)) := by rw [hCa]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma second_final {D Ca Cb ε z B : ℝ} (hCb : Cb = D * (Real.sqrt 2 * Real.exp B))
    (hCa : 0 ≤ Ca) : D * (Real.sqrt 2 * Real.exp (ε * z ^ 2 + B)) ≤
      (Ca + Cb + 1) * Real.exp (ε * z ^ 2) := by
  rw [Real.exp_add]
  have : D * (Real.sqrt 2 * (Real.exp (ε * z ^ 2) * Real.exp B)) = Cb * Real.exp (ε * z ^ 2) := by
    rw [hCb]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem pi_star_condition_ii' (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleII M P W (piStar M c) := by
  intro t ht x β ε hε ρ hρ
  have htI : t ∈ Icc 0 M.T := ⟨ht.1, ht.2.le⟩
  obtain ⟨P1e, P1e', P2e, P2e', q, q', K, h1, h1', h2, h2', hq, hq', e1, e2, eq, hb⟩ :=
    coef_exists hc htI β
  obtain ⟨KA, KA0, hKA⟩ := bdd_on (c1_AA hc).cont
  have K0 := hb.K0
  have hk := M.hk
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + |M.r| * Real.exp |M.r| := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 3 * M.k * Real.exp (|M.r| * M.T) * Λ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (6 * (L * (KA + K) + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηb : L * (2 * (KA + K) * η) ≤ ε / 3 := by rw [hη]; exact choose_eta hL0 KA0 K0 hε
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = K * (1 + 1 / (4 * η)) * cB M t + K * cB M t := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by have := cB_nonneg (M := M) t; rw [hκ]; positivity
  obtain ⟨Gq, hGq⟩ : ∃ Gq, Gq = KA / (2 * η) + 2 * κ + 2 * κ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * (L * Gq) + 1 := ⟨_, rfl⟩
  have hC₀0 : 0 < C₀ := by
    have : 0 ≤ Gq := by rw [hGq]; positivity
    rw [hC₀]; positivity
  have hLGq : L * Gq ≤ C₀ / 2 := by rw [hC₀]; linarith
  obtain ⟨h, hh0, hh⟩ := lemma_C_1 M C₀ hC₀0 (ε / 3) (by positivity)
  obtain ⟨h₂, hh₂0, hh₂⟩ := lemma_C_1 M 2 (by norm_num) ε hε
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = ε / (6 * (κ * L + 1)) := ⟨_, rfl⟩
  have hv₀0 : 0 < v₀ := by rw [hv₀]; positivity
  have hT : 0 < M.T - t := by linarith [ht.2]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (min (min h h₂) (min (M.T - t) 1)) v₀ := ⟨_, rfl⟩
  have hm0 : 0 < μ := by
    rw [hμ]; simp only [lt_min_iff]; exact ⟨⟨⟨hh0, hh₂0⟩, hT, one_pos⟩, hv₀0⟩
  have hmh : μ ≤ h := hμ ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmh2 : μ ≤ h₂ :=
    hμ ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmT : μ ≤ M.T - t :=
    hμ ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm1 : μ ≤ 1 := hμ ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmv : μ ≤ v₀ := hμ ▸ min_le_right _ _
  obtain ⟨Gc, hGc⟩ : ∃ Gc, Gc = |x| + KA * (2 * η * M.r ^ 2 + M.r ^ 2 / (2 * η)) + 3 * K
      + 2 * κ * β ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = Real.exp (L * Gc) / 2 *
      (Real.sqrt 2 * Real.exp (3 * C₀ * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)
        + 4 / 3 * Real.exp (ε / 3 * β ^ 2)) := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = KA ^ ρ * Real.exp (ρ ^ 2 / 4) * Real.exp (2 * M.r ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; have := Real.rpow_nonneg KA0 ρ; positivity
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = D * (Real.sqrt 2 *
      Real.exp (3 * 2 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)) := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  refine ⟨3, by norm_num, t + μ / 2, ⟨by linarith, by linarith⟩, Ca + Cb + 1, by positivity, ?_⟩
  intro z X hX s hs
  have hsI : s ∈ Icc t M.T := ⟨hs.1, by linarith [hs.2]⟩
  have hs0 : s ∈ Icc 0 M.T := ⟨ht.1.trans hs.1, hsI.2⟩
  have hs1 : s - t ≤ 1 := by linarith [hs.2]
  have hsh : s ∈ Ico t (min (t + h) M.T) :=
    ⟨hs.1, lt_min (by linarith [hs.2]) (by linarith [hs.2])⟩
  have hsh2 : s ∈ Ico t (min (t + h₂) M.T) :=
    ⟨hs.1, lt_min (by linarith [hs.2]) (by linarith [hs.2])⟩
  constructor
  · -- the exponential moment (5.4)
    have hGz : L * (2 * (KA + K) * η + 2 * κ * (s - t) ^ 2) ≤ 2 * ε / 3 := by
      have := choose_v hL0 hκ0 hε (by linarith [hs.1]) hs1 (by rw [← hv₀]; linarith [hs.2])
      rw [mul_add]; linarith
    have hpt := pt_bound M c hc P W hW htI x β z h1 h1' h2 h2' hq hq' e1 e2 eq hb hKA hη0 hX hsI
      hs1 hsh.2.le (min_le_right _ _) hΛ hL hκ hGc hGq hGz hLGq
    have hCC := hh P W hW t ht β z
    have hf : AEMeasurable (fun ω => C₀ * betaZ M W z t β s ω ^ 2) P :=
      ((betaZ_aem hW z t β s).pow_const 2).const_mul C₀
    exact (lint_first (by positivity) hf hpt (hCC.2 s hsh) hCC.1 (by positivity)
      (by positivity)).trans (ENNReal.ofReal_le_ofReal (first_final hCa hCb0))
  · -- the moment of the strategy (5.5)
    have hpt : ∀ ω, |piStar M c s (X s ω) (betaZ M W z t β s ω)| ^ ρ ≤
        D * Real.exp (2 * betaZ M W z t β s ω ^ 2) := by
      intro ω
      rw [hD, piStar_eq]
      exact pi_rpow (by linarith) (hKA s hs0)
    exact (lint_second hD0 hpt ((hh₂ P W hW t ht β z).2 s hsh2)).trans
      (ENNReal.ofReal_le_ofReal (second_final hCb hCa0))

end Main

end PiII

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleII M P W (piStar M c) :=
  PiII.pi_star_condition_ii' M c hc P W hW
