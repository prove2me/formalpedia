-- Prove2me | solution 1 for EthierKurtz.SMI.mds_fidi_clt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:50:14.940885+00:00
-- url     : https://prove2.me/submissions/84a3480c-0361-4bf9-8b1b-7e12ff528230

import Mathlib
import Theorems.hex_e7.hex_14.Thm_Martingale_clt_of_mds_array

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.MdsFidiCltAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma tim_const {ι : Type*} {l : Filter ι} (a : ℝ) :
    TendstoInMeasure P (fun (_ : ι) (_ : Ω) => a) l (fun _ => a) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp only [dist_self]
  have : {x : Ω | ε ≤ (0:ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun x hx => absurd hx (not_le.2 hε))
  simp only [this, measure_empty]
  exact tendsto_const_nhds

lemma tim_add {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f l (fun _ => a)) (hg : TendstoInMeasure P g l (fun _ => b)) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) l (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hx ⊢
  by_contra hcon
  push Not at hcon
  have : |f n x + g n x - (a + b)| ≤ |f n x - a| + |g n x - b| := by
    rw [show f n x + g n x - (a + b) = (f n x - a) + (g n x - b) by ring]
    exact abs_add_le _ _
  linarith [hcon.1, hcon.2]

lemma tim_mul_det {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {a : ℝ} {c : ι → ℝ} {c0 : ℝ}
    (hc : Tendsto c l (𝓝 c0)) (hf : TendstoInMeasure P f l (fun _ => a)) :
    TendstoInMeasure P (fun n ω => c n * f n ω) l (fun _ => c0 * a) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  set η : ℝ := ε / (2 * (|c0| + 1)) with hη
  have hηpos : 0 < η := by positivity
  have h1 := hf η hηpos
  have hδ : 0 < min 1 (ε / (2 * (|a| + 1))) := lt_min one_pos (by positivity)
  have hev : ∀ᶠ n in l, dist (c n) c0 < min 1 (ε / (2 * (|a| + 1))) :=
    hc (Metric.ball_mem_nhds _ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with n hn
  apply measure_mono
  intro x hx
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hx hn ⊢
  by_contra hcon
  push Not at hcon
  have hn1 : |c n - c0| < 1 := lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 : |c n - c0| < ε / (2 * (|a| + 1)) := lt_of_lt_of_le hn (min_le_right _ _)
  have hcn : |c n| ≤ |c0| + 1 := by
    have := abs_sub_abs_le_abs_sub (c n) c0
    linarith
  have e1 : |c n * f n x - c0 * a| ≤ |c n| * |f n x - a| + |c n - c0| * |a| := by
    rw [show c n * f n x - c0 * a = c n * (f n x - a) + (c n - c0) * a by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have e2 : |c n| * |f n x - a| ≤ (|c0| + 1) * η :=
    mul_le_mul hcn hcon.le (abs_nonneg _) (by positivity)
  have e3 : (|c0| + 1) * η = ε / 2 := by
    rw [hη]; field_simp
  have e4 : |c n - c0| * |a| ≤ ε / (2 * (|a| + 1)) * |a| :=
    mul_le_mul_of_nonneg_right hn2.le (abs_nonneg _)
  have e5 : ε / (2 * (|a| + 1)) * |a| < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg a]
  linarith

lemma tim_sum {ι κ : Type*} {l : Filter ι} (s : Finset κ) (F : κ → ι → Ω → ℝ) (a : κ → ℝ)
    (h : ∀ j ∈ s, TendstoInMeasure P (F j) l (fun _ => a j)) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ s, F j n ω) l (fun _ => ∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tim_const (P := P) (l := l) (0 : ℝ))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact tim_add (h j (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma qv_scaled (D : ℕ → Ω → ℝ) (s : ℝ)
    (hqv : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k ω ^ 2) atTop (fun _ => s))
    (u : ℝ) (hu : 0 ≤ u) :
    TendstoInMeasure P (fun (n : ℕ) ω => (((n + 1 : ℕ) : ℝ))⁻¹ *
      ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * u⌋₊, D k ω ^ 2) atTop (fun _ => u * s) := by
  rcases hu.eq_or_lt with h0 | hpos
  · subst h0
    simpa using (tim_const (P := P) (l := (atTop : Filter ℕ)) (0 : ℝ))
  set m : ℕ → ℕ := fun n => ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ with hm
  have hx : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hmt : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (hx.atTop_mul_const hpos)
  have hr : Tendsto (fun n => (m n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 u) := by
    have := (tendsto_nat_floor_mul_div_atTop hu).comp hx
    refine this.congr fun n => ?_
    simp only [Function.comp, hm, mul_comm]
  have h2 := tim_mul_det hr (hqv.comp hmt)
  refine h2.congr_left (fun n => Eventually.of_forall fun ω => ?_)
  simp only [Function.comp]
  rw [show ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ = m n from rfl]
  by_cases hm0 : m n = 0
  · rw [hm0]; simp
  · have : (m n : ℝ) ≠ 0 := by exact_mod_cast hm0
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp


noncomputable def mfl {q : ℕ} (t : Fin q → ℝ≥0) (n : ℕ) (i : Fin q) : ℕ :=
  ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊

noncomputable def wt {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (n k : ℕ) : ℝ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, θ i * (if k < mfl t n i then 1 else 0)

lemma mfl_le {q : ℕ} (t : Fin q → ℝ≥0) (c : ℕ) (hc : ∀ i, (t i : ℝ) ≤ c) (n : ℕ) (i : Fin q) :
    mfl t n i ≤ c * (n + 1) := by
  unfold mfl
  apply Nat.floor_le_of_le
  push_cast
  have := hc i
  have : (0 : ℝ) ≤ n + 1 := by positivity
  nlinarith

lemma wt_eq_zero {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (c : ℕ) (hc : ∀ i, (t i : ℝ) ≤ c)
    (n k : ℕ) (hk : c * (n + 1) ≤ k) : wt t θ n k = 0 := by
  unfold wt
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  have := mfl_le t c hc n i
  rw [if_neg (by omega), mul_zero]

lemma abs_wt_le {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (n k : ℕ) :
    |wt t θ n k| ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i, |θ i| := by
  unfold wt
  rw [abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  split_ifs <;> simp

lemma sum_range_ite_lt (f : ℕ → ℝ) {m N : ℕ} (h : m ≤ N) :
    ∑ k ∈ Finset.range N, (if k < m then f k else 0) = ∑ k ∈ Finset.range m, f k := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  rw [Finset.sum_eq_zero (s := Finset.Ico m N), add_zero]
  · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)
  · intro k hk
    rw [if_neg]
    simp only [Finset.mem_Ico] at hk
    omega

lemma sum_wt_mul {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (c : ℕ) (hc : ∀ i, (t i : ℝ) ≤ c)
    (D : ℕ → ℝ) (n N : ℕ) (hN : c * (n + 1) ≤ N) :
    ∑ k ∈ Finset.range N, wt t θ n k * D k =
      ∑ i, θ i * ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (mfl t n i), D k) := by
  have : ∀ k, wt t θ n k * D k = ∑ i, (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * θ i *
      (if k < mfl t n i then D k else 0) := by
    intro k
    simp only [wt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sum_range_ite_lt _ ((mfl_le t c hc n i).trans hN)]
  ring

lemma mfl_min {q : ℕ} (t : Fin q → ℝ≥0) (n : ℕ) (i j : Fin q) :
    min (mfl t n i) (mfl t n j) = ⌊((n + 1 : ℕ) : ℝ) * min (t i : ℝ) (t j)⌋₊ := by
  unfold mfl
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact (Monotone.map_min Nat.floor_mono).symm

lemma sum_wt_sq {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (c : ℕ) (hc : ∀ i, (t i : ℝ) ≤ c)
    (D : ℕ → ℝ) (n N : ℕ) (hN : c * (n + 1) ≤ N) :
    ∑ k ∈ Finset.range N, (wt t θ n k * D k) ^ 2 =
      ∑ i, ∑ j, θ i * θ j * ((((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * min (t i : ℝ) (t j)⌋₊, D k ^ 2) := by
  have hsq : ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have : ∀ k, (wt t θ n k * D k) ^ 2 = ∑ i, ∑ j, θ i * θ j * ((((n + 1 : ℕ) : ℝ))⁻¹ *
      (if k < min (mfl t n i) (mfl t n j) then D k ^ 2 else 0)) := by
    intro k
    simp only [wt]
    rw [mul_pow, mul_pow, hsq, sq (∑ i, _), Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : k < mfl t n i <;> by_cases hj : k < mfl t n j <;> simp [hi, hj] <;> ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_ite_lt _ ((min_le_left _ _).trans ((mfl_le t c hc n i).trans hN)), mfl_min]


lemma integral_iSup_le [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ) (hDm : ∀ k, Measurable (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ) (c : ℕ) (hc : ∀ i, (t i : ℝ) ≤ c)
    (n N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∫ ω, ⨆ k : Fin N, |wt t θ n k.val * D k.val ω| ∂P ≤
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (∑ i, |θ i|) *
        (a + ((c * (n + 1) : ℕ) : ℝ) * ∫ ω, max (|D 0 ω| - a) 0 ∂P) := by
  set K : ℝ := (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (∑ i, |θ i|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hint : ∀ j, Integrable (fun ω => max (|D j ω| - a) 0) P := by
    intro j
    refine Integrable.mono' ((hL2 j).integrable one_le_two).abs ?_ ?_
    · exact (((hDm j).abs.sub_const a).max measurable_const).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (abs_nonneg _)
  set G : Ω → ℝ := fun ω => K * (a + ∑ j ∈ Finset.range (c * (n + 1)), max (|D j ω| - a) 0)
    with hG
  have hGint : Integrable G P :=
    ((integrable_const a).add (integrable_finsetSum _ fun j _ => hint j)).const_mul K
  have hpt : ∀ ω, ⨆ k : Fin N, |wt t θ n k.val * D k.val ω| ≤ G ω := by
    intro ω
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (c * (n + 1)), max (|D j ω| - a) 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ _
    refine Real.iSup_le (fun k => ?_) (by positivity)
    by_cases hk : c * (n + 1) ≤ k.val
    · rw [wt_eq_zero t θ c hc n k.val hk, zero_mul, abs_zero]
      positivity
    · rw [abs_mul]
      refine mul_le_mul (abs_wt_le t θ n k.val) ?_ (abs_nonneg _) hK0
      have h1 : max (|D k.val ω| - a) 0 ≤ ∑ j ∈ Finset.range (c * (n + 1)), max (|D j ω| - a) 0 :=
        Finset.single_le_sum (f := fun j => max (|D j ω| - a) 0)
          (fun j _ => le_max_right _ _) (Finset.mem_range.2 (by omega))
      have h2 := le_max_left (|D k.val ω| - a) 0
      linarith
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hGint
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  · exact Real.iSup_nonneg fun k => abs_nonneg _
  · rw [hG, integral_const_mul, integral_add (integrable_const a)
      (integrable_finsetSum _ fun j _ => hint j), integral_finsetSum _ fun j _ => hint j]
    have : ∀ j, ∫ ω, max (|D j ω| - a) 0 ∂P = ∫ ω, max (|D 0 ω| - a) 0 ∂P := by
      intro j
      have hmeas : Measurable (fun x : ℝ => max (|x| - a) 0) := by fun_prop
      exact ((hident j).comp hmeas).integral_eq
    simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
      probReal_univ, one_smul]

lemma tendsto_trunc [IsFiniteMeasure P] (X : Ω → ℝ) (hXm : Measurable X) (hX : MemLp X 2 P)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ∫ ω, Real.sqrt ((n + 1 : ℕ) : ℝ) *
      max (|X ω| - δ * Real.sqrt ((n + 1 : ℕ) : ℝ)) 0 ∂P) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n : ℕ => δ * Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hx).const_mul_atTop hδ
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) ω => Real.sqrt ((n + 1 : ℕ) : ℝ) *
      max (|X ω| - δ * Real.sqrt ((n + 1 : ℕ) : ℝ)) 0)
    (f := fun _ => 0) (fun ω => X ω ^ 2 / δ) (fun n => by
      exact (measurable_const.mul ((hXm.abs.sub_const _).max measurable_const)).aestronglyMeasurable)
    (hX.integrable_sq.div_const δ) (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · simpa using this
  · set r := Real.sqrt ((n + 1 : ℕ) : ℝ) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 (le_max_right _ _))]
    rcases le_or_gt (|X ω|) (δ * r) with h | h
    · rw [max_eq_right (by linarith), mul_zero]
      positivity
    · rw [max_eq_left (by linarith)]
      have hrle : r ≤ |X ω| / δ := by rw [le_div_iff₀ hδ]; linarith
      calc r * (|X ω| - δ * r) ≤ r * |X ω| :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le hr0]) hr0
        _ ≤ |X ω| / δ * |X ω| := mul_le_mul_of_nonneg_right hrle (abs_nonneg _)
        _ = X ω ^ 2 / δ := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_ge_atTop (|X ω|)] with n hn
    rw [max_eq_right (by linarith), mul_zero]


lemma scalar_clt [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ)
    (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) (hcent : ∫ ω, D 0 ω ∂P = 0)
    (s : ℝ)
    (hqv : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k ω ^ 2) atTop (fun _ => s))
    {q : ℕ} (t : Fin q → ℝ≥0) (θ : Fin q → ℝ)
    (hσ : 0 ≤ ∑ i, ∑ j, θ i * θ j * (min (t i : ℝ) (t j) * s)) :
    Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((((∑ i, θ i * ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (mfl t n i), D k ω)) : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp (-(((∑ i, ∑ j, θ i * θ j * (min (t i : ℝ) (t j) * s) : ℝ) : ℂ) / 2)))) := by
  set σ2 : ℝ := ∑ i, ∑ j, θ i * θ j * (min (t i : ℝ) (t j) * s) with hσ2
  set σ : ℝ := Real.sqrt σ2 with hσdef
  have hDm : ∀ k, Measurable (D k) := fun k => (hadapt k).mono (ℱ.le k) le_rfl
  -- the constant `c`
  set c : ℕ := ⌈∑ i, (t i : ℝ)⌉₊ + 1 with hcdef
  have hc : ∀ i, (t i : ℝ) ≤ c := by
    intro i
    have h1 : (t i : ℝ) ≤ ∑ i, (t i : ℝ) :=
      Finset.single_le_sum (f := fun i => (t i : ℝ)) (fun j _ => NNReal.coe_nonneg _)
        (Finset.mem_univ i)
    have h2 := Nat.le_ceil (∑ i, (t i : ℝ))
    rw [hcdef]; push_cast; linarith
  have hc1 : 1 ≤ c := by omega
  set g : ℕ → ℕ := fun N => N / c - 1 with hgdef
  have hgN : ∀ N, c ≤ N → c * (g N + 1) ≤ N := by
    intro N hN
    have : 1 ≤ N / c := (Nat.one_le_div_iff (by omega)).2 hN
    simp only [hgdef, Nat.sub_add_cancel this]
    exact Nat.mul_div_le N c
  have hgc : ∀ n, g (c * (n + 1)) = n := by
    intro n
    simp only [hgdef, Nat.mul_div_cancel_left _ (show 0 < c by omega)]
    omega
  have hg_top : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨c * (b + 1), fun N hN => ?_⟩
    have : b + 1 ≤ N / c := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [hN])
    simp only [hgdef]
    omega
  have hNt : Tendsto (fun n : ℕ => c * (n + 1)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by omega : 0 < c)).comp (tendsto_add_atTop_nat 1)
  -- the array
  set R : ℕ → ℕ → Ω → ℝ := fun N k ω => wt t θ (g N) k * D k ω with hRdef
  have hRm : ∀ N k, Measurable (R N k) := fun N k => (hDm k).const_mul _
  have hRad : ∀ N k, Measurable[ℱ k] (R N k) := fun N k => (hadapt k).const_mul _
  have hRint : ∀ N k, Integrable (R N k) P :=
    fun N k => ((hL2 k).integrable one_le_two).const_mul _
  have hRmds : ∀ N k, P[R N (k + 1) | ℱ k] =ᵐ[P] 0 := by
    intro N k
    have : R N (k + 1) = (wt t θ (g N) (k + 1)) • D (k + 1) := by
      funext ω; simp [hRdef, smul_eq_mul]
    rw [this]
    filter_upwards [condExp_smul (μ := P) (wt t θ (g N) (k + 1)) (D (k + 1)) (ℱ k), hmds k]
      with ω h1 h2
    rw [h1]
    simp [h2]
  have hRcent : ∀ N, ∫ ω, R N 0 ω ∂P = 0 := by
    intro N
    simp only [hRdef]
    rw [integral_const_mul, hcent, mul_zero]
  have hvar : TendstoInMeasure P
      (fun (N : ℕ) ω => ∑ k ∈ Finset.range N, R N k ω ^ 2) atTop (fun _ => σ ^ 2) := by
    have base : TendstoInMeasure P (fun (n : ℕ) ω => ∑ i, ∑ j, θ i * θ j *
        ((((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * min (t i : ℝ) (t j)⌋₊, D k ω ^ 2))
        atTop (fun _ => σ2) :=
      tim_sum _ _ _ (fun i _ => tim_sum _ _ _ (fun j _ => tim_mul_det tendsto_const_nhds
        (qv_scaled D s hqv _ (le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))))
    rw [hσdef, Real.sq_sqrt hσ]
    refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl (base.comp hg_top)
    filter_upwards [eventually_ge_atTop c] with N hN
    refine Eventually.of_forall fun ω => ?_
    simp only [Function.comp, hRdef]
    exact (sum_wt_sq t θ c hc (fun k => D k ω) (g N) N (hgN N hN)).symm
  have hneg : Tendsto (fun N : ℕ => ∫ ω, ⨆ k : Fin N, |R N k.val ω| ∂P) atTop (𝓝 0) := by
    set Θ : ℝ := ∑ i, |θ i| with hΘ
    have hΘ0 : 0 ≤ Θ := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [tendsto_order]
    constructor
    · intro b hb
      refine Eventually.of_forall fun N => lt_of_lt_of_le hb ?_
      exact integral_nonneg fun ω => Real.iSup_nonneg fun k => abs_nonneg _
    · intro b hb
      set δ : ℝ := b / (2 * (Θ + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      set B : ℕ → ℝ := fun n => Θ * δ + Θ * c * ∫ ω, Real.sqrt ((n + 1 : ℕ) : ℝ) *
        max (|D 0 ω| - δ * Real.sqrt ((n + 1 : ℕ) : ℝ)) 0 ∂P with hB
      have hBt : Tendsto B atTop (𝓝 (Θ * δ)) := by
        have := (tendsto_trunc (D 0) (hDm 0) (hL2 0) δ hδ0).const_mul (Θ * c)
        simpa [hB] using tendsto_const_nhds.add this
      have hlt : Θ * δ < b := by
        rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      have hev := hg_top.eventually (hBt.eventually_lt_const hlt)
      filter_upwards [hev] with N hN
      refine lt_of_le_of_lt ?_ hN
      set n := g N
      have hsq : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      refine (integral_iSup_le D hDm hL2 hident t θ c hc n N
        (δ * Real.sqrt ((n + 1 : ℕ) : ℝ)) (by positivity)).trans (le_of_eq ?_)
      simp only [hB]
      rw [integral_const_mul]
      have hcast : ((c * (n + 1) : ℕ) : ℝ) =
          c * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      rw [hcast]
      field_simp
      exact hΘ.symm
  have hclt := Martingale.clt_of_mds_array P ℱ R hRm hRad hRint hRmds hRcent σ
    (Real.sqrt_nonneg _) hneg hvar
  have hT := hclt.tendsto.comp hNt
  have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hT) 1
  simp only [Function.comp, ProbabilityMeasure.coe_mk] at hcf
  have hL : charFun ((gaussianReal 0 (σ ^ 2).toNNReal).map id) 1 =
      Complex.exp (-((σ2 : ℂ) / 2)) := by
    rw [Measure.map_id, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), hσdef,
      Real.sq_sqrt hσ]
    congr 1
    push_cast
    ring
  rw [hL] at hcf
  refine hcf.congr fun n => ?_
  rw [charFun_apply_real, integral_map (hclt.forall_aemeasurable _)
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [hRdef, hgc]
  rw [sum_wt_mul t θ c hc (fun k => D k ω) n _ le_rfl]
  simp

end EthierKurtz.SMI.MdsFidiCltAux

open EthierKurtz.SMI.MdsFidiCltAux in
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) (hcent : ∫ ω, D 0 ω ∂P = 0)
    (s : ℝ) (hs : 0 ≤ s)
    (hqv : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k ω ^ 2) atTop (fun _ => s))
    (q : ℕ) (t : Fin q → ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k ω))
      atTop id (fun _ => P) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) (Matrix.of fun i j : Fin q => s * min (t i : ℝ) (t j))) := by
  classical
  have hSpsd : (Matrix.of fun i j : Fin q => s * min (t i : ℝ) (t j)).PosSemidef := by
    have h := posSemidef_matrix_measure_inter (μ := (volume : Measure ℝ))
      (s := fun i : Fin q => Set.Icc (0:ℝ) (t i)) (fun _ => measurableSet_Icc)
      (fun _ => by simp [Real.volume_Icc])
    have : (Matrix.of fun i j : Fin q => s * min (t i : ℝ) (t j)) = s • Matrix.of fun i j : Fin q =>
        volume.real (Set.Icc (0:ℝ) (t i) ∩ Set.Icc 0 (t j)) := by
      ext i j
      simp [Set.Icc_inter_Icc]
    rw [this]
    exact h.smul hs
  have hDm : ∀ k, Measurable (D k) := fun k => (hadapt k).mono (ℱ.le k) le_rfl
  have hVm : ∀ n : ℕ, Measurable (fun ω => WithLp.toLp 2 (fun i : Fin q =>
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k ω)) := by
    intro n
    fun_prop
  refine ⟨fun n => (hVm n).aemeasurable, aemeasurable_id, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
  rw [charFun_multivariateGaussian hSpsd]
  have hquad : θ.ofLp ⬝ᵥ (Matrix.of fun i j : Fin q => s * min (t i : ℝ) (t j)).mulVec θ.ofLp =
      ∑ i, ∑ j, θ.ofLp i * θ.ofLp j * (min (t i : ℝ) (t j) * s) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hσ : 0 ≤ ∑ i, ∑ j, θ.ofLp i * θ.ofLp j * (min (t i : ℝ) (t j) * s) := by
    rw [← hquad]
    simpa using hSpsd.dotProduct_mulVec_nonneg θ.ofLp
  have key := scalar_clt ℱ D hadapt hL2 hident hmds hcent s hqv t θ.ofLp hσ
  rw [hquad, inner_zero_right]
  convert key using 2 with n
  · rw [charFun_apply, integral_map (hVm n).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin q) =>
        Complex.exp (((inner ℝ x θ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [PiLp.inner_apply, mfl]
    congr 3
  · rw [Complex.ofReal_zero, zero_mul, zero_sub]
