-- Prove2me | solution 1 for PolyakJuditsky.Averaging.martingale_clt_conditional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:27:56.291636+00:00
-- url     : https://prove2.me/submissions/509fc978-b68e-4d27-84fe-3335165efda2

import Mathlib
import Theorems.hex_e7.hex_14.Thm_Martingale_clt_of_mds_array
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F7
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
theorem tim_iff (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :
    TendstoInMeasure P f atTop g ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P.real {x | ε ≤ |f n x - g x|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  simp only [Real.dist_eq]
theorem tim_add (f g : ℕ → Ω → ℝ) (c : ℝ) (hf : TendstoInMeasure P f atTop (fun _ => 0))
    (hg : TendstoInMeasure P g atTop (fun _ => c)) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun _ => c) := by
  rw [tim_iff] at *
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  refine squeeze_zero (g := fun n => P.real {x | ε / 2 ≤ |f n x - 0|} + P.real {x | ε / 2 ≤ |g n x - c|})
    (fun n => measureReal_nonneg) (fun n => ?_) (by have := h1.add h2; rwa [zero_add] at this)
  calc P.real {x | ε ≤ |f n x + g n x - c|}
      ≤ P.real ({x | ε / 2 ≤ |f n x - 0|} ∪ {x | ε / 2 ≤ |g n x - c|}) := by
        refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
        simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
        by_contra h
        push Not at h
        have := abs_add_le (f n x - 0) (g n x - c)
        have e : f n x - 0 + (g n x - c) = f n x + g n x - c := by ring
        rw [e] at this
        linarith
    _ ≤ _ := measureReal_union_le _ _
theorem tim_dom (f g : ℕ → Ω → ℝ) (hfg : ∀ n, ∀ᵐ ω ∂P, |f n ω| ≤ g n ω)
    (hg : TendstoInMeasure P g atTop (fun _ => 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tim_iff] at *
  intro ε hε
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) (hg ε hε)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hfg n] with ω hω hx
  simp only [Set.mem_setOf_eq, sub_zero] at hx ⊢
  calc ε ≤ |f n ω| := hx
    _ ≤ g n ω := hω
    _ ≤ |g n ω| := le_abs_self _
theorem integral_tendsto_of_tim (L : ℕ → Ω → ℝ) (B : ℝ) (hL0 : ∀ n, 0 ≤ᵐ[P] L n)
    (hLB : ∀ n, ∀ᵐ ω ∂P, L n ω ≤ B) (hLm : ∀ n, Measurable (L n))
    (h : TendstoInMeasure P L atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, L n ω ∂P) atTop (𝓝 0) := by
  rw [tim_iff] at h
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hB : 0 ≤ B := by
    obtain ⟨ω, h1, h2⟩ := ((hL0 0).and (hLB 0)).exists
    exact le_trans h1 h2
  have h1 := h (δ / 2) (by positivity)
  rw [Metric.tendsto_atTop] at h1
  obtain ⟨N, hN⟩ := h1 (δ / (2 * (B + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hp := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hp
  set s := {x | δ / 2 ≤ |L n x - 0|}
  have hLi : Integrable (L n) P := by
    refine Integrable.mono' (integrable_const B) (hLm n).aestronglyMeasurable ?_
    filter_upwards [hL0 n, hLB n] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hpt : ∀ᵐ ω ∂P, L n ω ≤ δ / 2 + B * s.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hL0 n, hLB n] with ω h0 h1
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]; simp; linarith
    · rw [Set.indicator_of_notMem hω]
      simp only [s, Set.mem_setOf_eq, sub_zero, not_le] at hω
      rw [abs_lt] at hω; simp; linarith
  have hsm : MeasurableSet s := measurableSet_le measurable_const (((hLm n).sub measurable_const).abs)
  have hint : ∫ ω, L n ω ∂P ≤ δ / 2 + B * P.real s := by
    calc ∫ ω, L n ω ∂P ≤ ∫ ω, (δ / 2 + B * s.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
          refine integral_mono_ae hLi ?_ hpt
          exact (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hsm).const_mul B)
      _ = δ / 2 + B * P.real s := by
          rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hsm).const_mul B), integral_const_mul,
            integral_indicator hsm]
          simp
  have hnn : 0 ≤ ∫ ω, L n ω ∂P := integral_nonneg_of_ae (hL0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have : B * P.real s ≤ B * (δ / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hp.le hB
  have h3 : B * (δ / (2 * (B + 1))) < δ / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith
noncomputable def cv (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  P[fun ω' => d (j + 1) ω' ^ 2 | ℱ j]
noncomputable def cvp (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  max (cv P ℱ d j ω) 0
noncomputable def Ind (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ) (n k : ℕ)
    (ω : Ω) : ℝ :=
  if (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), cvp P ℱ d j ω ≤ B then 1 else 0
noncomputable def DD (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ) (n k : ℕ)
    (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * d (k + 1) ω * Ind P ℱ d B n k ω
def sF (ℱ : Filtration ℕ m0) : Filtration ℕ m0 where
  seq k := ℱ (k + 1)
  mono' i j h := ℱ.mono (by omega)
  le' k := ℱ.le (k + 1)
section Setup
variable (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ)
theorem cv_sm (j : ℕ) : StronglyMeasurable[ℱ j] (cv P ℱ d j) := stronglyMeasurable_condExp
theorem cvp_meas (j : ℕ) : Measurable[ℱ j] (cvp P ℱ d j) :=
  (cv_sm (P := P) ℱ d j).measurable.max measurable_const
theorem Ind_meas (n k : ℕ) : Measurable[ℱ k] (Ind P ℱ d B n k) := by
  have hs : Measurable[ℱ k] (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), cvp P ℱ d j ω) := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ (fun j hj => ?_)
    have hj' : j ≤ k := by simp at hj; omega
    exact (cvp_meas (P := P) ℱ d j).mono (ℱ.mono hj') le_rfl
  exact Measurable.ite (measurableSet_le hs measurable_const) measurable_const measurable_const
theorem Ind_nonneg (n k : ℕ) (ω : Ω) : 0 ≤ Ind P ℱ d B n k ω := by
  unfold Ind; split_ifs <;> norm_num
theorem Ind_le_one (n k : ℕ) (ω : Ω) : Ind P ℱ d B n k ω ≤ 1 := by
  unfold Ind; split_ifs <;> norm_num
theorem Ind_sq (n k : ℕ) (ω : Ω) : Ind P ℱ d B n k ω * Ind P ℱ d B n k ω = Ind P ℱ d B n k ω := by
  unfold Ind; split_ifs <;> norm_num
theorem DD_meas (hadapt : Adapted ℱ d) (n k : ℕ) : Measurable[ℱ (k + 1)] (DD P ℱ d B n k) := by
  have h1 : Measurable[ℱ (k + 1)] (d (k + 1)) := hadapt (k + 1)
  have h2 : Measurable[ℱ (k + 1)] (Ind P ℱ d B n k) :=
    (Ind_meas (P := P) ℱ d B n k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
  exact (h1.const_mul _).mul h2
theorem DD_meas0 (hadapt : Adapted ℱ d) (n k : ℕ) : Measurable (DD P ℱ d B n k) :=
  (DD_meas (P := P) ℱ d B hadapt n k).mono (ℱ.le _) le_rfl
theorem DD_abs_le (n k : ℕ) (ω : Ω) : |DD P ℱ d B n k ω| ≤ (Real.sqrt n)⁻¹ * |d (k + 1) ω| := by
  unfold DD
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt n)⁻¹),
    abs_of_nonneg (Ind_nonneg ℱ d B n k ω)]
  have := Ind_le_one (P := P) ℱ d B n k ω
  have h0 : 0 ≤ (Real.sqrt n)⁻¹ * |d (k + 1) ω| := by positivity
  nlinarith
theorem DD_memLp (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P) (n k : ℕ) :
    MemLp (DD P ℱ d B n k) 2 P := by
  refine MemLp.of_le (((hL2 (k + 1)).norm).const_mul (Real.sqrt n)⁻¹)
    (DD_meas0 ℱ d B hadapt n k).aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt n)⁻¹)]
  exact DD_abs_le ℱ d B n k ω
theorem sqrt_inv_sq (n : ℕ) : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
theorem DD_sq (n k : ℕ) :
    (fun ω => DD P ℱ d B n k ω ^ 2) =
      (fun ω => (n : ℝ)⁻¹ * Ind P ℱ d B n k ω) * (fun ω => d (k + 1) ω ^ 2) := by
  funext ω
  simp only [DD, Pi.mul_apply]
  have h := Ind_sq (P := P) ℱ d B n k ω
  calc ((Real.sqrt n)⁻¹ * d (k + 1) ω * Ind P ℱ d B n k ω) ^ 2
      = (Real.sqrt n)⁻¹ ^ 2 * (Ind P ℱ d B n k ω * Ind P ℱ d B n k ω) * d (k + 1) ω ^ 2 := by ring
    _ = _ := by rw [h, sqrt_inv_sq]
theorem condExp_DD_sq (hL2 : ∀ j, MemLp (d j) 2 P) (n k : ℕ) :
    P[fun ω => DD P ℱ d B n k ω ^ 2 | ℱ k] =ᵐ[P]
      fun ω => (n : ℝ)⁻¹ * Ind P ℱ d B n k ω * cv P ℱ d k ω := by
  rw [DD_sq]
  have hf : StronglyMeasurable[ℱ k] (fun ω => (n : ℝ)⁻¹ * Ind P ℱ d B n k ω) :=
    ((Ind_meas (P := P) ℱ d B n k).const_mul _).stronglyMeasurable
  have hg : Integrable (fun ω => d (k + 1) ω ^ 2) P := (hL2 (k + 1)).integrable_sq
  have hfg : Integrable ((fun ω => (n : ℝ)⁻¹ * Ind P ℱ d B n k ω) * (fun ω => d (k + 1) ω ^ 2)) P := by
    refine (hg.const_mul (n : ℝ)⁻¹).mono ?_ (ae_of_all _ (fun ω => ?_))
    · exact (hf.mono (ℱ.le k)).aestronglyMeasurable.mul hg.1
    · simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (Ind_nonneg ℱ d B n k ω), abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ d (k + 1) ω ^ 2)]
      have := Ind_le_one (P := P) ℱ d B n k ω
      have h0 : 0 ≤ (n:ℝ)⁻¹ * d (k + 1) ω ^ 2 := by positivity
      nlinarith
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg] with ω hω
  rw [hω]; rfl
theorem DD_mds (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
    (hmds : ∀ j, P[d (j + 1) | ℱ j] =ᵐ[P] 0) (n k : ℕ) :
    P[DD P ℱ d B n (k + 1) | sF ℱ k] =ᵐ[P] 0 := by
  have he : DD P ℱ d B n (k + 1) =
      (fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n (k + 1) ω) * d (k + 1 + 1) := by
    funext ω; simp only [DD, Pi.mul_apply]; ring
  rw [he]
  have hf : StronglyMeasurable[sF ℱ k] (fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n (k + 1) ω) :=
    ((Ind_meas (P := P) ℱ d B n (k + 1)).const_mul _).stronglyMeasurable
  have hg : Integrable (d (k + 1 + 1)) P := (hL2 _).integrable one_le_two
  have hfg : Integrable ((fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n (k + 1) ω) * d (k + 1 + 1)) P := by
    have := (DD_memLp (P := P) ℱ d B hadapt hL2 n (k + 1)).integrable one_le_two
    rwa [he] at this
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg, hmds (k + 1)] with ω h1 h2
  rw [h1, Pi.mul_apply]
  change _ * P[d (k + 1 + 1) | ℱ (k + 1)] ω = 0
  rw [h2]; simp
theorem DD_cent (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
    (hmds : ∀ j, P[d (j + 1) | ℱ j] =ᵐ[P] 0) (n : ℕ) : ∫ ω, DD P ℱ d B n 0 ω ∂P = 0 := by
  have he : DD P ℱ d B n 0 = (fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n 0 ω) * d (0 + 1) := by
    funext ω; simp only [DD, Pi.mul_apply]; ring
  have hf : StronglyMeasurable[ℱ 0] (fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n 0 ω) :=
    ((Ind_meas (P := P) ℱ d B n 0).const_mul _).stronglyMeasurable
  have hg : Integrable (d (0 + 1)) P := (hL2 _).integrable one_le_two
  have hfg : Integrable ((fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n 0 ω) * d (0 + 1)) P := by
    have := (DD_memLp (P := P) ℱ d B hadapt hL2 n 0).integrable one_le_two
    rwa [he] at this
  rw [← integral_condExp (ℱ.le 0), he]
  have h3 : P[(fun ω => (Real.sqrt n)⁻¹ * Ind P ℱ d B n 0 ω) * d (0 + 1) | ℱ 0] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg, hmds 0] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]; simp
  rw [integral_congr_ae h3]; simp
theorem cv_nonneg (j : ℕ) : 0 ≤ᵐ[P] cv P ℱ d j :=
  condExp_nonneg (ae_of_all _ (fun ω => by positivity))
theorem cvp_ae (j : ℕ) : cvp P ℱ d j =ᵐ[P] cv P ℱ d j := by
  filter_upwards [cv_nonneg (P := P) ℱ d j] with ω h
  exact max_eq_left h
theorem Qbound (hB : 0 ≤ B) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range n, (n : ℝ)⁻¹ * Ind P ℱ d B n k ω * cvp P ℱ d k ω ≤ B := by
  suffices h : ∀ m, ∑ k ∈ Finset.range m, (n : ℝ)⁻¹ * Ind P ℱ d B n k ω * cvp P ℱ d k ω ≤ B from h n
  intro m
  induction m with
  | zero => simpa using hB
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hI : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), cvp P ℱ d j ω ≤ B
    · calc _ ≤ ∑ k ∈ Finset.range (m + 1), (n : ℝ)⁻¹ * cvp P ℱ d k ω := by
            rw [← Finset.sum_range_succ (fun k => (n : ℝ)⁻¹ * Ind P ℱ d B n k ω * cvp P ℱ d k ω)]
            refine Finset.sum_le_sum (fun k _ => ?_)
            have h1 := Ind_le_one (P := P) ℱ d B n k ω
            have h2 : 0 ≤ (n : ℝ)⁻¹ * cvp P ℱ d k ω := mul_nonneg (by positivity) (le_max_right _ _)
            nlinarith
        _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), cvp P ℱ d j ω := by rw [Finset.mul_sum]
        _ ≤ B := hI
    · have : Ind P ℱ d B n m ω = 0 := by unfold Ind; rw [if_neg hI]
      rw [this]; simpa using ih
theorem allInd (n : ℕ) (ω : Ω) (h : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω ≤ B)
    (k : ℕ) (hk : k < n) : Ind P ℱ d B n k ω = 1 := by
  unfold Ind
  rw [if_pos]
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun j _ _ => le_max_right _ _)
end Setup
noncomputable def Zt (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B ε : ℝ) (n k : ℕ) :
    Ω → ℝ :=
  Set.indicator {ω | ε < |DD P ℱ d B n k ω|} (fun ω => DD P ℱ d B n k ω ^ 2)
noncomputable def LL (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B ε : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, P[Zt P ℱ d B ε n k | ℱ k] ω
noncomputable def QQ (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, P[fun ω => DD P ℱ d B n k ω ^ 2 | ℱ k] ω
section Zpart
variable (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ)
  (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
include hadapt hL2
theorem DDsq_int (n k : ℕ) : Integrable (fun ω => DD P ℱ d B n k ω ^ 2) P :=
  (DD_memLp ℱ d B hadapt hL2 n k).integrable_sq
theorem Zt_meas (ε : ℝ) (n k : ℕ) : Measurable (Zt P ℱ d B ε n k) := by
  have h := DD_meas0 (P := P) ℱ d B hadapt n k
  exact (h.pow_const 2).indicator (measurableSet_lt measurable_const h.abs)
omit hadapt hL2 in
theorem Zt_nonneg (ε : ℝ) (n k : ℕ) (ω : Ω) : 0 ≤ Zt P ℱ d B ε n k ω :=
  Set.indicator_nonneg (fun _ _ => by positivity) _
omit hadapt hL2 in
theorem Zt_le_sq (ε : ℝ) (n k : ℕ) (ω : Ω) : Zt P ℱ d B ε n k ω ≤ DD P ℱ d B n k ω ^ 2 :=
  Set.indicator_le_self' (fun _ _ => by positivity) _
theorem Zt_int (ε : ℝ) (n k : ℕ) : Integrable (Zt P ℱ d B ε n k) P := by
  refine (DDsq_int ℱ d B hadapt hL2 n k).mono (Zt_meas ℱ d B hadapt hL2 ε n k).aestronglyMeasurable
    (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Zt_nonneg ℱ d B ε n k ω),
    abs_of_nonneg (by positivity)]
  exact Zt_le_sq ℱ d B ε n k ω
omit hadapt hL2 in
theorem Zt_le_lind (ε : ℝ) (hε : 0 < ε) (n k : ℕ) (ω : Ω) :
    Zt P ℱ d B ε n k ω ≤ ((n : ℝ)⁻¹ • Set.indicator {ω' | ε * Real.sqrt n < |d (k + 1) ω'|}
      (fun ω' => d (k + 1) ω' ^ 2)) ω := by
  unfold Zt
  by_cases h : ε < |DD P ℱ d B n k ω|
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | ε < |DD P ℱ d B n k ω'|} from h)]
    have hI : Ind P ℱ d B n k ω = 1 := by
      rcases (show Ind P ℱ d B n k ω = 0 ∨ Ind P ℱ d B n k ω = 1 by unfold Ind; split_ifs <;> simp)
        with h0 | h1
      · exfalso; simp [DD, h0] at h; linarith
      · exact h1
    have hn : (0 : ℝ) < Real.sqrt n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exfalso; subst hn; simp [DD] at h; linarith
      · exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hDD : DD P ℱ d B n k ω = (Real.sqrt n)⁻¹ * d (k + 1) ω := by simp [DD, hI]
    have hmem : ε * Real.sqrt n < |d (k + 1) ω| := by
      rw [hDD, abs_mul, abs_of_pos (inv_pos.2 hn)] at h
      rw [inv_mul_eq_div, lt_div_iff₀ hn] at h
      exact h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Set.indicator_of_mem (show ω ∈ {ω' | ε * Real.sqrt n < |d (k + 1) ω'|} from hmem), hDD,
      mul_pow, sqrt_inv_sq]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ε < |DD P ℱ d B n k ω'|} from h)]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
theorem LL_nonneg (ε : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ LL P ℱ d B ε n ω := by
  have h := ae_all_iff.2 (fun k => condExp_nonneg (m := ℱ k) (μ := P) (f := Zt P ℱ d B ε n k)
    (ae_of_all P (fun ω => Zt_nonneg (P := P) ℱ d B ε n k ω)))
  filter_upwards [h] with ω hω
  exact Finset.sum_nonneg (fun k _ => hω k)
theorem LL_le_QQ (ε : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, LL P ℱ d B ε n ω ≤ QQ P ℱ d B n ω := by
  have h := ae_all_iff.2 (fun k => condExp_mono (m := ℱ k) (μ := P) (Zt_int ℱ d B hadapt hL2 ε n k)
    (DDsq_int ℱ d B hadapt hL2 n k) (ae_of_all P (fun ω => Zt_le_sq (P := P) ℱ d B ε n k ω)))
  filter_upwards [h] with ω hω
  exact Finset.sum_le_sum (fun k _ => hω k)
theorem QQ_le_B (hB : 0 ≤ B) (n : ℕ) : ∀ᵐ ω ∂P, QQ P ℱ d B n ω ≤ B := by
  have h := ae_all_iff.2 (fun k => condExp_DD_sq (P := P) ℱ d B hL2 n k)
  have h2 := ae_all_iff.2 (fun k => cvp_ae (P := P) ℱ d k)
  filter_upwards [h, h2] with ω hω hω2
  refine le_trans (le_of_eq ?_) (Qbound (P := P) ℱ d B hB n ω)
  unfold QQ
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hω k, hω2 k]
theorem QQ_nonneg (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ QQ P ℱ d B n ω := by
  have h := ae_all_iff.2 (fun k => condExp_nonneg (m := ℱ k) (μ := P)
    (f := fun ω => DD P ℱ d B n k ω ^ 2)
    (ae_of_all P (fun ω => (by positivity : (0:ℝ) ≤ DD P ℱ d B n k ω ^ 2))))
  filter_upwards [h] with ω hω
  exact Finset.sum_nonneg (fun k _ => hω k)
theorem LL_le_lind (ε : ℝ) (hε : 0 < ε) (n : ℕ) : ∀ᵐ ω ∂P, LL P ℱ d B ε n ω ≤
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω := by
  have hind : ∀ k, Integrable (Set.indicator {ω' | ε * Real.sqrt n < |d (k + 1) ω'|}
      (fun ω' => d (k + 1) ω' ^ 2)) P := fun k =>
    ((hL2 (k + 1)).integrable_sq).indicator
      (measurableSet_lt measurable_const (((hadapt (k + 1)).mono (ℱ.le _) le_rfl).abs))
  have h := ae_all_iff.2 (fun k => condExp_mono (m := ℱ k) (μ := P) (Zt_int ℱ d B hadapt hL2 ε n k)
    ((hind k).smul (n : ℝ)⁻¹) (ae_of_all P (fun ω => Zt_le_lind (P := P) ℱ d B ε hε n k ω)))
  have h2 := ae_all_iff.2 (fun k => condExp_smul (μ := P) (n : ℝ)⁻¹
    (Set.indicator {ω' | ε * Real.sqrt n < |d (k + 1) ω'|} (fun ω' => d (k + 1) ω' ^ 2)) (ℱ k))
  filter_upwards [h, h2] with ω hω hω2
  unfold LL
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have := hω k
  rw [hω2 k] at this
  simpa using this
theorem LL_meas (ε : ℝ) (n : ℕ) : Measurable (LL P ℱ d B ε n) := by
  unfold LL
  exact Finset.measurable_fun_sum _ (fun k _ => (stronglyMeasurable_condExp.mono (ℱ.le k)).measurable)
theorem LL_tim (hlind : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω)
      atTop (fun _ => 0)) (ε : ℝ) (hε : 0 < ε) :
    TendstoInMeasure P (fun n => LL P ℱ d B ε n) atTop (fun _ => 0) := by
  refine tim_dom _ _ (fun n => ?_) (hlind ε hε)
  filter_upwards [LL_nonneg ℱ d B hadapt hL2 ε n, LL_le_lind ℱ d B hadapt hL2 ε hε n] with ω h1 h2
  rw [abs_of_nonneg h1]; exact h2
theorem LL_int_tendsto (hB : 0 ≤ B) (hlind : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω)
      atTop (fun _ => 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ∫ ω, LL P ℱ d B ε n ω ∂P) atTop (𝓝 0) := by
  refine integral_tendsto_of_tim _ B (fun n => LL_nonneg ℱ d B hadapt hL2 ε n) (fun n => ?_)
    (fun n => LL_meas ℱ d B hadapt hL2 ε n) (LL_tim ℱ d B hadapt hL2 hlind ε hε)
  filter_upwards [LL_le_QQ ℱ d B hadapt hL2 ε n, QQ_le_B ℱ d B hadapt hL2 hB n] with ω h1 h2
  linarith
theorem LL_int (ε : ℝ) (n : ℕ) : Integrable (LL P ℱ d B ε n) P := by
  unfold LL
  exact integrable_finset_sum _ (fun k _ => integrable_condExp)
theorem int_sumZ (ε : ℝ) (n : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω ∂P = ∫ ω, LL P ℱ d B ε n ω ∂P := by
  unfold LL
  rw [integral_finset_sum _ (fun k _ => Zt_int ℱ d B hadapt hL2 ε n k),
    integral_finset_sum _ (fun k _ => integrable_condExp)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_condExp (ℱ.le k)]
theorem hneg_bound (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∫ ω, (⨆ k : Fin n, |DD P ℱ d B n k.val ω|) ∂P ≤ ε + ε⁻¹ * ∫ ω, LL P ℱ d B ε n ω ∂P := by
  have hsumZ_int : Integrable (fun ω => ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω) P :=
    integrable_finset_sum _ (fun k _ => Zt_int ℱ d B hadapt hL2 ε n k)
  have hpt : ∀ ω, (⨆ k : Fin n, |DD P ℱ d B n k.val ω|) ≤
      ε + ε⁻¹ * ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω := by
    intro ω
    have hS : 0 ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω :=
      Finset.sum_nonneg (fun k _ => Zt_nonneg ℱ d B ε n k ω)
    refine Real.iSup_le (fun k => ?_) (by positivity)
    have hk : Zt P ℱ d B ε n k.val ω ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω :=
      Finset.single_le_sum (f := fun k => Zt P ℱ d B ε n k ω)
        (fun j _ => Zt_nonneg ℱ d B ε n j ω) (Finset.mem_range.2 k.isLt)
    have hk2 : |DD P ℱ d B n k.val ω| ≤ ε + ε⁻¹ * Zt P ℱ d B ε n k.val ω := by
      unfold Zt
      by_cases h : ε < |DD P ℱ d B n k.val ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | ε < |DD P ℱ d B n k.val ω'|} from h)]
        have h1 : |DD P ℱ d B n k.val ω| ≤ ε⁻¹ * DD P ℱ d B n k.val ω ^ 2 := by
          rw [← sq_abs (DD P ℱ d B n k.val ω), le_inv_mul_iff₀ hε]
          nlinarith [abs_nonneg (DD P ℱ d B n k.val ω)]
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ε < |DD P ℱ d B n k.val ω'|} from h)]; push Not at h; simp; linarith
    have : ε⁻¹ * Zt P ℱ d B ε n k.val ω ≤ ε⁻¹ * ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    linarith
  have hm : Measurable (fun ω => ⨆ k : Fin n, |DD P ℱ d B n k.val ω|) :=
    Measurable.iSup (fun k => (DD_meas0 ℱ d B hadapt n k.val).abs)
  calc ∫ ω, (⨆ k : Fin n, |DD P ℱ d B n k.val ω|) ∂P
      ≤ ∫ ω, (ε + ε⁻¹ * ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun ω => ?_)) ((integrable_const ε).add
          (hsumZ_int.const_mul _)) (ae_of_all _ hpt)
        exact Real.iSup_nonneg (fun k => abs_nonneg _)
    _ = ε + ε⁻¹ * ∫ ω, LL P ℱ d B ε n ω ∂P := by
        rw [integral_add (integrable_const ε) (hsumZ_int.const_mul _), integral_const_mul,
          int_sumZ ℱ d B hadapt hL2]
        simp
end Zpart
theorem int_sq_sum_mds (ℱ : Filtration ℕ m0) (U : ℕ → Ω → ℝ) (hUm : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hL2 : ∀ k, MemLp (U k) 2 P) (hmds : ∀ k, P[U k | ℱ k] =ᵐ[P] 0) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range n, U k ω) ^ 2 ∂P = ∑ k ∈ Finset.range n, ∫ ω, U k ω ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : MemLp (fun ω => ∑ k ∈ Finset.range n, U k ω) 2 P :=
      memLp_finsetSum _ (fun k _ => hL2 k)
    have hSm : StronglyMeasurable[ℱ n] (fun ω => ∑ k ∈ Finset.range n, U k ω) := by
      refine (Finset.measurable_fun_sum _ (fun k hk => ?_)).stronglyMeasurable
      have : k + 1 ≤ n := by simp at hk; omega
      exact (hUm k).mono (ℱ.mono this) le_rfl
    have hSU : Integrable ((fun ω => ∑ k ∈ Finset.range n, U k ω) * U n) P := hS.integrable_mul (hL2 n)
    have h0 : ∫ ω, (∑ k ∈ Finset.range n, U k ω) * U n ω ∂P = 0 := by
      have h1 := condExp_mul_of_stronglyMeasurable_left hSm hSU ((hL2 n).integrable one_le_two)
      have h2 : P[(fun ω => ∑ k ∈ Finset.range n, U k ω) * U n | ℱ n] =ᵐ[P] 0 := by
        filter_upwards [h1, hmds n] with ω e1 e2
        rw [e1, Pi.mul_apply, e2]; simp
      have h3 := integral_condExp (μ := P) (f := (fun ω => ∑ k ∈ Finset.range n, U k ω) * U n) (ℱ.le n)
      rw [integral_congr_ae h2] at h3
      simp only [Pi.zero_apply, integral_zero] at h3
      exact h3.symm
    have e : (fun ω => (∑ k ∈ Finset.range (n + 1), U k ω) ^ 2) = fun ω =>
        (∑ k ∈ Finset.range n, U k ω) ^ 2 + 2 * ((∑ k ∈ Finset.range n, U k ω) * U n ω) + U n ω ^ 2 := by
      funext ω; rw [Finset.sum_range_succ]; ring
    have i1 : Integrable (fun ω => (∑ k ∈ Finset.range n, U k ω) ^ 2) P := hS.integrable_sq
    have i2 : Integrable (fun ω => 2 * ((∑ k ∈ Finset.range n, U k ω) * U n ω)) P := hSU.const_mul 2
    have i12 : Integrable (fun ω => (∑ k ∈ Finset.range n, U k ω) ^ 2 +
        2 * ((∑ k ∈ Finset.range n, U k ω) * U n ω)) P := i1.add i2
    rw [e, integral_add i12 (hL2 n).integrable_sq, integral_add i1 i2, integral_const_mul, h0, ih,
      Finset.sum_range_succ]
    ring
noncomputable def Yt (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B ε : ℝ) (n k : ℕ) :
    Ω → ℝ :=
  Set.indicator {ω | |DD P ℱ d B n k ω| ≤ ε} (fun ω => DD P ℱ d B n k ω ^ 2)
section Ypart
variable (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ)
  (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
omit [IsProbabilityMeasure P] in
theorem YZ (ε : ℝ) (n k : ℕ) : (fun ω => DD P ℱ d B n k ω ^ 2) =
    Yt P ℱ d B ε n k + Zt P ℱ d B ε n k := by
  funext ω
  simp only [Yt, Zt, Pi.add_apply, Set.indicator_apply, Set.mem_setOf_eq]
  by_cases h : |DD P ℱ d B n k ω| ≤ ε
  · rw [if_pos h, if_neg (not_lt.2 h)]; ring
  · rw [if_neg h, if_pos (not_le.1 h)]; ring
omit [IsProbabilityMeasure P] in
theorem Yt_nonneg (ε : ℝ) (n k : ℕ) (ω : Ω) : 0 ≤ Yt P ℱ d B ε n k ω :=
  Set.indicator_nonneg (fun _ _ => by positivity) _
omit [IsProbabilityMeasure P] in
theorem Yt_le (ε : ℝ) (n k : ℕ) (ω : Ω) : Yt P ℱ d B ε n k ω ≤ ε ^ 2 := by
  unfold Yt
  by_cases h : |DD P ℱ d B n k ω| ≤ ε
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | |DD P ℱ d B n k ω'| ≤ ε} from h), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |DD P ℱ d B n k ω'| ≤ ε} from h)]; positivity
omit [IsProbabilityMeasure P] in
theorem Yt_le_sq (ε : ℝ) (n k : ℕ) (ω : Ω) : Yt P ℱ d B ε n k ω ≤ DD P ℱ d B n k ω ^ 2 :=
  Set.indicator_le_self' (fun _ _ => by positivity) _
include hadapt in
theorem Yt_meas (ε : ℝ) (n k : ℕ) : Measurable[ℱ (k + 1)] (Yt P ℱ d B ε n k) := by
  have h := DD_meas (P := P) ℱ d B hadapt n k
  have h2 : Measurable[ℱ (k + 1)] (fun ω => |DD P ℱ d B n k ω|) := continuous_abs.measurable.comp h
  have hs : MeasurableSet[ℱ (k + 1)] ((fun ω => |DD P ℱ d B n k ω|) ⁻¹' Set.Iic ε) :=
    h2 measurableSet_Iic
  have h3 : Measurable[ℱ (k + 1)] (fun ω => DD P ℱ d B n k ω ^ 2) := h.pow_const 2
  exact h3.indicator hs
include hadapt hL2 in
theorem Yt_int (ε : ℝ) (n k : ℕ) : Integrable (Yt P ℱ d B ε n k) P := by
  refine (DDsq_int ℱ d B hadapt hL2 n k).mono
    ((Yt_meas ℱ d B hadapt ε n k).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Yt_nonneg ℱ d B ε n k ω),
    abs_of_nonneg (by positivity)]
  exact Yt_le_sq ℱ d B ε n k ω
noncomputable def UU (P : Measure Ω) (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B ε : ℝ) (n k : ℕ) :
    Ω → ℝ :=
  fun ω => Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω
include hadapt hL2
theorem condY_bounds (ε : ℝ) (n k : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ P[Yt P ℱ d B ε n k | ℱ k] ω ∧ P[Yt P ℱ d B ε n k | ℱ k] ω ≤ ε ^ 2 := by
  have h1 := condExp_nonneg (m := ℱ k) (μ := P) (f := Yt P ℱ d B ε n k)
    (ae_of_all P (fun ω => Yt_nonneg (P := P) ℱ d B ε n k ω))
  have h2 := condExp_mono (m := ℱ k) (μ := P) (Yt_int ℱ d B hadapt hL2 ε n k)
    (integrable_const (ε ^ 2)) (ae_of_all P (fun ω => Yt_le (P := P) ℱ d B ε n k ω))
  rw [condExp_const (ℱ.le k)] at h2
  filter_upwards [h1, h2] with ω a b
  exact ⟨a, b⟩
theorem UU_meas (ε : ℝ) (n k : ℕ) : Measurable[ℱ (k + 1)] (UU P ℱ d B ε n k) :=
  (Yt_meas ℱ d B hadapt ε n k).sub
    ((stronglyMeasurable_condExp (m := ℱ k)).measurable.mono (ℱ.mono (Nat.le_succ k)) le_rfl)
theorem UU_memLp (ε : ℝ) (n k : ℕ) : MemLp (UU P ℱ d B ε n k) 2 P := by
  refine MemLp.of_bound ((UU_meas ℱ d B hadapt hL2 ε n k).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (ε ^ 2 + ε ^ 2) ?_
  filter_upwards [condY_bounds ℱ d B hadapt hL2 ε n k] with ω h
  simp only [UU, Real.norm_eq_abs]
  have := Yt_nonneg (P := P) ℱ d B ε n k ω
  have := Yt_le (P := P) ℱ d B ε n k ω
  rw [abs_le]; constructor <;> linarith [h.1, h.2]
theorem UU_mds (ε : ℝ) (n k : ℕ) : P[UU P ℱ d B ε n k | ℱ k] =ᵐ[P] 0 := by
  have hY := Yt_int ℱ d B hadapt hL2 ε n k
  have e : UU P ℱ d B ε n k = Yt P ℱ d B ε n k - P[Yt P ℱ d B ε n k | ℱ k] := rfl
  rw [e]
  filter_upwards [condExp_sub hY integrable_condExp (ℱ k)] with ω h
  rw [h, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
    integrable_condExp]
  simp
theorem UU_sq_int (ε : ℝ) (n k : ℕ) :
    ∫ ω, UU P ℱ d B ε n k ω ^ 2 ∂P ≤ 2 * ε ^ 2 * ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P := by
  have hY := Yt_int ℱ d B hadapt hL2 ε n k
  have hpt : ∀ᵐ ω ∂P, UU P ℱ d B ε n k ω ^ 2 ≤
      ε ^ 2 * (Yt P ℱ d B ε n k ω + P[Yt P ℱ d B ε n k | ℱ k] ω) := by
    filter_upwards [condY_bounds ℱ d B hadapt hL2 ε n k] with ω h
    simp only [UU]
    have a := Yt_nonneg (P := P) ℱ d B ε n k ω
    have b := Yt_le (P := P) ℱ d B ε n k ω
    have c : |Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω| ≤ ε ^ 2 := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    have d' : |Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω| ≤
        Yt P ℱ d B ε n k ω + P[Yt P ℱ d B ε n k | ℱ k] ω := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    rw [← sq_abs]
    calc |Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω| ^ 2
        = |Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω| *
          |Yt P ℱ d B ε n k ω - P[Yt P ℱ d B ε n k | ℱ k] ω| := by ring
      _ ≤ ε ^ 2 * (Yt P ℱ d B ε n k ω + P[Yt P ℱ d B ε n k | ℱ k] ω) :=
          mul_le_mul c d' (abs_nonneg _) (by positivity)
  calc ∫ ω, UU P ℱ d B ε n k ω ^ 2 ∂P
      ≤ ∫ ω, ε ^ 2 * (Yt P ℱ d B ε n k ω + P[Yt P ℱ d B ε n k | ℱ k] ω) ∂P :=
        integral_mono_ae (UU_memLp ℱ d B hadapt hL2 ε n k).integrable_sq
          ((hY.add integrable_condExp).const_mul _) hpt
    _ = 2 * ε ^ 2 * ∫ ω, Yt P ℱ d B ε n k ω ∂P := by
        rw [integral_const_mul, integral_add hY integrable_condExp, integral_condExp (ℱ.le k)]; ring
    _ ≤ 2 * ε ^ 2 * ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono hY (DDsq_int ℱ d B hadapt hL2 n k)
          (fun ω => Yt_le_sq ℱ d B ε n k ω)) (by positivity)
theorem sum_int_DDsq (hB : 0 ≤ B) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P ≤ B := by
  have e : ∑ k ∈ Finset.range n, ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P = ∫ ω, QQ P ℱ d B n ω ∂P := by
    unfold QQ
    rw [integral_finset_sum _ (fun k _ => integrable_condExp)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_condExp (ℱ.le k)]
  rw [e]
  have := integral_mono_ae (μ := P) (f := QQ P ℱ d B n) (g := fun _ => B)
    (integrable_finset_sum _ (fun k _ => integrable_condExp)) (integrable_const B)
    (QQ_le_B ℱ d B hadapt hL2 hB n)
  simpa using this
theorem int_sumU_sq (hB : 0 ≤ B) (ε : ℝ) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range n, UU P ℱ d B ε n k ω) ^ 2 ∂P ≤ 2 * ε ^ 2 * B := by
  rw [int_sq_sum_mds ℱ (UU P ℱ d B ε n) (UU_meas ℱ d B hadapt hL2 ε n)
    (UU_memLp ℱ d B hadapt hL2 ε n) (UU_mds ℱ d B hadapt hL2 ε n)]
  calc ∑ k ∈ Finset.range n, ∫ ω, UU P ℱ d B ε n k ω ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range n, 2 * ε ^ 2 * ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P :=
        Finset.sum_le_sum (fun k _ => UU_sq_int ℱ d B hadapt hL2 ε n k)
    _ = 2 * ε ^ 2 * ∑ k ∈ Finset.range n, ∫ ω, DD P ℱ d B n k ω ^ 2 ∂P := by rw [Finset.mul_sum]
    _ ≤ 2 * ε ^ 2 * B := mul_le_mul_of_nonneg_left (sum_int_DDsq ℱ d B hadapt hL2 hB n) (by positivity)
theorem SQ_decomp (ε : ℝ) (n : ℕ) : ∀ᵐ ω ∂P,
    ∑ k ∈ Finset.range n, DD P ℱ d B n k ω ^ 2 - QQ P ℱ d B n ω =
      ∑ k ∈ Finset.range n, UU P ℱ d B ε n k ω +
        (∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω - LL P ℱ d B ε n ω) := by
  have h := ae_all_iff.2 (fun k => condExp_add (μ := P) (Yt_int ℱ d B hadapt hL2 ε n k)
    (Zt_int ℱ d B hadapt hL2 ε n k) (ℱ k))
  filter_upwards [h] with ω hω
  simp only [QQ, LL, UU]
  have e1 : ∀ k, DD P ℱ d B n k ω ^ 2 = Yt P ℱ d B ε n k ω + Zt P ℱ d B ε n k ω := fun k =>
    congrFun (YZ ℱ d B ε n k) ω
  have e2 : ∀ k, P[fun ω => DD P ℱ d B n k ω ^ 2 | ℱ k] ω =
      P[Yt P ℱ d B ε n k | ℱ k] ω + P[Zt P ℱ d B ε n k | ℱ k] ω := by
    intro k; rw [YZ ℱ d B ε n k, hω k, Pi.add_apply]
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
end Ypart
theorem mreal_mono_ae {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
theorem markov_real {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[P] f) (hfi : Integrable f P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ f ω} ≤ (∫ ω, f ω ∂P) / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hf0 hfi c
section Final
variable (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ) (B : ℝ)
  (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
include hadapt hL2
theorem bound_SQ (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) (n : ℕ) :
    P.real {ω | η ≤ |∑ k ∈ Finset.range n, DD P ℱ d B n k ω ^ 2 - QQ P ℱ d B n ω - 0|} ≤
      8 * ε ^ 2 * B / η ^ 2 + 4 * (∫ ω, LL P ℱ d B ε n ω ∂P) / η := by
  set M : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, UU P ℱ d B ε n k ω with hM
  set T : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω - LL P ℱ d B ε n ω with hT
  have hMm : MemLp M 2 P := memLp_finsetSum _ (fun k _ => UU_memLp ℱ d B hadapt hL2 ε n k)
  have hZi : Integrable (fun ω => ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω) P :=
    integrable_finset_sum _ (fun k _ => Zt_int ℱ d B hadapt hL2 ε n k)
  have hLi := LL_int ℱ d B hadapt hL2 ε n
  have hsub : P.real {ω | η ≤ |∑ k ∈ Finset.range n, DD P ℱ d B n k ω ^ 2 - QQ P ℱ d B n ω - 0|} ≤
      P.real {ω | (η / 2) ^ 2 ≤ M ω ^ 2} +
        P.real {ω | η / 2 ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω + LL P ℱ d B ε n ω} := by
    refine le_trans (mreal_mono_ae ?_) (measureReal_union_le _ _)
    filter_upwards [SQ_decomp ℱ d B hadapt hL2 ε n, LL_nonneg ℱ d B hadapt hL2 ε n] with ω h1 h2 hx
    simp only [Set.mem_setOf_eq, sub_zero, Set.mem_union] at hx ⊢
    rw [h1] at hx
    have hZ : 0 ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω :=
      Finset.sum_nonneg (fun k _ => Zt_nonneg ℱ d B ε n k ω)
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    have c1' : |M ω| < η / 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact c1
    have hTa : |T ω| ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω + LL P ℱ d B ε n ω := by
      simp only [hT]; rw [abs_le]; constructor <;> linarith
    have := abs_add_le (M ω) (T ω)
    simp only [hM, hT] at this c1' hTa
    linarith
  have h1 : P.real {ω | (η / 2) ^ 2 ≤ M ω ^ 2} ≤ 8 * ε ^ 2 * B / η ^ 2 := by
    refine le_trans (markov_real (ae_of_all _ (fun ω => by positivity)) hMm.integrable_sq
      (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := int_sumU_sq ℱ d B hadapt hL2 hB ε n
    have hp : 0 ≤ η ^ 2 := by positivity
    calc (∫ ω, M ω ^ 2 ∂P) * η ^ 2 ≤ 2 * ε ^ 2 * B * η ^ 2 := mul_le_mul_of_nonneg_right this hp
      _ = 8 * ε ^ 2 * B * (η / 2) ^ 2 := by ring
  have h2 : P.real {ω | η / 2 ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω + LL P ℱ d B ε n ω} ≤
      4 * (∫ ω, LL P ℱ d B ε n ω ∂P) / η := by
    have h0 : 0 ≤ᵐ[P] fun ω => ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω + LL P ℱ d B ε n ω := by
      filter_upwards [LL_nonneg ℱ d B hadapt hL2 ε n] with ω h
      have : 0 ≤ ∑ k ∈ Finset.range n, Zt P ℱ d B ε n k ω :=
        Finset.sum_nonneg (fun k _ => Zt_nonneg ℱ d B ε n k ω)
      simp only [Pi.zero_apply]; linarith
    refine le_trans (markov_real h0 (hZi.add hLi) (by positivity)) (le_of_eq ?_)
    rw [integral_add hZi hLi, int_sumZ ℱ d B hadapt hL2]
    field_simp; ring
  linarith
theorem SQ_tim (hB : 0 ≤ B) (hlind : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω)
      atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range n, DD P ℱ d B n k ω ^ 2 - QQ P ℱ d B n ω)
      atTop (fun _ => 0) := by
  rw [tim_iff]
  intro η hη
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min 1 (δ * η ^ 2 / (16 * (B + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ * η ^ 2 / (16 * (B + 1)) := min_le_right _ _
  have hLt := LL_int_tendsto ℱ d B hadapt hL2 hB hlind ε hε
  rw [Metric.tendsto_atTop] at hLt
  obtain ⟨N, hN⟩ := hLt (δ * η / 16) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hb := bound_SQ ℱ d B hadapt hL2 hB ε hε η hη n
  have hL := hN n hn
  rw [Real.dist_eq, sub_zero] at hL
  have hL' : ∫ ω, LL P ℱ d B ε n ω ∂P < δ * η / 16 := lt_of_le_of_lt (le_abs_self _) hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have e1 : 8 * ε ^ 2 * B / η ^ 2 ≤ δ / 2 * (B / (B + 1)) := by
    have hεsq : ε ^ 2 ≤ δ * η ^ 2 / (16 * (B + 1)) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc 8 * ε ^ 2 * B ≤ 8 * (δ * η ^ 2 / (16 * (B + 1))) * B := by gcongr
      _ = δ / 2 * (B / (B + 1)) * η ^ 2 := by field_simp; ring
  have e2 : δ / 2 * (B / (B + 1)) < δ / 2 := by
    have : B / (B + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have e3 : 4 * (∫ ω, LL P ℱ d B ε n ω ∂P) / η < δ / 4 := by
    rw [div_lt_iff₀ hη]; nlinarith
  linarith
end Final
section Final2
variable (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ)
  (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
theorem A_tim (σ2 : ℝ) (hvar : TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, P[fun ω' => d (j + 1) ω' ^ 2 | ℱ j] ω)
      atTop (fun _ => σ2)) :
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω)
      atTop (fun _ => σ2) := by
  refine hvar.congr' (Eventually.of_forall (fun n => ?_)) EventuallyEq.rfl
  filter_upwards [ae_all_iff.2 (fun j => cvp_ae (P := P) ℱ d j)] with ω hω
  show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cv P ℱ d j ω =
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (hω j).symm)
include hadapt hL2 in
theorem QQ_tim (σ2 : ℝ) (hσ : 0 ≤ σ2) (hvar : TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, P[fun ω' => d (j + 1) ω' ^ 2 | ℱ j] ω)
      atTop (fun _ => σ2)) :
    TendstoInMeasure P (fun n => QQ P ℱ d (σ2 + 1) n) atTop (fun _ => σ2) := by
  have hA := A_tim ℱ d σ2 hvar
  rw [tim_iff] at hA ⊢
  intro η hη
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) (hA (min η 1) (lt_min hη one_pos))
  refine mreal_mono_ae ?_
  have h := ae_all_iff.2 (fun k => condExp_DD_sq (P := P) ℱ d (σ2 + 1) hL2 n k)
  have h2 := ae_all_iff.2 (fun k => cvp_ae (P := P) ℱ d k)
  filter_upwards [h, h2] with ω hω hω2 hx
  replace hx : η ≤ |QQ P ℱ d (σ2 + 1) n ω - σ2| := hx
  show min η 1 ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω - σ2|
  have eQ : QQ P ℱ d (σ2 + 1) n ω =
      ∑ k ∈ Finset.range n, (n : ℝ)⁻¹ * Ind P ℱ d (σ2 + 1) n k ω * cvp P ℱ d k ω := by
    unfold QQ; refine Finset.sum_congr rfl (fun k _ => ?_); rw [hω k, hω2 k]
  by_cases hA' : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω ≤ σ2 + 1
  · have e2 : QQ P ℱ d (σ2 + 1) n ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω := by
      rw [eQ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [allInd (P := P) ℱ d (σ2 + 1) n ω hA' k (Finset.mem_range.1 hk)]; ring
    rw [e2] at hx
    exact le_trans (min_le_left _ _) hx
  · push Not at hA'
    refine le_trans (min_le_right _ _) ?_
    rw [abs_of_pos (by linarith)]; linarith
end Final2
end PJ_F7
open PJ_F7 in
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (d : ℕ → Ω → ℝ)
    (hadapt : Adapted ℱ d) (hL2 : ∀ j, MemLp (d j) 2 P)
    (hmds : ∀ j, P[d (j + 1) | ℱ j] =ᵐ[P] 0) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hvar : TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, P[fun ω' => d (j + 1) ω' ^ 2 | ℱ j] ω)
      atTop (fun _ => σ2))
    (hlind : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[Set.indicator {ω' | ε * Real.sqrt n < |d (j + 1) ω'|} (fun ω' => d (j + 1) ω' ^ 2) | ℱ j] ω)
      atTop (fun _ => 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Ico 1 n, d j ω)
      atTop id (fun _ => P) (gaussianReal 0 σ2.toNNReal) := by
  set B := σ2 + 1 with hBdef
  have hB : 0 ≤ B := by linarith
  have hdm : ∀ j, Measurable (d j) := fun j => (hadapt j).mono (ℱ.le j) le_rfl
  have hS : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range n, DD P ℱ d B n k ω ^ 2) atTop
      (fun _ => σ2) := by
    have := tim_add _ _ σ2 (SQ_tim ℱ d B hadapt hL2 hB hlind) (QQ_tim ℱ d hadapt hL2 σ2 hσ hvar)
    exact this.congr (fun n => Eventually.of_forall (fun ω => sub_add_cancel _ _)) EventuallyEq.rfl
  have hsupI : ∀ n, Integrable (fun ω => ⨆ k : Fin n, |DD P ℱ d B n k.val ω|) P := by
    intro n
    have hm : Measurable (fun ω => ⨆ k : Fin n, |DD P ℱ d B n k.val ω|) :=
      Measurable.iSup (fun k => (DD_meas0 ℱ d B hadapt n k.val).abs)
    refine (integrable_finset_sum (Finset.range n)
      (fun k _ => ((DD_memLp ℱ d B hadapt hL2 n k).integrable one_le_two).abs)).mono'
      hm.aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
    have h0 : 0 ≤ ⨆ k : Fin n, |DD P ℱ d B n k.val ω| := Real.iSup_nonneg (fun k => abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine Real.iSup_le (fun k => ?_) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
    exact Finset.single_le_sum (f := fun k => |DD P ℱ d B n k ω|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 k.isLt)
  have hneg : Tendsto (fun n : ℕ => ∫ ω, ⨆ k : Fin n, |DD P ℱ d B n k.val ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hLt := LL_int_tendsto ℱ d B hadapt hL2 hB hlind (δ / 2) (by positivity)
    rw [Metric.tendsto_atTop] at hLt
    obtain ⟨N, hN⟩ := hLt (δ / 2 * (δ / 2)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hb := hneg_bound ℱ d B hadapt hL2 (δ / 2) (by positivity) n
    have hL := hN n hn
    rw [Real.dist_eq, sub_zero] at hL
    have h0 : 0 ≤ ∫ ω, ⨆ k : Fin n, |DD P ℱ d B n k.val ω| ∂P :=
      integral_nonneg (fun ω => Real.iSup_nonneg (fun k => abs_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    have h2 : (δ / 2)⁻¹ * ∫ ω, LL P ℱ d B (δ / 2) n ω ∂P < δ / 2 := by
      have := lt_of_le_of_lt (le_abs_self _) hL
      rw [inv_mul_lt_iff₀ (by positivity)]; linarith
    linarith
  have hclt := Martingale.clt_of_mds_array P (sF ℱ) (DD P ℱ d B)
    (fun n k => DD_meas0 ℱ d B hadapt n k) (fun n k => DD_meas ℱ d B hadapt n k)
    (fun n k => (DD_memLp ℱ d B hadapt hL2 n k).integrable one_le_two)
    (fun n k => DD_mds ℱ d B hadapt hL2 hmds n k) (fun n => DD_cent ℱ d B hadapt hL2 hmds n)
    (Real.sqrt σ2) (Real.sqrt_nonneg _) hneg (by rw [Real.sq_sqrt hσ]; exact hS)
  rw [Real.sq_sqrt hσ] at hclt
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt ?_ ?_
  · rw [tim_iff]
    intro η hη
    have hA := (tim_iff _ _).1 (A_tim ℱ d σ2 hvar) 1 one_pos
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
      (by simpa using hA.add (hneg.div_const η))
    refine le_trans (mreal_mono_ae (t := {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω - σ2|}
      ∪ {ω | η ≤ ⨆ k : Fin n, |DD P ℱ d B n k.val ω|}) ?_) ?_
    · refine ae_of_all _ (fun ω hx => ?_)
      replace hx : η ≤ |(Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Ico 1 n, d j ω -
          ∑ k ∈ Finset.range n, DD P ℱ d B n k ω - 0| := hx
      by_cases hA' : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω ≤ B
      · right
        show η ≤ ⨆ k : Fin n, |DD P ℱ d B n k.val ω|
        refine le_trans hx ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.Ico_eq_empty_of_le
            (show (0:ℕ) ≤ 1 by omega), mul_zero, abs_zero]
          exact Real.iSup_nonneg (fun _ => abs_nonneg _)
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hR : ∑ k ∈ Finset.range (m + 1), DD P ℱ d B (m + 1) k ω =
              (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range m, d (k + 1) ω +
                DD P ℱ d B (m + 1) m ω := by
            rw [Finset.sum_range_succ, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun k hk => ?_)
            simp only [DD]
            rw [allInd (P := P) ℱ d B (m + 1) ω hA' k (by simp at hk; omega)]; ring
          have hU : ∑ j ∈ Finset.Ico 1 (m + 1), d j ω = ∑ k ∈ Finset.range m, d (k + 1) ω := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
            exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])
          rw [hU, hR]
          have e : |(Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range m, d (k + 1) ω -
              ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range m, d (k + 1) ω +
                DD P ℱ d B (m + 1) m ω) - 0| = |DD P ℱ d B (m + 1) m ω| := by
            rw [← abs_neg]; congr 1; ring
          rw [e]
          exact le_ciSup (f := fun k : Fin (m + 1) => |DD P ℱ d B (m + 1) k.val ω|)
            (Finite.bddAbove_range _) ⟨m, by omega⟩
      · left
        show 1 ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cvp P ℱ d j ω - σ2|
        push Not at hA'
        rw [abs_of_pos (by linarith)]; linarith
    · refine le_trans (measureReal_union_le _ _) (add_le_add le_rfl ?_)
      exact markov_real (ae_of_all _ (fun ω => Real.iSup_nonneg (fun k => abs_nonneg _))) (hsupI n) hη
  · intro n
    exact ((Finset.measurable_fun_sum _ (fun j _ => hdm j)).const_mul _).aemeasurable
