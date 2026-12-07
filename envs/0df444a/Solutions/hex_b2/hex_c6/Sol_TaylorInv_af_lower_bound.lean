-- Prove2me | solution 1 for TaylorInv.af_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:33:05.016651+00:00
-- url     : https://prove2.me/submissions/08a0e646-4145-443a-aaaa-96f797fb713e

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
include hA

theorem density_nonnegative (j : Fin J) (e : ℝ) : 0 ≤ M.f j e := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.ℓ_pos j).le.trans (hA.f_mem j e h).1
  · rw [hA.f_zero_off j e h]

theorem density_integrable (j : Fin J) : Integrable (M.f j) := by
  by_contra h
  have E := hA.f_integral j
  rw [integral_undef h] at E
  norm_num at E

theorem support_order (j : Fin J) : M.lo j ≤ M.hi j := by
  by_contra! h
  have hz : M.f j = fun _ => 0 := by
    funext x
    exact hA.f_zero_off j x (fun H => not_le_of_gt h (H.1.trans H.2))
  have E := hA.f_integral j
  rw [hz] at E
  simp at E

theorem critFrac_pos_le_one (hb : ∀ j, 0 < M.b j + M.h' j) (j : Fin J) :
    0 < M.critFrac j ∧ M.critFrac j ≤ 1 := by
  have h' : 0 ≤ M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have hbj : 0 < M.b j := by linarith [hb j,hA.h'_le_b j j]
  unfold Model.critFrac
  exact ⟨div_pos hbj (hb j),(div_le_one (hb j)).mpr (by linarith)⟩

theorem cdf_at_upper (j : Fin J) (ω : Ω) :
    M.condCDF j ω (M.meanShift j ω+M.hi j) = 1 := by
  unfold Model.condCDF
  rw [show M.meanShift j ω+M.hi j-M.meanShift j ω=M.hi j by ring]
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (M.hi j)).indicator (M.f j) = M.f j := by
    funext x
    by_cases h : x ∈ Set.Iic (M.hi j)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hA.f_zero_off j x (fun H => h H.2)]
  rw [E]
  exact hA.f_integral j

theorem cdf_below_lower (j : Fin J) (ω : Ω) (z : ℝ)
    (hz : z < M.meanShift j ω+M.lo j) : M.condCDF j ω z = 0 := by
  unfold Model.condCDF
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (z-M.meanShift j ω)).indicator (M.f j) = fun _ => 0 := by
    funext x
    by_cases h : x ∈ Set.Iic (z-M.meanShift j ω)
    · rw [Set.indicator_of_mem h]
      apply hA.f_zero_off j x
      intro H
      change x ≤ z-M.meanShift j ω at h
      linarith [H.1]
    · rw [Set.indicator_of_notMem h]
  rw [E]
  simp

/-- Bounded density and nonnegative demand support imply the linear
upper bound on the conditional CDF, including negative z. -/
theorem cdf_le_density_bound (j : Fin J) (ω : Ω) (z : ℝ)
    (hl : -M.meanShift j ω ≤ M.lo j) :
    M.condCDF j ω z ≤ M.u j * max z 0 := by
  let c := M.meanShift j ω
  let L : Set ℝ := Set.Iic (z-c)
  let R : Set ℝ := Set.Icc (-c) (z-c)
  have hf : Integrable (L.indicator (M.f j)) :=
    (density_integrable M hA j).integrableOn.integrable_indicator measurableSet_Iic
  have hg : Integrable (R.indicator (fun _ : ℝ => M.u j)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact integrableOn_const (by
      dsimp [R]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top) (by finiteness)
  have hn : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  have hle : L.indicator (M.f j) ≤ R.indicator (fun _ => M.u j) := by
    intro x
    have H0 : 0 ≤ R.indicator (fun _ => M.u j) x := by
      by_cases hw : x ∈ R <;> simp [hw,hn]
    by_cases hL : x ∈ L
    · rw [Set.indicator_of_mem hL]
      by_cases hs : x ∈ Set.Icc (M.lo j) (M.hi j)
      · have hw : x ∈ R := ⟨hl.trans hs.1,hL⟩
        rw [Set.indicator_of_mem hw]
        exact (hA.f_mem j x hs).2
      · rw [hA.f_zero_off j x hs]
        exact H0
    · rw [Set.indicator_of_notMem hL]
      exact H0
  have H := integral_mono hf hg hle
  rw [integral_indicator measurableSet_Iic, integral_indicator_const _ measurableSet_Icc] at H
  change M.condCDF j ω z ≤ _ at H
  have HR : (volume : Measure ℝ).real R = max z 0 := by
    simp only [R,measureReal_def,Real.volume_Icc]
    rw [show z-c - -c = z by ring, ENNReal.toReal_ofReal']
  rwa [HR,smul_eq_mul,mul_comm (max z 0)] at H

#print axioms density_integrable
#print axioms cdf_at_upper
#print axioms cdf_le_density_bound
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)
include hA hb

/-- The infimum quantile stays in the support and commutes with the
location shift, without any strict monotonicity assumption on its CDF. -/
theorem stock_support_and_shift (j : Fin J) (ω : Ω) :
    M.baseStock j ω - M.meanShift j ω ∈ Set.Icc (M.lo j) (M.hi j) ∧
      M.baseStock j ω = M.meanShift j ω + M.noiseQuantile j := by
  let c := M.meanShift j ω
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let N : Set ℝ := {e | M.critFrac j ≤ M.noiseCDF j e}
  have hq := critFrac_pos_le_one M hA hb j
  have ha : c+M.hi j ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (c+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2
  have hlow (z : ℝ) (hz : z ∈ A) : c+M.lo j ≤ z := by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact (not_le_of_gt hq.1) hz
  have hAbdd : BddBelow A := ⟨c+M.lo j,fun z hz => hlow z hz⟩
  have hAne : A.Nonempty := ⟨_,ha⟩
  have hMove (e : ℝ) : e ∈ N ↔ c+e ∈ A := by
    change M.critFrac j ≤ M.noiseCDF j e ↔ M.critFrac j ≤ M.condCDF j ω (c+e)
    unfold Model.condCDF Model.noiseCDF
    rw [show c+e-M.meanShift j ω=e by dsimp [c]; ring]
  have hNne : N.Nonempty := ⟨M.hi j,(hMove _).mpr ha⟩
  have hNbdd : BddBelow N := ⟨M.lo j,fun e he => by
    have H := hlow (c+e) ((hMove _).mp he)
    linarith⟩
  change sInf A - c ∈ Set.Icc (M.lo j) (M.hi j) ∧ sInf A=c+sInf N
  refine ⟨⟨?_,?_⟩,le_antisymm ?_ ?_⟩
  · have H := le_csInf hAne hlow
    linarith
  · have H := csInf_le hAbdd ha
    linarith
  · have H : sInf A-c ≤ sInf N := by
      apply le_csInf hNne
      intro e he
      have E := csInf_le hAbdd ((hMove e).mp he)
      linarith
    linarith
  · apply le_csInf hAne
    intro z hz
    have H : z-c ∈ N := (hMove _).mpr (by rwa [show c+(z-c)=z by ring])
    have E := csInf_le hNbdd H
    linarith

theorem densAtBase_mem_bounds (j : Fin J) (ω : Ω) :
    M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j :=
  hA.f_mem j _ (stock_support_and_shift M hA hb j ω).1

theorem base_stock_lower_local :
    ∀ᵐ ω ∂μ, ∀ j, M.b j * M.pc j ≤ M.baseStock j ω := by
  filter_upwards [hA.demand_mem] with ω hω
  intro j
  let c := M.meanShift j ω
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  have hq := critFrac_pos_le_one M hA hb j
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hlo : -c ≤ M.lo j := by
    have E := (hω j (M.lo j) ⟨le_rfl,support_order M hA j⟩).1
    change 0 ≤ c+M.lo j at E
    linarith
  have ha : c+M.hi j ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (c+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2
  have hweight : M.b j*M.pc j=M.critFrac j/M.u j := by
    unfold Model.pc Model.critFrac
    field_simp [hu.ne', (hb j).ne'] <;> ring
  change M.b j*M.pc j ≤ sInf A
  rw [hweight]
  apply le_csInf ⟨_,ha⟩
  intro z hz
  change M.critFrac j ≤ M.condCDF j ω z at hz
  have H := hz.trans (cdf_le_density_bound M hA j ω z hlo)
  have hz0 : 0 ≤ z := by
    by_contra! h
    rw [max_eq_right h.le,mul_zero] at H
    exact (not_le_of_gt hq.1) H
  rw [max_eq_left hz0] at H
  exact (div_le_iff₀ hu).mpr (by linarith [H,mul_comm (M.u j) z])

#print axioms stock_support_and_shift
#print axioms densAtBase_mem_bounds
#print axioms base_stock_lower_local
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem density_le_uniform (j : Fin J) (e : ℝ) : M.f j e ≤ M.u j := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.f_mem j e h).2
  · rw [hA.f_zero_off j e h]
    exact (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)

include hA in
theorem cdf_increment_bound (j : Fin J) (ω : Ω) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ M.condCDF j ω y - M.condCDF j ω x ∧
    M.condCDF j ω y - M.condCDF j ω x ≤ M.u j * (y-x) := by
  let c := M.meanShift j ω
  let I := Set.Ioc (x-c) (y-c)
  have hc : x-c ≤ y-c := sub_le_sub_right hxy c
  have hf := density_integrable M hA j
  have E : M.condCDF j ω y - M.condCDF j ω x = ∫ e in I, M.f j e := by
    unfold Model.condCDF
    rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      intervalIntegral.integral_of_le hc]
  rw [E]
  refine ⟨integral_nonneg (density_nonnegative M hA j),?_⟩
  have hI : volume I ≠ ⊤ := by simp [I,Real.volume_Ioc]
  calc
    _ ≤ ∫ _ in I, M.u j := integral_mono hf.integrableOn (integrableOn_const hI)
      (density_le_uniform M hA j)
    _ = _ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,I,Real.volume_Ioc,smul_eq_mul]
      rw [show y-c-(x-c)=y-x by ring, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),mul_comm]

include hA in
theorem cdf_continuous (j : Fin J) (ω : Ω) : Continuous (M.condCDF j ω) := by
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let C : ℝ≥0 := ⟨M.u j,hu⟩
  apply LipschitzWith.continuous (K := C)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total x y with h | h
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_sub_comm (M.condCDF j ω x),abs_of_nonneg hn,abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact H
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr h)]
    exact H

include hA hb in
theorem cdf_at_base_exact (j : Fin J) (ω : Ω) : M.condCDF j ω (M.baseStock j ω) = M.critFrac j := by
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let l := M.meanShift j ω + M.lo j
  have hq := critFrac_pos_le_one M hA hb j
  have hne : A.Nonempty := ⟨M.meanShift j ω+M.hi j, by
    change M.critFrac j ≤ M.condCDF j ω (M.meanShift j ω+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2⟩
  have hbd : BddBelow A := ⟨l,fun z hz => by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact hq.1.not_ge hz⟩
  have hcl : IsClosed A := isClosed_le continuous_const (cdf_continuous M hA j ω)
  let s := M.baseStock j ω
  have hl : M.critFrac j ≤ M.condCDF j ω s := hcl.csInf_mem hne hbd
  refine le_antisymm ?_ hl
  by_contra! H
  let gap := M.condCDF j ω s - M.critFrac j
  have hgap : 0 < gap := sub_pos.mpr H
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let δ := gap/(M.u j+1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have he : gap = M.u j*δ + δ := by
    dsimp [δ]
    field_simp [show M.u j+1 ≠ 0 by positivity]
    <;> ring
  have B := (cdf_increment_bound M hA j ω (show s-δ ≤ s by linarith)).2
  have hs : s-δ ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (s-δ)
    change M.condCDF j ω s - M.critFrac j = _ at he
    rw [show s-(s-δ)=δ by ring] at B
    linarith only [B,he,hδ]
  have F : s ≤ s-δ := csInf_le hbd hs
  linarith

#print axioms cdf_at_base_exact
end TaylorInv

open MeasureTheory

namespace InventoryCost

theorem upper_triangle (a b e : ℝ) (hab : a ≤ b) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc a b).indicator (fun x => b-x) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le)]
    by_cases he : e≤b
    · rw [max_eq_right (sub_nonpos.mpr he),Set.indicator_of_mem (show e ∈ Set.Ioc a b from ⟨h,he⟩)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H),max_eq_right (sub_nonpos.mpr (H.trans hab)),
      Set.indicator_of_notMem]
    · ring
    · exact fun E => h E.1

theorem lower_triangle (a b e : ℝ) (hab : b ≤ a) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc b a).indicator (fun x => x-b) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr (hab.trans h.le)),Set.indicator_of_notMem]
    · ring
    · exact fun E => h.not_ge E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H)]
    by_cases he : b<e
    · rw [max_eq_left (sub_nonneg.mpr he.le),Set.indicator_of_mem (show e ∈ Set.Ioc b a from ⟨he,H⟩)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.1

theorem bound_triangle (f : ℝ → ℝ) (hf : Integrable f) (a b u : ℝ) (hab : a ≤ b)
    (hf₀ : ∀ e, 0 ≤ f e) (hf₁ : ∀ e, f e ≤ u) (descending : Bool) :
    let k (e : ℝ) := if descending then b-e else e-a
    0 ≤ (∫ e in Set.Ioc a b, k e * f e) ∧
      (∫ e in Set.Ioc a b, k e * f e) ≤ u*(b-a)^2/2 := by
  let k (e : ℝ) := if descending then b-e else e-a
  have hk : Continuous k := by unfold k; split <;> fun_prop
  have hk₀ (e : ℝ) (he : e ∈ Set.Ioc a b) : 0 ≤ k e := by
    unfold k
    split <;> exact sub_nonneg.mpr (by first | exact he.2 | exact he.1.le)
  have hi : IntervalIntegrable (fun e => f e * k e) volume a b :=
    hf.intervalIntegrable.mul_continuousOn hk.continuousOn
  have hi' : IntegrableOn (fun e => k e * f e) (Set.Ioc a b) := by
    simpa [mul_comm] using hi.1
  have hg : IntervalIntegrable (fun e => u*k e) volume a b :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have E : (∫ e in a..b,k e) = (b-a)^2/2 := by
    have hc (z : ℝ) : IntervalIntegrable (fun _ : ℝ => z) volume a b :=
      continuous_const.intervalIntegrable _ _
    have hid : IntervalIntegrable (fun e : ℝ => e) volume a b :=
      continuous_id.intervalIntegrable _ _
    unfold k
    split
    · rw [intervalIntegral.integral_sub (hc _) hid,intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
    · rw [intervalIntegral.integral_sub hid (hc _),intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
  change 0 ≤ (∫ e in Set.Ioc a b,k e*f e) ∧
    (∫ e in Set.Ioc a b,k e*f e) ≤ u*(b-a)^2/2
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun e he => mul_nonneg (hk₀ e he) (hf₀ e)),?_⟩
  calc
    _ ≤ ∫ e in Set.Ioc a b,u*k e := setIntegral_mono_on hi' hg.1 measurableSet_Ioc
      (fun e he => by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hf₁ e) (hk₀ e he))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,E]
      ring

#print axioms upper_triangle
#print axioms lower_triangle
#print axioms bound_triangle
end InventoryCost

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem mul_density_integrable (j : Fin J) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun e => g e * M.f j e) := by
  let I := Set.Icc (M.lo j) (M.hi j)
  have hI : MeasurableSet I := measurableSet_Icc
  have H := ((density_integrable M hA j).integrableOn :
    IntegrableOn (M.f j) I).mul_continuousOn hg.continuousOn isCompact_Icc
  have E : I.indicator (fun e => M.f j e * g e) = (fun e => g e * M.f j e) := by
    funext e
    by_cases h : e ∈ I
    · simp [Set.indicator_of_mem h,mul_comm]
    · simp [Set.indicator_of_notMem h,hA.f_zero_off j e h]
  rw [← E]
  exact H.integrable_indicator hI

include hA hb in
theorem newsvendor_quadratic (j : Fin J) (ω : Ω) (z : ℝ) :
    let s := M.baseStock j ω
    0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
      M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j) := by
  let c := M.meanShift j ω
  let s := M.baseStock j ω
  let a := s-c
  let b := z-c
  let q := M.b j+M.h' j
  let f := M.f j
  let h (t e : ℝ) := max (e-t) 0
  let I := Set.Ioi a
  let tail : ℝ := ∫ e in I, f e
  have hq : 0 < q := hb j
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hf : Integrable f := density_integrable M hA j
  have hi (t : ℝ) : Integrable (fun e => h t e * f e) :=
    mul_density_integrable M hA j _ (by unfold h; fun_prop)
  have hg (w : ℝ) :
      Integrable (fun e => (M.h' j * max (w-(c+e)) 0 + M.b j * max (c+e-w) 0)*f e) :=
    mul_density_integrable M hA j _ (by fun_prop)
  have htail : tail = 1 - M.critFrac j := by
    have H := integral_add_compl (s := Set.Iic a) measurableSet_Iic hf
    have Ha : (∫ e in Set.Iic a, f e) = M.critFrac j := cdf_at_base_exact M hA hb j ω
    rw [Ha,Set.compl_Iic] at H
    change M.critFrac j + tail = ∫ e, M.f j e at H
    rw [hA.f_integral j] at H
    linarith
  have cht : M.h' j = q*tail := by
    rw [htail]
    unfold Model.critFrac
    change M.h' j = q*(1-M.b j/q)
    field_simp [hq.ne']
    dsimp [q]
    ring
  let L (e : ℝ) := I.indicator (fun _ => b-a) e
  let R (e : ℝ) := (h b e-h a e)+L e
  have hL : Integrable (fun e => L e*f e) := by
    have H := (hf.const_mul (b-a)).integrableOn.integrable_indicator (s := I) measurableSet_Ioi
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E]
    exact H
  have HL : (∫ e, L e*f e) = (b-a)*tail := by
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E, integral_indicator measurableSet_Ioi,integral_const_mul]
  have HD : M.newsvendor j ω z - M.newsvendor j ω s = q * ∫ e, R e*f e := by
    have hsplit (w : ℝ) : M.newsvendor j ω w =
        ∫ e, (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e := by
      unfold Model.newsvendor
      apply integral_congr_ae
      filter_upwards with e
      dsimp [h,q,c,f]
      have E : max (w-(M.meanShift j ω+e)) 0 =
          w-(M.meanShift j ω+e) + max (M.meanShift j ω+e-w) 0 := by
        by_cases H : w ≤ M.meanShift j ω+e
        · rw [max_eq_right (sub_nonpos.mpr H),max_eq_left (sub_nonneg.mpr H)]
          ring
        · have H' := le_of_not_ge H
          rw [max_eq_left (sub_nonneg.mpr H'),max_eq_right (sub_nonpos.mpr H')]
          ring
      rw [E,show e-(w-M.meanShift j ω)=M.meanShift j ω+e-w by ring]
      ring
    have hval (w : ℝ) : M.newsvendor j ω w =
        (∫ e, (M.h' j*(w-(c+e)))*f e) + q*(∫ e,h (w-c) e*f e) := by
      rw [hsplit]
      have H := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      have E : (fun e => (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e) =
          (fun e => (M.h' j*(w-(c+e)))*f e) +
          (fun e => q*(h (w-c) e*f e)) := by
        funext e
        simp only [Pi.add_apply]
        ring
      rw [E,integral_add' H ((hi (w-c)).const_mul q),integral_const_mul]
    have Hconst : (∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)
        = M.h' j*(z-s) := by
      have HB (w : ℝ) := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      rw [← integral_sub (HB z) (HB s)]
      calc
        _ = ∫ e, (M.h' j*(z-s))*f e := by apply integral_congr_ae; filter_upwards with e; ring
        _ = _ := by rw [integral_const_mul]; change M.h' j*(z-s)*(∫ e,M.f j e)=_; rw [hA.f_integral j,mul_one]
    rw [hval,hval]
    have HR : (∫ e, R e*f e) =
        (∫ e,h b e*f e) - (∫ e,h a e*f e) + (b-a)*tail := by
      have E : (fun e => R e*f e) =
          ((fun e => h b e*f e) - (fun e => h a e*f e)) + fun e => L e*f e := by
        funext e
        simp only [Pi.add_apply,Pi.sub_apply,R]
        ring
      rw [E,integral_add' ((hi b).sub (hi a)) hL,integral_sub' (hi b) (hi a),HL]
    rw [HR]
    change _ + q*(∫ e,h b e*f e) - (_ + q*(∫ e,h a e*f e)) = _
    have E : b-a=z-s := by dsimp [a,b]; ring
    rw [E]
    calc
      _ = ((∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)) +
          q*((∫ e,h b e*f e) - (∫ e,h a e*f e)) := by ring
      _ = _ := by rw [Hconst,cht]; ring
  have HR : 0 ≤ (∫ e,R e*f e) ∧ (∫ e,R e*f e) ≤ M.u j*(b-a)^2/2 := by
    have P := density_nonnegative M hA j
    have U := density_le_uniform M hA j
    have EL (e : ℝ) : L e = if a<e then b-a else 0 := by
      by_cases he : a<e <;> simp [L,I,he]
    have move {d g : ℝ} (k : ℝ → ℝ)
        (he : ∀ e, R e = (Set.Ioc d g).indicator k e) :
        (∫ e,R e*f e) = ∫ e in Set.Ioc d g,k e*f e := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with e
      rw [he e]
      by_cases H : e ∈ Set.Ioc d g <;> simp [H]
    rcases le_total a b with hab|hab
    · rw [move (fun e => b-e) (fun e => by simp only [R,h,EL]; exact InventoryCost.upper_triangle a b e hab)]
      exact InventoryCost.bound_triangle f hf a b _ hab P U true
    · rw [move (fun e => e-b) (fun e => by simp only [R,h,EL]; exact InventoryCost.lower_triangle a b e hab)]
      simpa only [Bool.false_eq_true,if_false,← neg_sub b a,neg_sq] using InventoryCost.bound_triangle f hf b a _ hab P U false
  change 0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
    M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j)
  rw [HD]
  refine ⟨mul_nonneg hq.le HR.1,?_⟩
  have E : b-a=z-s := by dsimp [a,b]; ring
  rw [E] at HR
  calc
    _ ≤ q*(M.u j*(z-s)^2/2) := mul_le_mul_of_nonneg_left HR.2 hq.le
    _ = _ := by
      unfold Model.pc
      change q*(M.u j*(z-s)^2/2)=(z-s)^2/(2*(1/(q*M.u j)))
      field_simp [hq.ne',hu.ne']
      <;> ring

#print axioms newsvendor_quadratic
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem critFrac_pos_le_one_scalar (j : Fin J) (hpos : 0 < M.b j+M.h' j) :
    0 < M.critFrac j ∧ M.critFrac j ≤ 1 := by
  have h' : 0 ≤ M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have hbj : 0 < M.b j := by linarith [hpos,hA.h'_le_b j j]
  unfold Model.critFrac
  exact ⟨div_pos hbj (hpos),(div_le_one (hpos)).mpr (by linarith)⟩


include hA in
theorem stock_support_and_shift_scalar (j : Fin J) (hpos : 0 < M.b j+M.h' j) (ω : Ω) :
    M.baseStock j ω - M.meanShift j ω ∈ Set.Icc (M.lo j) (M.hi j) ∧
      M.baseStock j ω = M.meanShift j ω + M.noiseQuantile j := by
  let c := M.meanShift j ω
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let N : Set ℝ := {e | M.critFrac j ≤ M.noiseCDF j e}
  have hq := critFrac_pos_le_one_scalar M hA j hpos
  have ha : c+M.hi j ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (c+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2
  have hlow (z : ℝ) (hz : z ∈ A) : c+M.lo j ≤ z := by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact (not_le_of_gt hq.1) hz
  have hAbdd : BddBelow A := ⟨c+M.lo j,fun z hz => hlow z hz⟩
  have hAne : A.Nonempty := ⟨_,ha⟩
  have hMove (e : ℝ) : e ∈ N ↔ c+e ∈ A := by
    change M.critFrac j ≤ M.noiseCDF j e ↔ M.critFrac j ≤ M.condCDF j ω (c+e)
    unfold Model.condCDF Model.noiseCDF
    rw [show c+e-M.meanShift j ω=e by dsimp [c]; ring]
  have hNne : N.Nonempty := ⟨M.hi j,(hMove _).mpr ha⟩
  have hNbdd : BddBelow N := ⟨M.lo j,fun e he => by
    have H := hlow (c+e) ((hMove _).mp he)
    linarith⟩
  change sInf A - c ∈ Set.Icc (M.lo j) (M.hi j) ∧ sInf A=c+sInf N
  refine ⟨⟨?_,?_⟩,le_antisymm ?_ ?_⟩
  · have H := le_csInf hAne hlow
    linarith
  · have H := csInf_le hAbdd ha
    linarith
  · have H : sInf A-c ≤ sInf N := by
      apply le_csInf hNne
      intro e he
      have E := csInf_le hAbdd ((hMove e).mp he)
      linarith
    linarith
  · apply le_csInf hAne
    intro z hz
    have H : z-c ∈ N := (hMove _).mpr (by rwa [show c+(z-c)=z by ring])
    have E := csInf_le hNbdd H
    linarith


include hA in
theorem cdf_at_base_exact_scalar (j : Fin J) (hpos : 0 < M.b j+M.h' j) (ω : Ω) : M.condCDF j ω (M.baseStock j ω) = M.critFrac j := by
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let l := M.meanShift j ω + M.lo j
  have hq := critFrac_pos_le_one_scalar M hA j hpos
  have hne : A.Nonempty := ⟨M.meanShift j ω+M.hi j, by
    change M.critFrac j ≤ M.condCDF j ω (M.meanShift j ω+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2⟩
  have hbd : BddBelow A := ⟨l,fun z hz => by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact hq.1.not_ge hz⟩
  have hcl : IsClosed A := isClosed_le continuous_const (cdf_continuous M hA j ω)
  let s := M.baseStock j ω
  have hl : M.critFrac j ≤ M.condCDF j ω s := hcl.csInf_mem hne hbd
  refine le_antisymm ?_ hl
  by_contra! H
  let gap := M.condCDF j ω s - M.critFrac j
  have hgap : 0 < gap := sub_pos.mpr H
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let δ := gap/(M.u j+1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have he : gap = M.u j*δ + δ := by
    dsimp [δ]
    field_simp [show M.u j+1 ≠ 0 by positivity]
    <;> ring
  have B := (cdf_increment_bound M hA j ω (show s-δ ≤ s by linarith)).2
  have hs : s-δ ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (s-δ)
    change M.condCDF j ω s - M.critFrac j = _ at he
    rw [show s-(s-δ)=δ by ring] at B
    linarith only [B,he,hδ]
  have F : s ≤ s-δ := csInf_le hbd hs
  linarith


include hA in
theorem newsvendor_quadratic_scalar (j : Fin J) (hpos : 0 < M.b j+M.h' j) (ω : Ω) (z : ℝ) :
    let s := M.baseStock j ω
    0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
      M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j) := by
  let c := M.meanShift j ω
  let s := M.baseStock j ω
  let a := s-c
  let b := z-c
  let q := M.b j+M.h' j
  let f := M.f j
  let h (t e : ℝ) := max (e-t) 0
  let I := Set.Ioi a
  let tail : ℝ := ∫ e in I, f e
  have hq : 0 < q := hpos
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hf : Integrable f := density_integrable M hA j
  have hi (t : ℝ) : Integrable (fun e => h t e * f e) :=
    mul_density_integrable M hA j _ (by unfold h; fun_prop)
  have hg (w : ℝ) :
      Integrable (fun e => (M.h' j * max (w-(c+e)) 0 + M.b j * max (c+e-w) 0)*f e) :=
    mul_density_integrable M hA j _ (by fun_prop)
  have htail : tail = 1 - M.critFrac j := by
    have H := integral_add_compl (s := Set.Iic a) measurableSet_Iic hf
    have Ha : (∫ e in Set.Iic a, f e) = M.critFrac j := cdf_at_base_exact_scalar M hA j hpos ω
    rw [Ha,Set.compl_Iic] at H
    change M.critFrac j + tail = ∫ e, M.f j e at H
    rw [hA.f_integral j] at H
    linarith
  have cht : M.h' j = q*tail := by
    rw [htail]
    unfold Model.critFrac
    change M.h' j = q*(1-M.b j/q)
    field_simp [hq.ne']
    dsimp [q]
    ring
  let L (e : ℝ) := I.indicator (fun _ => b-a) e
  let R (e : ℝ) := (h b e-h a e)+L e
  have hL : Integrable (fun e => L e*f e) := by
    have H := (hf.const_mul (b-a)).integrableOn.integrable_indicator (s := I) measurableSet_Ioi
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E]
    exact H
  have HL : (∫ e, L e*f e) = (b-a)*tail := by
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E, integral_indicator measurableSet_Ioi,integral_const_mul]
  have HD : M.newsvendor j ω z - M.newsvendor j ω s = q * ∫ e, R e*f e := by
    have hsplit (w : ℝ) : M.newsvendor j ω w =
        ∫ e, (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e := by
      unfold Model.newsvendor
      apply integral_congr_ae
      filter_upwards with e
      dsimp [h,q,c,f]
      have E : max (w-(M.meanShift j ω+e)) 0 =
          w-(M.meanShift j ω+e) + max (M.meanShift j ω+e-w) 0 := by
        by_cases H : w ≤ M.meanShift j ω+e
        · rw [max_eq_right (sub_nonpos.mpr H),max_eq_left (sub_nonneg.mpr H)]
          ring
        · have H' := le_of_not_ge H
          rw [max_eq_left (sub_nonneg.mpr H'),max_eq_right (sub_nonpos.mpr H')]
          ring
      rw [E,show e-(w-M.meanShift j ω)=M.meanShift j ω+e-w by ring]
      ring
    have hval (w : ℝ) : M.newsvendor j ω w =
        (∫ e, (M.h' j*(w-(c+e)))*f e) + q*(∫ e,h (w-c) e*f e) := by
      rw [hsplit]
      have H := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      have E : (fun e => (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e) =
          (fun e => (M.h' j*(w-(c+e)))*f e) +
          (fun e => q*(h (w-c) e*f e)) := by
        funext e
        simp only [Pi.add_apply]
        ring
      rw [E,integral_add' H ((hi (w-c)).const_mul q),integral_const_mul]
    have Hconst : (∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)
        = M.h' j*(z-s) := by
      have HB (w : ℝ) := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      rw [← integral_sub (HB z) (HB s)]
      calc
        _ = ∫ e, (M.h' j*(z-s))*f e := by apply integral_congr_ae; filter_upwards with e; ring
        _ = _ := by rw [integral_const_mul]; change M.h' j*(z-s)*(∫ e,M.f j e)=_; rw [hA.f_integral j,mul_one]
    rw [hval,hval]
    have HR : (∫ e, R e*f e) =
        (∫ e,h b e*f e) - (∫ e,h a e*f e) + (b-a)*tail := by
      have E : (fun e => R e*f e) =
          ((fun e => h b e*f e) - (fun e => h a e*f e)) + fun e => L e*f e := by
        funext e
        simp only [Pi.add_apply,Pi.sub_apply,R]
        ring
      rw [E,integral_add' ((hi b).sub (hi a)) hL,integral_sub' (hi b) (hi a),HL]
    rw [HR]
    change _ + q*(∫ e,h b e*f e) - (_ + q*(∫ e,h a e*f e)) = _
    have E : b-a=z-s := by dsimp [a,b]; ring
    rw [E]
    calc
      _ = ((∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)) +
          q*((∫ e,h b e*f e) - (∫ e,h a e*f e)) := by ring
      _ = _ := by rw [Hconst,cht]; ring
  have HR : 0 ≤ (∫ e,R e*f e) ∧ (∫ e,R e*f e) ≤ M.u j*(b-a)^2/2 := by
    have P := density_nonnegative M hA j
    have U := density_le_uniform M hA j
    have EL (e : ℝ) : L e = if a<e then b-a else 0 := by
      by_cases he : a<e <;> simp [L,I,he]
    have move {d g : ℝ} (k : ℝ → ℝ)
        (he : ∀ e, R e = (Set.Ioc d g).indicator k e) :
        (∫ e,R e*f e) = ∫ e in Set.Ioc d g,k e*f e := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with e
      rw [he e]
      by_cases H : e ∈ Set.Ioc d g <;> simp [H]
    rcases le_total a b with hab|hab
    · rw [move (fun e => b-e) (fun e => by simp only [R,h,EL]; exact InventoryCost.upper_triangle a b e hab)]
      exact InventoryCost.bound_triangle f hf a b _ hab P U true
    · rw [move (fun e => e-b) (fun e => by simp only [R,h,EL]; exact InventoryCost.lower_triangle a b e hab)]
      simpa only [Bool.false_eq_true,if_false,← neg_sub b a,neg_sq] using InventoryCost.bound_triangle f hf b a _ hab P U false
  change 0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
    M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j)
  rw [HD]
  refine ⟨mul_nonneg hq.le HR.1,?_⟩
  have E : b-a=z-s := by dsimp [a,b]; ring
  rw [E] at HR
  calc
    _ ≤ q*(M.u j*(z-s)^2/2) := mul_le_mul_of_nonneg_left HR.2 hq.le
    _ = _ := by
      unfold Model.pc
      change q*(M.u j*(z-s)^2/2)=(z-s)^2/(2*(1/(q*M.u j)))
      field_simp [hq.ne',hu.ne']
      <;> ring


#print axioms stock_support_and_shift_scalar
#print axioms newsvendor_quadratic_scalar
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j+M.h' j)

noncomputable def noiseCostCurve (j : Fin J) (p : ℝ) : ℝ :=
  ∫ e, (M.h' j * max (p-e) 0 + M.b j * max (e-p) 0) * M.f j e

theorem newsvendor_eq_curve (j : Fin J) (ω : Ω) (z : ℝ) :
    M.newsvendor j ω z = noiseCostCurve M j (z-M.meanShift j ω) := by
  unfold Model.newsvendor noiseCostCurve
  refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
  dsimp only
  rw [show z-(M.meanShift j ω+e)=z-M.meanShift j ω-e by ring,
      show M.meanShift j ω+e-z=e-(z-M.meanShift j ω) by ring]

include hA in
theorem noiseCostCurve_continuous (j : Fin J) : Continuous (noiseCostCurve M j) := by
  have hh : 0 ≤ M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have hbj : 0 ≤ M.b j := hh.trans (hA.h'_le_b j j)
  let C : ℝ≥0 := ⟨M.h' j+M.b j,add_nonneg hh hbj⟩
  apply LipschitzWith.continuous (K := C)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let g (t e : ℝ) := M.h' j * max (t-e) 0 + M.b j * max (e-t) 0
  let f := M.f j
  have hg (t : ℝ) : Integrable (fun e => g t e*f e) :=
    mul_density_integrable M hA j _ (by unfold g; fun_prop)
  have hw (e : ℝ) : |g x e-g y e| ≤ (C : ℝ)*|x-y| := by
    have H := abs_max_sub_max_le_abs (x-e) (y-e) 0
    have K := abs_max_sub_max_le_abs (e-x) (e-y) 0
    rw [show x-e-(y-e)=x-y by ring] at H
    rw [show e-x-(e-y)=y-x by ring,abs_sub_comm y x] at K
    have E : g x e-g y e =
        M.h' j*(max (x-e) 0-max (y-e) 0) + M.b j*(max (e-x) 0-max (e-y) 0) := by
      unfold g; ring
    rw [E]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ M.h' j*|x-y| + M.b j*|x-y| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonneg hbj]
        exact add_le_add (mul_le_mul_of_nonneg_left H hh) (mul_le_mul_of_nonneg_left K hbj)
      _ = _ := by change _ = (M.h' j+M.b j)*|x-y|; ring
  simp only [Real.dist_eq]
  change |(∫ e,g x e*f e)-(∫ e,g y e*f e)| ≤ (C:ℝ)*|x-y|
  rw [← integral_sub (hg x) (hg y)]
  calc
    _ ≤ ∫ e, |(g x e)*f e-(g y e)*f e| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun e => (g x e)*f e-(g y e)*f e)
    _ ≤ ∫ e, ((C:ℝ)*|x-y|)*f e := by
      refine integral_mono ((hg x).sub (hg y)).abs ((density_integrable M hA j).const_mul _) ?_
      intro e
      dsimp only
      rw [← sub_mul,abs_mul,abs_of_nonneg (density_nonnegative M hA j e)]
      exact mul_le_mul_of_nonneg_right (hw e) (density_nonnegative M hA j e)
    _ = _ := by rw [integral_const_mul]; unfold f; rw [hA.f_integral j,mul_one]

include hA in
theorem meanShift_measurable (j : Fin J) : Measurable (M.meanShift j) := by
  unfold Model.meanShift
  exact measurable_const.add (Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (hA.X_measurable j p))

include hA hb in
theorem baseStock_measurable (j : Fin J) : Measurable (M.baseStock j) := by
  have E : M.baseStock j = fun ω => M.meanShift j ω + M.noiseQuantile j :=
    funext fun ω => (stock_support_and_shift M hA hb j ω).2
  rw [E]
  exact (meanShift_measurable M hA j).add_const _

include hA in
theorem cost_measurable (cap : Ω → ℝ) (hc : Measurable cap)
    (z : Ω → Fin J → ℝ) (hz : ∀ j,Measurable (fun ω => z ω j)) :
    Measurable (fun ω => M.cost (cap ω) (z ω) ω) := by
  unfold Model.cost
  simp_rw [newsvendor_eq_curve M]
  exact (measurable_const.mul (hc.sub (Finset.measurable_sum _ (fun j _ => hz j)))).add
    (Finset.measurable_sum _ (fun j _ =>
      (noiseCostCurve_continuous M hA j).measurable.comp ((hz j).sub (meanShift_measurable M hA j))))

include hA in
theorem cost_continuous_in_allocation (cap : ℝ) (ω : Ω) :
    Continuous (fun z : Fin J → ℝ => M.cost cap z ω) := by
  unfold Model.cost
  simp_rw [newsvendor_eq_curve M]
  exact (continuous_const.mul (continuous_const.sub (continuous_finsetSum _ (fun j _ => continuous_apply j)))).add
    (continuous_finsetSum _ (fun j _ =>
      (noiseCostCurve_continuous M hA j).comp ((continuous_apply j).sub continuous_const)))

include hA in
theorem optCostGiven_measurable (cap : ℝ) (hc : 0≤cap) :
    Measurable (M.optCostGiven cap) := by
  let K := {z : Fin J → ℝ // z ∈ feasible cap}
  letI : Nonempty K := ⟨⟨fun _ => 0,fun _ => le_rfl,by simpa using hc⟩⟩
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense K
  letI : Countable D := hDc.to_subtype
  letI : Nonempty D := hDd.nonempty.to_subtype
  have E (ω : Ω) : M.optCostGiven cap ω = ⨅ z : D, M.cost cap z.1.1 ω := by
    let F (z : K) := M.cost cap z.1 ω
    have hF : Continuous F := (cost_continuous_in_allocation M hA cap ω).comp continuous_subtype_val
    have lb (z : K) : 0≤F z := by
      unfold F Model.cost Model.newsvendor
      refine add_nonneg (mul_nonneg hA.h₀_nonneg (sub_nonneg.mpr z.2.2))
        (Finset.sum_nonneg fun j _ => integral_nonneg fun e => ?_)
      have hh := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
      have hbj := hh.trans (hA.h'_le_b j j)
      exact mul_nonneg (add_nonneg (mul_nonneg hh (le_max_right _ _))
        (mul_nonneg hbj (le_max_right _ _))) (density_nonnegative M hA j e)
    have hB : BddBelow (Set.range F) := ⟨0,fun _ ⟨z,hz⟩ => hz ▸ lb z⟩
    change (⨅ z : K,F z) = ⨅ z : D,F z.1
    apply le_antisymm
    · exact le_ciInf fun z => ciInf_le hB z.1
    · apply le_ciInf
      intro z
      let S : Set K := {z | (⨅ w : D,F w.1)≤F z}
      have hS : IsClosed S := isClosed_le continuous_const hF
      have hBD : BddBelow (Set.range fun y : D => F y.1) := ⟨0,fun _ ⟨y,hy⟩ => hy ▸ lb y.1⟩
      have hD : D ⊆ S := by
        intro w h
        exact ciInf_le hBD (⟨w,h⟩ : D)
      have Hz : z ∈ closure D := hDd z
      exact (closure_minimal hD hS) Hz
  rw [show M.optCostGiven cap = fun ω => ⨅ z : D, M.cost cap z.1.1 ω from funext E]
  apply Measurable.iInf
  intro z
  exact cost_measurable M hA _ measurable_const _ (fun _ => measurable_const)

#print axioms cost_measurable
#print axioms optCostGiven_measurable
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j+M.h' j)

include hA hb in
theorem baseStock_ae_mem :
    ∀ᵐ ω ∂μ, ∀ j, M.baseStock j ω ∈ Set.Icc 0 Dbar := by
  filter_upwards [hA.demand_mem] with ω hw
  intro j
  have E := (stock_support_and_shift M hA hb j ω).1
  have H := hw j _ E
  change 0 ≤ M.meanShift j ω+(M.baseStock j ω-M.meanShift j ω) ∧
    M.meanShift j ω+(M.baseStock j ω-M.meanShift j ω) ≤ Dbar at H
  simpa only [add_sub_cancel,Set.mem_Icc] using H

include hA hb in
theorem ta_order_bounds : M.taOrder μ ∈ Set.Icc 0 ((J:ℝ)*Dbar) := by
  have H : ∀ᵐ ω ∂μ, (∑ j,M.baseStock j ω) ∈ Set.Icc 0 ((J:ℝ)*Dbar) := by
    filter_upwards [baseStock_ae_mem M hA hb] with ω hw
    refine ⟨Finset.sum_nonneg fun j _ => (hw j).1,?_⟩
    calc
      _ ≤ ∑ _j : Fin J,Dbar := Finset.sum_le_sum (fun j _ => (hw j).2)
      _ = _ := by simp
  have hg : Measurable (fun ω => ∑ j,M.baseStock j ω) :=
    Finset.measurable_sum _ fun j _ => baseStock_measurable M hA hb j
  have hi := Integrable.of_mem_Icc _ _ hg.aemeasurable H
  change 0 ≤ (∫ ω, ∑ j,M.baseStock j ω ∂μ) ∧
    (∫ ω, ∑ j,M.baseStock j ω ∂μ) ≤ (J:ℝ)*Dbar
  exact ⟨integral_nonneg_of_ae (H.mono fun _ hw => hw.1),
    by simpa using integral_mono_ae hi (integrable_const _) (H.mono fun _ hw => hw.2)⟩

include hA in
theorem newsvendor_pointwise_upper (B : ℝ) (hB : 0 ≤ B) (j : Fin J)
    (hb : M.b j ≤ B) (hh : M.h' j ≤ B) (ω : Ω)
    (hd : ∀ e ∈ Set.Icc (M.lo j) (M.hi j), 0 ≤ M.meanShift j ω+e ∧ M.meanShift j ω+e ≤ Dbar)
    (z : ℝ) (hz : 0 ≤ z) :
    M.newsvendor j ω z ≤ B*(z+Dbar) := by
  have hD : 0 ≤ Dbar := by
    obtain ⟨h0,h1⟩ := hd _ ⟨le_rfl,support_order M hA j⟩
    exact h0.trans h1
  let g (e : ℝ) := M.h' j * max (z-(M.meanShift j ω+e)) 0 +
      M.b j * max (M.meanShift j ω+e-z) 0
  have hg : Integrable (fun e => g e*M.f j e) :=
    mul_density_integrable M hA j _ (by unfold g; fun_prop)
  change (∫ e,g e*M.f j e) ≤ B*(z+Dbar)
  calc
    _ ≤ ∫ e, (B*(z+Dbar))*M.f j e := by
      refine integral_mono hg ((density_integrable M hA j).const_mul _) fun e => ?_
      by_cases he : e ∈ Set.Icc (M.lo j) (M.hi j)
      · obtain ⟨h0,h1⟩ := hd e he
        have E : max (z-(M.meanShift j ω+e)) 0 ≤ z := max_le (sub_le_self _ h0) hz
        have F : max (M.meanShift j ω+e-z) 0 ≤ Dbar := max_le ((sub_le_self _ hz).trans h1) hD
        apply mul_le_mul_of_nonneg_right _ (density_nonnegative M hA j e)
        calc
          g e ≤ B*z+B*Dbar := add_le_add
            (mul_le_mul hh E (le_max_right _ _) hB) (mul_le_mul hb F (le_max_right _ _) hB)
          _ = _ := by ring
      · rw [hA.f_zero_off j e he,mul_zero,mul_zero]
    _ = _ := by rw [integral_const_mul,hA.f_integral j,mul_one]

include hA in
theorem cost_feasible_bounds (B : ℝ) (hB : 0≤B)
    (hb : ∀ j,M.b j≤B) (hh : ∀ j,M.h' j≤B)
    (ω : Ω) (hd : ∀ j,∀ e∈Set.Icc (M.lo j) (M.hi j),
      0≤M.meanShift j ω+e ∧ M.meanShift j ω+e≤Dbar)
    (cap : ℝ) (z : Fin J → ℝ) (hz : z ∈ feasible cap) :
    0 ≤ M.cost cap z ω ∧ M.cost cap z ω ≤ (M.h₀+B)*cap+B*(J:ℝ)*Dbar := by
  change (∀ j,0≤z j) ∧ (∑ j,z j)≤cap at hz
  have hp : 0 ≤ ∑ j,z j := Finset.sum_nonneg (fun j _ => hz.1 j)
  refine ⟨?_,?_⟩
  · unfold Model.cost Model.newsvendor
    refine add_nonneg (mul_nonneg hA.h₀_nonneg (sub_nonneg.mpr hz.2)) (Finset.sum_nonneg fun j _ => ?_)
    have H := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
    exact integral_nonneg fun e => mul_nonneg (add_nonneg (mul_nonneg H (le_max_right _ _))
      (mul_nonneg (H.trans (hA.h'_le_b j j)) (le_max_right _ _))) (density_nonnegative M hA j e)
  · unfold Model.cost
    have H : (∑ j,M.newsvendor j ω (z j)) ≤ B*(∑ j,z j)+B*(J:ℝ)*Dbar := by
      calc
        _ ≤ ∑ j,B*(z j+Dbar) := Finset.sum_le_sum (fun j _ =>
          newsvendor_pointwise_upper M hA B hB j (hb j) (hh j) ω (hd j) (z j) (hz.1 j))
        _ = _ := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    have H1 := mul_nonneg hA.h₀_nonneg hp
    have H2 := mul_le_mul_of_nonneg_left hz.2 hB
    linarith only [H,H1,H2]

include hA hb in
theorem cost_af_pointwise_le_opt (ω : Ω) (cap : ℝ) (hc : 0≤cap) :
    M.costAFGiven ω ≤ M.optCostGiven cap ω := by
  letI : Nonempty {z : Fin J → ℝ // z ∈ feasible cap} :=
    ⟨⟨fun _ => 0,fun _ => le_rfl,by simpa using hc⟩⟩
  apply le_ciInf
  intro z
  have H := z.2.2
  unfold Model.costAFGiven Model.cost
  simp only [sub_self,mul_zero,zero_add]
  refine le_add_of_nonneg_left (mul_nonneg hA.h₀_nonneg (sub_nonneg.mpr H)) |>.trans' ?_
  exact Finset.sum_le_sum (fun j _ => sub_nonneg.mp (newsvendor_quadratic M hA hb j ω (z.1 j)).1)

#print axioms ta_order_bounds
#print axioms cost_feasible_bounds
#print axioms cost_af_pointwise_le_opt
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem retail_costs_zero_of_sum_zero (j : Fin J) (h : ¬ 0 < M.b j+M.h' j) :
    M.b j=0 ∧ M.h' j=0 := by
  have H := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have B := H.trans (hA.h'_le_b j j)
  have L := le_of_not_gt h
  exact ⟨le_antisymm (by linarith only [L,H]) B,le_antisymm (by linarith only [L,B]) H⟩

include hA in
theorem newsvendor_zero_of_sum_zero (j : Fin J) (h : ¬ 0 < M.b j+M.h' j) (ω : Ω) (z : ℝ) :
    M.newsvendor j ω z=0 := by
  obtain ⟨B,H⟩ := retail_costs_zero_of_sum_zero M hA j h
  simp [Model.newsvendor,B,H]

include hA in
theorem base_newsvendor_le (j : Fin J) (ω : Ω) (z : ℝ) :
    M.newsvendor j ω (M.baseStock j ω) ≤ M.newsvendor j ω z := by
  by_cases h : 0 < M.b j+M.h' j
  · exact sub_nonneg.mp (newsvendor_quadratic_scalar M hA j h ω z).1
  · rw [newsvendor_zero_of_sum_zero M hA j h,newsvendor_zero_of_sum_zero M hA j h]

include hA in
theorem costAFGiven_constant :
    M.costAFGiven = fun _ => ∑ j, if 0 < M.b j+M.h' j then noiseCostCurve M j (M.noiseQuantile j) else 0 := by
  funext ω
  simp only [Model.costAFGiven,Model.cost,sub_self,mul_zero,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 0 < M.b j+M.h' j
  · simp only [if_pos hj,newsvendor_eq_curve M]
    rw [(stock_support_and_shift_scalar M hA j hj ω).2]
    congr 1
    ring
  · rw [if_neg hj,newsvendor_zero_of_sum_zero M hA j hj]

include hA in
theorem af_pointwise_le_feasible_general (ω : Ω) (cap : ℝ) (z : Fin J → ℝ)
    (hz : z∈feasible cap) :
    M.costAFGiven ω≤M.cost cap z ω := by
  simp only [Model.costAFGiven,Model.cost,sub_self,mul_zero,zero_add]
  exact (Finset.sum_le_sum (fun j _ => base_newsvendor_le M hA j ω (z j))).trans
    (le_add_of_nonneg_left (mul_nonneg hA.h₀_nonneg (sub_nonneg.mpr hz.2)))

include hA in
theorem af_pointwise_le_opt_general (ω : Ω) (cap : ℝ) (hc : 0≤cap) :
    M.costAFGiven ω≤M.optCostGiven cap ω := by
  letI : Nonempty {z : Fin J → ℝ // z ∈ feasible cap} :=
    ⟨⟨fun _ => 0,fun _ => le_rfl,by simpa using hc⟩⟩
  exact le_ciInf (fun z => af_pointwise_le_feasible_general M hA ω cap z.1 z.2)

include hA in
theorem AFLower_full [IsProbabilityMeasure μ] :
    (∀ ω, ∀ z₀, 0 ≤ z₀ → ∀ z ∈ feasible z₀, M.costAFGiven ω ≤ M.cost z₀ z ω) ∧
    (∀ ω, ∀ z₀, 0 ≤ z₀ → M.costAFGiven ω ≤ M.optCostGiven z₀ ω) ∧
    M.costAF μ ≤ M.costOPT μ := by
  refine ⟨fun ω cap _ z hz => af_pointwise_le_feasible_general M hA ω cap z hz,
    af_pointwise_le_opt_general M hA,?_⟩
  let B := ∑ j,M.b j
  have H (j : Fin J) : 0≤M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have Hb (j : Fin J) : 0≤M.b j := (H j).trans (hA.h'_le_b j j)
  have hB : 0≤B := Finset.sum_nonneg fun j _ => Hb j
  have H_b (j : Fin J) : M.b j≤B :=
    Finset.single_le_sum (fun i _ => Hb i) (Finset.mem_univ _)
  have H_h (j : Fin J) : M.h' j≤B := (hA.h'_le_b j j).trans (H_b j)
  have hAF : Integrable M.costAFGiven μ := by
    rw [costAFGiven_constant M hA]
    exact integrable_const _
  letI : Nonempty {cap : ℝ // 0 ≤ cap} := ⟨⟨0,le_rfl⟩⟩
  apply le_ciInf
  intro cap
  have Hbounds : ∀ᵐ ω ∂μ, M.optCostGiven cap.1 ω ∈ Set.Icc 0 ((M.h₀+B)*cap.1+B*J*Dbar) := by
    filter_upwards [hA.demand_mem] with ω hw
    let V := {z : Fin J → ℝ // z∈feasible cap.1}
    let z0 : V := ⟨fun _ => 0,fun _ => le_rfl,by simpa using cap.2⟩
    letI : Nonempty V := ⟨z0⟩
    let F (z : V) := M.cost cap.1 z.1 ω
    have Hf (z : V) := cost_feasible_bounds M hA B hB H_b H_h ω hw cap.1 z.1 z.2
    have hb : BddBelow (Set.range F) := ⟨0,fun _ ⟨z,hz⟩ => hz ▸ (Hf z).1⟩
    exact ⟨le_ciInf (fun z => (Hf z).1),(ciInf_le hb z0).trans (Hf z0).2⟩
  have hi := Integrable.of_mem_Icc _ _ (optCostGiven_measurable M hA cap.1 cap.2).aemeasurable Hbounds
  exact integral_mono hAF hi (fun ω => af_pointwise_le_opt_general M hA ω cap.1 cap.2)

#print axioms AFLower_full
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) :
    (∀ ω, ∀ z₀, 0 ≤ z₀ → ∀ z ∈ feasible z₀, M.costAFGiven ω ≤ M.cost z₀ z ω) ∧
    (∀ ω, ∀ z₀, 0 ≤ z₀ → M.costAFGiven ω ≤ M.optCostGiven z₀ ω) ∧
    M.costAF μ ≤ M.costOPT μ :=
  AFLower_full M hA

#print axioms solution
