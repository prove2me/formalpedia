-- Prove2me | solution 1 for TaylorInv.eq_A16
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T04:46:19.602162+00:00
-- url     : https://prove2.me/submissions/225ef941-1938-40d2-b552-088e8ace7d60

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
open scoped BigOperators

namespace TaylorInv

theorem eq_A16_pointwise {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) (ω : Ω)
    (hs : ∀ j, M.b j * M.pc j ≤ M.baseStock j ω)
    (hd : ∀ j, M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j) :
    1 / M.α * M.pMin * M.hMin * J ≤ ∑ j, (M.mMin ω - M.h₀) * M.r j ω := by
  classical
  by_cases hJ : J = 0
  · subst J
    simp
  let j0 : Fin J := ⟨0, Nat.pos_of_ne_zero hJ⟩
  have : Nonempty (Fin J) := ⟨j0⟩
  have hu (j : Fin J) : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hf (j : Fin J) : 0 < M.densAtBase j ω := (hA.ℓ_pos j).trans_le (hd j).1
  have hpc (j : Fin J) : 0 < M.pc j := by
    unfold Model.pc
    exact one_div_pos.mpr (mul_pos (hb j) (hu j))
  have hr (j : Fin J) : 0 < M.r j ω := by
    unfold Model.r
    exact one_div_pos.mpr (mul_pos (hb j) (hf j))
  have hratio (j : Fin J) : M.u j / M.ℓ j ≤ M.α := by
    unfold Model.α
    exact le_ciSup (Set.finite_range (fun i : Fin J => M.u i / M.ℓ i)).bddAbove j
  have ha : 0 < M.α := (div_pos (hu j0) (hA.ℓ_pos j0)).trans_le (hratio j0)
  have hmin0 : 0 ≤ M.hMin := by
    unfold Model.hMin
    exact le_ciInf (fun j => hA.h₀_nonneg.trans (hA.h₀_le_h' j))
  have hpmin0 : 0 ≤ M.pMin := by
    unfold Model.pMin
    exact le_ciInf (fun j => (hpc j).le)
  have hminb (j : Fin J) : M.hMin ≤ M.b j := by
    have H : M.hMin ≤ M.h' j := by
      unfold Model.hMin
      exact ciInf_le (Set.finite_range M.h').bddBelow j
    exact H.trans (hA.h'_le_b j j)
  have hbb (j : Fin J) : 0 ≤ M.b j := hmin0.trans (hminb j)
  have hpr (j : Fin J) : M.pMin ≤ M.r j ω := by
    calc
      M.pMin ≤ M.pc j := by
        unfold Model.pMin
        exact ciInf_le (Set.finite_range M.pc).bddBelow j
      _ ≤ M.r j ω := by
        unfold Model.pc Model.r
        exact one_div_le_one_div_of_le (mul_pos (hb j) (hf j))
          (mul_le_mul_of_nonneg_left (hd j).2 (hb j).le)
  have hlower (j : Fin J) : M.hMin / M.α ≤ M.m j ω - M.h₀ := by
    have H1 : M.hMin / M.α ≤ M.b j / (M.u j / M.ℓ j) := by
      calc
        M.hMin / M.α ≤ M.hMin / (M.u j / M.ℓ j) :=
          div_le_div_of_nonneg_left hmin0 (div_pos (hu j) (hA.ℓ_pos j)) (hratio j)
        _ ≤ _ := div_le_div_of_nonneg_right (hminb j) (div_nonneg (hu j).le (hA.ℓ_pos j).le)
    have H2 : M.b j / (M.u j / M.ℓ j) = (M.b j * M.pc j) * ((M.b j + M.h' j) * M.ℓ j) := by
      unfold Model.pc
      field_simp [ne_of_gt (hu j), ne_of_gt (hb j), ne_of_gt (hA.ℓ_pos j)]
    have H3 : 0 ≤ M.b j * M.pc j := mul_nonneg (hbb j) (hpc j).le
    have H4 : M.m j ω - M.h₀ = M.baseStock j ω * ((M.b j + M.h' j) * M.densAtBase j ω) := by
      unfold Model.m Model.sEch Model.r
      field_simp [ne_of_gt (hb j), ne_of_gt (hf j)]
      ring
    calc
      _ ≤ M.b j / (M.u j / M.ℓ j) := H1
      _ = _ := H2
      _ ≤ (M.b j * M.pc j) * ((M.b j + M.h' j) * M.densAtBase j ω) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd j).1 (hb j).le) H3
      _ ≤ M.baseStock j ω * ((M.b j + M.h' j) * M.densAtBase j ω) :=
        mul_le_mul_of_nonneg_right (hs j) (mul_pos (hb j) (hf j)).le
      _ = _ := (H4).symm
  have hmmin : M.hMin / M.α ≤ M.mMin ω - M.h₀ := by
    apply le_sub_iff_add_le.mpr
    unfold Model.mMin
    exact le_ciInf (fun j => le_sub_iff_add_le.mp (hlower j))
  have hc : 0 ≤ M.hMin / M.α := div_nonneg hmin0 ha.le
  calc
    _ = ∑ _ : Fin J, (M.hMin / M.α) * M.pMin := by
      simp [nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
      mul_le_mul hmmin (hpr j) hpmin0 (hc.trans hmmin))

theorem eq_A16_conditional {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j)
    (hs : ∀ᵐ ω ∂μ, ∀ j, M.b j * M.pc j ≤ M.baseStock j ω)
    (hd : ∀ᵐ ω ∂μ, ∀ j, M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j) :
    ∀ᵐ ω ∂μ, 1 / M.α * M.pMin * M.hMin * J ≤ ∑ j, (M.mMin ω - M.h₀) * M.r j ω := by
  filter_upwards [hs, hd] with ω hsω hdω
  exact eq_A16_pointwise M hA hb ω hsω hdω

#print axioms eq_A16_pointwise
#print axioms eq_A16_conditional

end TaylorInv


namespace TaylorInv
open MeasureTheory
open scoped BigOperators

theorem A16_all {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) :
    ∀ᵐ ω ∂μ, 1 / M.α * M.pMin * M.hMin * J ≤ ∑ j, (M.mMin ω - M.h₀) * M.r j ω :=
  eq_A16_conditional M hA hb (base_stock_lower_local M hA hb)
    (Filter.Eventually.of_forall (fun ω j => densAtBase_mem_bounds M hA hb j ω))

#print axioms A16_all
end TaylorInv


open MeasureTheory TaylorInv
open scoped BigOperators

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) :
    ∀ᵐ ω ∂μ, 1 / M.α * M.pMin * M.hMin * J ≤ ∑ j, (M.mMin ω - M.h₀) * M.r j ω :=
  A16_all M hA hb

#print axioms solution
