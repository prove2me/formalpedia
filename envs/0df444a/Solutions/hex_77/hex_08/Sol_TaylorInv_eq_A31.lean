-- Prove2me | solution 1 for TaylorInv.eq_A31
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T04:46:58.788052+00:00
-- url     : https://prove2.me/submissions/7e875e5b-4e4f-4de0-9c7f-98a3efddb524

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace TaylorInv

noncomputable def signedFeature {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model J P Ω) (μ : Measure Ω) (sgn : ℝ) (q : Fin J × Fin P) (ω : Ω) : ℝ :=
  (sgn*M.β q.1 q.2)*(M.X q.1 q.2 ω - ∫ o, M.X q.1 q.2 o ∂μ)

theorem signedFeature_sum {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model J P Ω) (μ : Measure Ω) (sgn : ℝ) (ω : Ω) :
    (∑ q : Fin J × Fin P, signedFeature M μ sgn q ω) = sgn * M.centredSum μ ω := by
  rw [Fintype.sum_prod_type]
  simp only [signedFeature,Model.centredSum,Finset.mul_sum,mul_assoc]

theorem signed_hoeffding {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (δ : ℝ) (hδ : 0 ≤ δ) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
    μ.real {ω | δ ≤ sgn * M.centredSum μ ω} ≤
      Real.exp (-δ^2/(2*Mbar^2*∑ j, ∑ p, M.β j p^2)) := by
  let c0 : ℝ≥0 := ((‖Mbar - (-Mbar)‖₊ / 2)^2)
  let c (q : Fin J × Fin P) : ℝ≥0 :=
    ⟨(sgn*M.β q.1 q.2)^2, sq_nonneg _⟩ * c0
  have hind : iIndepFun (signedFeature M μ sgn) μ := by
    exact hA.X_indep.comp (fun q y => (sgn*M.β q.1 q.2)*(y - ∫ o, M.X q.1 q.2 o ∂μ))
      (fun q => measurable_const.mul (measurable_id.sub_const _))
  have hsub : ∀ q ∈ (Finset.univ : Finset (Fin J × Fin P)),
      HasSubgaussianMGF (signedFeature M μ sgn q) (c q) μ := by
    intro q hq
    have H := hasSubgaussianMGF_of_mem_Icc (X := M.X q.1 q.2) (μ := μ)
      (a := -Mbar) (b := Mbar) (hA.X_measurable q.1 q.2).aemeasurable
      ((hA.X_bound q.1 q.2).mono fun o H => abs_le.mp H)
    exact H.const_mul (sgn*M.β q.1 q.2)
  have hc0 : (c0 : ℝ) = Mbar^2 := by
    simp only [c0,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs]
    rw [show Mbar - -Mbar = 2*Mbar by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sq_abs]
  have hsign : sgn^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc (q : Fin J × Fin P) : (c q : ℝ) = Mbar^2*(M.β q.1 q.2)^2 := by
    change (sgn*M.β q.1 q.2)^2 * (c0 : ℝ) = _
    simp [hc0,mul_pow,hsign,mul_comm]
  have hcSum : ((∑ q : Fin J×Fin P, c q : ℝ≥0) : ℝ) = Mbar^2 * ∑ j, ∑ p, M.β j p^2 := by
    push_cast
    simp only [hc,Fintype.sum_prod_type,Finset.mul_sum]
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hδ
  simp only [signedFeature_sum,hcSum] at ht
  convert ht using 2 <;> ring

theorem absolute_hoeffding {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    μ {ω | δ ≤ |M.centredSum μ ω|}
        ≤ ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2))) := by
  let A : Set Ω := {ω | δ ≤ M.centredSum μ ω}
  let B : Set Ω := {ω | δ ≤ -M.centredSum μ ω}
  have hsub : {ω | δ ≤ |M.centredSum μ ω|} ⊆ A ∪ B := by
    intro ω h
    change δ ≤ |M.centredSum μ ω| at h
    by_cases h0 : 0 ≤ M.centredSum μ ω
    · left
      change δ ≤ M.centredSum μ ω
      simpa only [abs_of_nonneg h0] using h
    · right
      change δ ≤ -M.centredSum μ ω
      simpa only [abs_of_neg (lt_of_not_ge h0)] using h
  have p := signed_hoeffding M hA δ hδ 1 (Or.inl rfl)
  have q := signed_hoeffding M hA δ hδ (-1) (Or.inr rfl)
  simp only [one_mul] at p
  simp only [neg_one_mul] at q
  have hfinite : μ {ω | δ ≤ |M.centredSum μ ω|} ≠ ∞ := measure_ne_top _ _
  rw [← ofReal_measureReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ _ := by simpa only [two_mul] using add_le_add p q

#print axioms signed_hoeffding
#print axioms absolute_hoeffding
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TaylorInv

theorem sq_coeff_sum_le {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) :
    (∑ j, ∑ p, M.β j p^2) ≤ (J:ℝ)*(P:ℝ)*Bbar^2 := by
  calc
    _ ≤ ∑ _ : Fin J, ∑ _ : Fin P, Bbar^2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro p hp
      have hb := hA.β_le j p
      rw [← sq_abs (M.β j p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem sq_coeff_sum_zero_imp_empty {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (h0 : (∑ j, ∑ p, M.β j p^2) = 0) : J = 0 := by
  by_contra hJ
  let j : Fin J := ⟨0,Nat.pos_of_ne_zero hJ⟩
  apply hA.β_ne_zero j
  funext p
  have H1 : M.β j p^2 ≤ ∑ k, M.β j k^2 :=
    Finset.single_le_sum (f := fun k : Fin P => M.β j k^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ _)
  have H2 : (∑ k, M.β j k^2) ≤ ∑ i, ∑ k, M.β i k^2 :=
    Finset.single_le_sum (f := fun i : Fin J => ∑ k, M.β i k^2)
      (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ _)
  have H3 : M.β j p^2 ≤ 0 := h0 ▸ H1.trans H2
  have E := le_antisymm H3 (sq_nonneg (M.β j p))
  simpa only [pow_two, mul_self_eq_zero, Pi.zero_apply] using E

theorem coarse_hoeffding_rhs {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) (δ : ℝ) :
    2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2)) ≤
      2 * Real.exp (-δ ^ 2 / (2 * J * P * Mbar ^ 2 * Bbar ^ 2)) := by
  let S := ∑ j, ∑ p, M.β j p^2
  let U := 2*Mbar^2*S
  let V := 2*(J:ℝ)*(P:ℝ)*Mbar^2*Bbar^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUV : U ≤ V := by
    dsimp [U,V]
    calc
      _ ≤ 2*Mbar^2*((J:ℝ)*(P:ℝ)*Bbar^2) :=
        mul_le_mul_of_nonneg_left (sq_coeff_sum_le M hA) (by positivity)
      _ = _ := by ring
  change 2*Real.exp (-δ^2/U) ≤ 2*Real.exp (-δ^2/V)
  by_cases hu : U=0
  · have hv : V=0 := by
      by_cases hm : Mbar=0
      · simp [V,hm]
      · have hb : (0 : ℝ) < 2*Mbar^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hm)
        have hsz : S=0 := (mul_eq_zero.mp hu).resolve_left hb.ne'
        have hJ := sq_coeff_sum_zero_imp_empty M hA hsz
        simp [V,hJ]
    rw [hu,hv]
  · have hUp := lt_of_le_of_ne hU (Ne.symm hu)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg δ) hUp hUV

#print axioms sq_coeff_sum_zero_imp_empty
#print axioms coarse_hoeffding_rhs
end TaylorInv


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

theorem stock_sum_centering {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) (ω : Ω) :
    M.centredSum μ ω = (∑ j,M.baseStock j ω) - M.taOrder μ := by
  let K : ℝ := ∑ j, (M.γ j + M.noiseQuantile j)
  let Z (v : Ω) : ℝ := ∑ j, ∑ p, M.β j p * M.X j p v
  have E (v : Ω) : (∑ j,M.baseStock j v) = K + Z v := by
    calc
      _ = ∑ j, ((M.γ j+M.noiseQuantile j)+∑ p,M.β j p*M.X j p v) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(stock_support_and_shift M hA hb j v).2,Model.meanShift]
        ring
      _ = _ := by simp only [K,Z,Finset.sum_add_distrib]
  have hi (j : Fin J) (p : Fin P) : Integrable (M.X j p) μ :=
    Integrable.of_mem_Icc (-Mbar) Mbar (hA.X_measurable j p).aemeasurable
      ((hA.X_bound j p).mono fun v hv => abs_le.mp hv)
  have hc (j : Fin J) (p : Fin P) : Integrable (fun v => M.β j p * M.X j p v) μ :=
    (hi j p).const_mul _
  have hr (j : Fin J) : Integrable (fun v => ∑ p,M.β j p*M.X j p v) μ :=
    integrable_finsetSum _ (fun p _ => hc j p)
  have hz : Integrable Z μ := integrable_finsetSum _ (fun j _ => hr j)
  have hEZ : (∫ v, Z v ∂μ) = ∑ j, ∑ p, M.β j p * ∫ v, M.X j p v ∂μ := by
    unfold Z
    rw [integral_finsetSum _ (fun j _ => hr j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum _ (fun p _ => hc j p)]
    simp only [integral_const_mul]
  have H : M.taOrder μ = K + ∑ j, ∑ p, M.β j p * ∫ v, M.X j p v ∂μ := by
    unfold Model.taOrder
    simp_rw [E]
    rw [integral_add (integrable_const K) hz,hEZ]
    simp
  rw [E,H]
  simp only [Model.centredSum,mul_sub,Finset.sum_sub_distrib,Z]
  ring

#print axioms stock_sum_centering
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [hprob : IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA hb in
theorem pMin_nonneg : 0 ≤ M.pMin := by
  apply Real.iInf_nonneg
  intro j
  unfold Model.pc
  have H := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  exact div_nonneg zero_le_one (mul_nonneg (hb j).le H.le)

include hA in
theorem one_le_α_of_nonempty (hJ : J ≠ 0) : 1 ≤ M.α := by
  let j : Fin J := ⟨0,Nat.pos_of_ne_zero hJ⟩
  have H : 1 ≤ M.u j / M.ℓ j := (le_div_iff₀ (hA.ℓ_pos j)).mpr (by simpa using hA.ℓ_le_u j)
  exact H.trans (le_ciSup (Set.finite_range (fun j => M.u j / M.ℓ j)).bddAbove j)

include hA in
theorem h₀_le_hMin_of_nonempty (hJ : J ≠ 0) : M.h₀ ≤ M.hMin := by
  letI : Nonempty (Fin J) := ⟨⟨0,Nat.pos_of_ne_zero hJ⟩⟩
  exact le_ciInf hA.h₀_le_h'

include hA hb in
theorem pMin_le_r (j : Fin J) (ω : Ω) : M.pMin ≤ M.r j ω := by
  have hd := densAtBase_mem_bounds M hA hb j ω
  have hp : M.pMin ≤ M.pc j :=
    ciInf_le (Set.finite_range (fun j => M.pc j)).bddBelow j
  apply hp.trans
  unfold Model.pc Model.r
  exact one_div_le_one_div_of_le (mul_pos (hb j) ((hA.ℓ_pos j).trans_le hd.1))
    (mul_le_mul_of_nonneg_left hd.2 (hb j).le)

include hA hb in
theorem region3_negative_tail
    (center : ∀ ω, M.centredSum μ ω = (∑ j, M.baseStock j ω) - M.taOrder μ) :
    M.region3 μ ⊆ {ω | M.pMin*M.h₀*J ≤ -M.centredSum μ ω} := by
  intro ω hω
  have H : (∑ j, M.baseStock j ω) + M.h₀ * (∑ j,M.r j ω) ≤ M.taOrder μ := by
    simpa only [Model.region3,Set.mem_setOf_eq,Model.sEch,Finset.sum_add_distrib,← Finset.mul_sum] using hω
  have hl : M.pMin*(J:ℝ) ≤ ∑ j,M.r j ω := by
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
      (fun j _ => pMin_le_r M hA hb j ω)
    simpa [nsmul_eq_mul,mul_comm] using H
  have L := mul_le_mul_of_nonneg_left hl hA.h₀_nonneg
  change M.pMin*M.h₀*J ≤ -M.centredSum μ ω
  rw [center ω, show M.pMin*M.h₀*(J:ℝ)=M.h₀*(M.pMin*J) by ring]
  linarith only [H,L]

theorem normalized_exponent (J P : ℕ) (α p h Mbar Bbar : ℝ) :
    -(1 / α * p * h * (J:ℝ))^2 / (2 * J * P * Mbar^2 * Bbar^2) =
      -(p^2*h^2*J)/(2*α^2*P*Mbar^2*Bbar^2) := by
  by_cases hJ : (J : ℝ)=0
  · simp [hJ]
  by_cases hP : (P : ℝ)=0
  · simp [hP]
  by_cases hM : Mbar=0
  · simp [hM]
  by_cases hB : Bbar=0
  · simp [hB]
  by_cases hα : α=0
  · simp [hα]
  field_simp [hJ,hP,hM,hB,hα] <;> ring

include hA hb hprob in
theorem A22_from_center
    (center : ∀ ω, M.centredSum μ ω = (∑ j,M.baseStock j ω) - M.taOrder μ) :
    μ (M.region3 μ) ≤ μ {ω | M.pMin * M.h₀ * J ≤ |M.centredSum μ ω|} ∧
      μ {ω | M.pMin * M.h₀ * J ≤ |M.centredSum μ ω|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(M.pMin ^ 2 * M.h₀ ^ 2 * J)
            / (2 * M.α ^ 2 * P * Mbar ^ 2 * Bbar ^ 2))) := by
  refine ⟨measure_mono ?_,?_⟩
  · intro ω hw
    change M.pMin*M.h₀*J ≤ |M.centredSum μ ω|
    have H : M.pMin*M.h₀*J ≤ -M.centredSum μ ω := region3_negative_tail M hA hb center hw
    exact H.trans (neg_le_abs _)
  by_cases hJ : J=0
  · have hJ' : (J:ℝ)=0 := by exact_mod_cast hJ
    have H : ENNReal.ofReal (2*Real.exp (-(M.pMin^2*M.h₀^2*J)/
        (2*M.α^2*P*Mbar^2*Bbar^2)))=2 := by
      rw [hJ']
      norm_num
    rw [H]
    exact (measure_mono (μ := μ) (Set.subset_univ _)).trans (by rw [measure_univ]; norm_num)
  let δ := (1/M.α)*M.pMin*M.h₀*(J:ℝ)
  have ha := one_le_α_of_nonempty M hA hJ
  have hα : 0 < M.α := lt_of_lt_of_le zero_lt_one ha
  have hp := pMin_nonneg M hA hb
  have h0 := hA.h₀_nonneg
  have hD : 0 ≤ δ := by dsimp [δ]; positivity
  have hinv : 1/M.α ≤ 1 := (div_le_one hα).mpr ha
  have hδle : δ ≤ M.pMin*M.h₀*J := by
    dsimp [δ]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hp)
        hA.h₀_nonneg) (Nat.cast_nonneg J))
  calc
    _ ≤ μ {ω | δ ≤ |M.centredSum μ ω|} :=
      measure_mono (fun _ hw => hδle.trans hw)
    _ ≤ ENNReal.ofReal (2*Real.exp (-δ^2/(2*J*P*Mbar^2*Bbar^2))) :=
      (absolute_hoeffding M hA δ hD).trans (ENNReal.ofReal_le_ofReal (coarse_hoeffding_rhs M hA δ))
    _ = _ := by
      dsimp [δ]
      rw [normalized_exponent]

#print axioms region3_negative_tail
#print axioms normalized_exponent
#print axioms A22_from_center
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [hprob : IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

theorem region1_positive_tail
    (center : ∀ ω, M.centredSum μ ω = (∑ j,M.baseStock j ω) - M.taOrder μ)
    (a16 : ∀ᵐ ω ∂μ, 1/M.α*M.pMin*M.hMin*J ≤ ∑ j,(M.mMin ω-M.h₀)*M.r j ω) :
    M.region1 μ ≤ᵐ[μ] {ω | 1/M.α*M.pMin*M.hMin*J ≤ M.centredSum μ ω} := by
  filter_upwards [a16] with ω hA16
  intro hω
  have E : (∑ j,(M.sEch j ω-M.mMin ω*M.r j ω)) =
      (∑ j,M.baseStock j ω) - ∑ j,(M.mMin ω-M.h₀)*M.r j ω := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold Model.sEch
    ring
  change M.taOrder μ ≤ ∑ j,(M.sEch j ω-M.mMin ω*M.r j ω) at hω
  rw [E] at hω
  change 1/M.α*M.pMin*M.hMin*J ≤ M.centredSum μ ω
  rw [center ω]
  linarith only [hω,hA16]

theorem region2_complement :
    (M.region2 μ)ᶜ = M.region1 μ ∪ M.region3 μ := by
  ext ω
  change (¬ ((∑ j,(M.sEch j ω-M.mMin ω*M.r j ω)) < M.taOrder μ ∧
    M.taOrder μ < ∑ j,M.sEch j ω)) ↔
      (M.taOrder μ ≤ ∑ j,(M.sEch j ω-M.mMin ω*M.r j ω)) ∨
      (∑ j,M.sEch j ω) ≤ M.taOrder μ
  rw [not_and_or]
  simp only [not_lt]

include hA hb hprob in
theorem A31_from_center_and_A16
    (center : ∀ ω, M.centredSum μ ω = (∑ j,M.baseStock j ω) - M.taOrder μ)
    (a16 : ∀ᵐ ω ∂μ, 1/M.α*M.pMin*M.hMin*J ≤ ∑ j,(M.mMin ω-M.h₀)*M.r j ω) :
    1 - 2*Real.exp (-(M.pMin^2*M.h₀^2*J)/(2*M.α^2*P*Mbar^2*Bbar^2))
       ≤ μ.real (M.region2 μ) := by
  by_cases hJ : J=0
  · have H : 0 ≤ μ.real (M.region2 μ) := measureReal_nonneg
    have hJ' : (J:ℝ)=0 := by exact_mod_cast hJ
    have E : 1-2*Real.exp (-(M.pMin^2*M.h₀^2*J)/(2*M.α^2*P*Mbar^2*Bbar^2)) = -1 := by
      rw [hJ']
      norm_num
    rw [E]
    linarith
  have hα₁ := one_le_α_of_nonempty M hA hJ
  have hα : 0 < M.α := lt_of_lt_of_le zero_lt_one hα₁
  have hp := pMin_nonneg M hA hb
  have h0 := hA.h₀_nonneg
  have hh := h₀_le_hMin_of_nonempty M hA hJ
  let δ := (1/M.α)*M.pMin*M.h₀*(J:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have h1 : δ ≤ 1/M.α*M.pMin*M.hMin*J := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (Nat.cast_nonneg J)
  have h3 : δ ≤ M.pMin*M.h₀*J := by
    dsimp [δ]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((div_le_one hα).mpr hα₁) hp) hA.h₀_nonneg) (Nat.cast_nonneg J))
  let S : Set Ω := {ω | δ ≤ |M.centredSum μ ω|}
  have hsub : (M.region2 μ)ᶜ ≤ᵐ[μ] S := by
    filter_upwards [region1_positive_tail M center a16] with ω h1w
    intro hω
    change ω ∈ (M.region2 μ)ᶜ at hω
    rw [region2_complement (μ := μ) M] at hω
    change δ ≤ |M.centredSum μ ω|
    rcases hω with ha | hb'
    · have H : 1/M.α*M.pMin*M.hMin*J ≤ M.centredSum μ ω := h1w ha
      exact h1.trans (H.trans (le_abs_self _))
    · have H : M.pMin*M.h₀*J ≤ -M.centredSum μ ω := region3_negative_tail M hA hb center hb'
      exact h3.trans (H.trans (neg_le_abs _))
  have hs : μ.real ((M.region2 μ)ᶜ) ≤ μ.real S :=
    ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono_ae hsub)
  have hsCoeff : μ S ≤ ENNReal.ofReal (2*Real.exp (-δ^2/(2*J*P*Mbar^2*Bbar^2))) :=
    (absolute_hoeffding M hA δ hδ).trans (ENNReal.ofReal_le_ofReal (coarse_hoeffding_rhs M hA δ))
  have hsR : μ.real S ≤ 2*Real.exp (-δ^2/(2*J*P*Mbar^2*Bbar^2)) := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsCoeff
    rwa [ENNReal.toReal_ofReal (by positivity)] at H
  have hu : 1 ≤ μ.real (M.region2 μ) + μ.real ((M.region2 μ)ᶜ) := by
    simpa [Set.union_compl_self,measureReal_def] using measureReal_union_le (μ := μ) (M.region2 μ) (M.region2 μ)ᶜ
  have E : -δ^2/(2*J*P*Mbar^2*Bbar^2)=-(M.pMin^2*M.h₀^2*J)/(2*M.α^2*P*Mbar^2*Bbar^2) := by
    dsimp [δ]
    exact normalized_exponent _ _ _ _ _ _ _
  rw [E] at hsR
  linarith only [hs,hsR,hu]

#print axioms region1_positive_tail
#print axioms A31_from_center_and_A16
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


open MeasureTheory ProbabilityTheory TaylorInv
open scoped BigOperators

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) :
    1 - 2 * Real.exp (-(M.pMin ^ 2 * M.h₀ ^ 2 * J) / (2 * M.α ^ 2 * P * Mbar ^ 2 * Bbar ^ 2))
      ≤ μ.real (M.region2 μ) :=
  A31_from_center_and_A16 M hA hb (stock_sum_centering M hA hb) (A16_all M hA hb)

#print axioms solution
