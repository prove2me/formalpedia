-- Prove2me | solution 1 for TaylorInv.ta_minus_af_bounded
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:36:57.527738+00:00
-- url     : https://prove2.me/submissions/dc15caba-2bf6-4b3e-9866-56e332a24abe

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies
import Definitions.hex_d2.hex_45.Def_TaylorInv_InClass
open scoped BigOperators

namespace WaterFill

variable {V : Type*} [Fintype V]

noncomputable def clipped (c r : V → ℝ) (lam : ℝ) (v : V) : ℝ :=
  max 0 (c v - lam*r v)

noncomputable def loss (c r z : V → ℝ) : ℝ :=
  ∑ v, (z v - c v)^2 / (2*r v)

theorem one_term (c r lam z : ℝ) (hr : 0 < r) (hz : 0 ≤ z) :
    let x := max 0 (c-lam*r)
    (z-c)^2/(2*r) - (x-c)^2/(2*r) ≥ (z-x)^2/(2*r) - lam*(z-x) := by
  let x := max 0 (c-lam*r)
  change (z-x)^2/(2*r) - lam*(z-x) ≤ (z-c)^2/(2*r) - (x-c)^2/(2*r)
  have E : (z-c)^2/(2*r) - (x-c)^2/(2*r) =
      (z-x)^2/(2*r) + ((x-c)/r)*(z-x) := by
    field_simp [hr.ne'] <;> ring
  rw [E]
  by_cases h : 0 ≤ c-lam*r
  · have hx : x=c-lam*r := max_eq_right h
    have H : (x-c)/r = -lam := by rw [hx]; field_simp [hr.ne'] <;> ring
    rw [H]
    ring_nf
    exact le_rfl
  · have hx : x=0 := max_eq_left (le_of_not_ge h)
    have H : -lam≤(x-c)/r := by
      apply (le_div_iff₀ hr).mpr
      rw [hx]
      linarith only [lt_of_not_ge h]
    have hn : 0 ≤ z-x := by simpa [hx] using hz
    have K := mul_le_mul_of_nonneg_right H hn
    linarith only [K]

theorem loss_gap (c r : V → ℝ) (hr : ∀ v, 0 < r v) (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    (∑ v, (z v-clipped c r lam v)^2/(2*r v)) ≤
      loss c r z - loss c r (clipped c r lam) := by
  let x := clipped c r lam
  change (∑ v, (z v-x v)^2/(2*r v)) ≤ loss c r z - loss c r x
  have E : 0 ≤ -(lam*((∑ v,z v) - ∑ v,x v)) := by
    rcases hbind with H | H
    · simp [H]
    · change ∑ v,x v=cap at H
      rw [H]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hcap))
  calc
    _ ≤ (∑ v, (z v-x v)^2/(2*r v)) - lam*((∑ v,z v)-(∑ v,x v)) := by linarith
    _ = ∑ v, ((z v-x v)^2/(2*r v) - lam*(z v-x v)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ v, ((z v-c v)^2/(2*r v) - (x v-c v)^2/(2*r v)) :=
      Finset.sum_le_sum (fun v _ => one_term (c v) (r v) lam (z v) (hr v) (hz v))
    _ = _ := by simp only [loss,Finset.sum_sub_distrib]

theorem clipped_minimizes_uniquely (c r : V → ℝ) (hr : ∀ v, 0 < r v)
    (lam cap : ℝ) (hlam : 0 ≤ lam) (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    loss c r (clipped c r lam) ≤ loss c r z ∧
      (loss c r z ≤ loss c r (clipped c r lam) → z=clipped c r lam) := by
  let x := clipped c r lam
  change loss c r x ≤ loss c r z ∧ (loss c r z ≤ loss c r x → z=x)
  have E := loss_gap c r hr lam cap hlam hbind z hz hcap
  have hnon (v : V) : 0 ≤ (z v-x v)^2/(2*r v) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hr v).le)
  have H := Finset.sum_nonneg (fun v _ => hnon v) |>.trans E
  refine ⟨sub_nonneg.mp H,?_⟩
  intro hc
  funext v
  have S : (z v-x v)^2/(2*r v) ≤ ∑ i,(z i-x i)^2/(2*r i) :=
    Finset.single_le_sum (f := fun i : V => (z i-x i)^2/(2*r i))
      (fun i _ => hnon i) (Finset.mem_univ _)
  have H0 : (z v-x v)^2/(2*r v) ≤ 0 := (S.trans E).trans (sub_nonpos.mpr hc)
  have Hsq : (z v-x v)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    have Hn := (div_le_iff₀ (mul_pos (by norm_num) (hr v))).mp H0
    simpa using Hn
  exact sub_eq_zero.mp (by simpa [pow_two] using Hsq)

theorem exists_clipping_multiplier (c r : V → ℝ) (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 < r i)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (∑ v,clipped c r lam v)≤cap ∧
      (lam=0 ∨ (∑ v,clipped c r lam v)=cap) := by
  let F (lam : ℝ) := ∑ v,clipped c r lam v
  have hF0 : F 0 = ∑ v,c v := by
    simp [F,clipped,hc,max_eq_right]
  by_cases h : F 0 ≤ cap
  · exact ⟨0,le_rfl,h,Or.inl rfl⟩
  let L : ℝ := ∑ v,c v/r v
  have hL : 0 ≤ L := Finset.sum_nonneg (fun v _ => div_nonneg (hc v) (hr v).le)
  have hFL : F L = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have K : c v/r v ≤ L := Finset.single_le_sum (f := fun i : V => c i/r i)
      (fun i _ => div_nonneg (hc i) (hr i).le) (Finset.mem_univ _)
    exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ (hr v)).mp K))
  have C : Continuous F := by
    apply continuous_finset_sum
    intro i hi
    exact continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))
  have hc' : cap ∈ Set.Icc (F L) (F 0) := ⟨by simpa only [hFL] using hcap,le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨lam,hlam,hv⟩ := intermediate_value_Icc' hL C.continuousOn hc'
  exact ⟨lam,hlam.1,hv.le,Or.inr hv⟩

#print axioms clipped_minimizes_uniquely
#print axioms exists_clipping_multiplier
end WaterFill


open scoped BigOperators
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} (M : Model J P Ω) (ω : Ω)
variable (hb : ∀ j, 0 < M.b j+M.h' j)
variable (hd : ∀ j, 0 < M.densAtBase j ω)

include hb hd in
theorem allocation_r_pos (j : Fin J) : 0 < M.r j ω := by
  unfold Model.r
  exact one_div_pos.mpr (mul_pos (hb j) (hd j))

include hb hd in
theorem allocation_loss_diff (x y : Fin J → ℝ) :
    M.taylorObj x ω-M.taylorObj y ω =
      WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) x -
        WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) y := by
  unfold Model.taylorObj WaterFill.loss
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let k := (M.b j+M.h' j)*M.densAtBase j ω
  let s := M.baseStock j ω
  let a := M.h₀
  have hk : k ≠ 0 := (mul_pos (hb j) (hd j)).ne'
  change (-a*(x j-s)+k/2*(x j-s)^2) - (-a*(y j-s)+k/2*(y j-s)^2) =
    (x j-(s+a*(1/k)))^2/(2*(1/k)) - (y j-(s+a*(1/k)))^2/(2*(1/k))
  field_simp [hk] <;> ring

def IsTaylorMin (cap : ℝ) (x : Fin J → ℝ) : Prop :=
  x ∈ feasible cap ∧ ∀ z ∈ feasible cap, M.taylorObj x ω ≤ M.taylorObj z ω

include hb hd in
theorem allocation_certificate (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
    IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x) := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let x := WaterFill.clipped c r lam
  change IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x)
  have hfeas : x ∈ feasible cap := by
    refine ⟨fun i => le_max_left _ _,hc⟩
  have hr : ∀ j, 0<r j := allocation_r_pos M ω hb hd
  have key (z : Fin J → ℝ) (hz : z ∈ feasible cap) :=
    WaterFill.clipped_minimizes_uniquely c r hr lam cap hlam hbind z hz.1 hz.2
  have hmin : IsTaylorMin M ω cap x := by
    refine ⟨hfeas,?_⟩
    intro z hz
    have H := (key z hz).1
    have E := allocation_loss_diff M ω hb hd z x
    change WaterFill.loss c r x ≤ WaterFill.loss c r z at H
    change M.taylorObj z ω - M.taylorObj x ω = WaterFill.loss c r z - WaterFill.loss c r x at E
    linarith only [H,E]
  refine ⟨hmin,?_⟩
  intro y hy
  apply (key y hy.1).2
  have H := hy.2 x hfeas
  have E := allocation_loss_diff M ω hb hd y x
  change WaterFill.loss c r y ≤ WaterFill.loss c r x
  change M.taylorObj y ω - M.taylorObj x ω = WaterFill.loss c r y - WaterFill.loss c r x at E
  linarith only [H,E]

include hb hd in
theorem allocation_by_multiplier (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    M.taAlloc cap ω = fun j => max 0 (M.sEch j ω - lam*M.r j ω) := by
  let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hc hbind
  have hex : ∃ y, IsTaylorMin M ω cap y := ⟨x,H⟩
  change M.taAlloc cap ω = x
  apply U _
  exact Classical.epsilon_spec hex

include hb hd in
theorem allocation_exists_unique (hc : ∀ j, 0 ≤ M.sEch j ω) (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃! z : Fin J → ℝ, z ∈ feasible cap ∧ ∀ z' ∈ feasible cap, M.taylorObj z ω ≤ M.taylorObj z' ω := by
  obtain ⟨lam,hlam,hbnd,hs⟩ := WaterFill.exists_clipping_multiplier
    (fun j => M.sEch j ω) (fun j => M.r j ω) hc (allocation_r_pos M ω hb hd) cap hcap
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hbnd hs
  exact ⟨_,H,U⟩

#print axioms allocation_by_multiplier
#print axioms allocation_exists_unique
end TaylorInv

namespace TaylorInv

theorem allocation_sEch_nonneg {J P : ℕ} {Ω : Type*} (M : Model J P Ω) (ω : Ω)
    (hh₀ : 0 ≤ M.h₀) (hb : ∀ j, 0 < M.b j + M.h' j)
    (hd : ∀ j, 0 < M.densAtBase j ω) (hbase : ∀ j, 0 ≤ M.baseStock j ω) :
    ∀ j, 0 ≤ M.sEch j ω := by
  intro j
  unfold Model.sEch
  exact add_nonneg (hbase j) (mul_nonneg hh₀ (allocation_r_pos M ω hb hd j).le)

#print axioms allocation_sEch_nonneg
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

open scoped BigOperators

namespace WaterFill

variable {V : Type*} [Fintype V]

noncomputable def subsetLevel (c r : V → ℝ) (cap : ℝ) (A : Finset V) : ℝ :=
  ((∑ j ∈ A,c j)-cap)/(∑ j ∈ A,r j)

noncomputable def finiteMultiplier (c r : V → ℝ) (cap : ℝ) : ℝ :=
  ⨆ A : Finset V, subsetLevel c r cap A

theorem finiteMultiplier_certificate (c r : V → ℝ) (hr : ∀ j, 0<r j) (cap : ℝ) (hc : 0≤cap) :
    let lam := finiteMultiplier c r cap
    0 ≤ lam ∧ (∑ j,clipped c r lam j) ≤ cap ∧
      (lam=0 ∨ (∑ j,clipped c r lam j)=cap) := by
  classical
  let lam := finiteMultiplier c r cap
  have H (A : Finset V) : subsetLevel c r cap A ≤ lam :=
    le_ciSup (Set.finite_range (subsetLevel c r cap)).bddAbove A
  have hz : subsetLevel c r cap ∅ = 0 := by simp [subsetLevel]
  have hlam : 0 ≤ lam := by simpa only [hz] using H ∅
  have E (A : Finset V) :
      (∑ j ∈ A,(c j-lam*r j))= (∑ j ∈ A,c j) - lam*(∑ j ∈ A,r j) := by
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  have up (A : Finset V) : (∑ j ∈ A,(c j-lam*r j)) ≤ cap := by
    by_cases h : A.Nonempty
    · have hp : 0 < ∑ j ∈ A,r j := Finset.sum_pos (fun j _ => hr j) h
      have ha := (div_le_iff₀ hp).mp (H A)
      rw [E]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simpa using hc
  have included (A : Finset V) : (∑ j ∈ A,(c j-lam*r j)) ≤ ∑ j,clipped c r lam j := by
    calc
      _ ≤ ∑ j ∈ A,clipped c r lam j :=
        Finset.sum_le_sum (fun j _ => le_max_right _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_left _ _)
  let A := Finset.univ.filter (fun j => 0 ≤ c j-lam*r j)
  have EA : (∑ j,clipped c r lam j)=∑ j ∈ A,(c j-lam*r j) := by
    simp only [A,Finset.sum_filter,clipped]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ c j-lam*r j
    · rw [if_pos h,max_eq_right h]
    · rw [if_neg h,max_eq_left (le_of_not_ge h)]
  refine ⟨hlam, EA.le.trans (up A),?_⟩
  by_cases hzero : lam=0
  · exact Or.inl hzero
  · right
    obtain ⟨B,hB⟩ := exists_eq_ciSup_of_finite (f := subsetLevel c r cap)
    change subsetLevel c r cap B=lam at hB
    have hne : B.Nonempty := by
      by_contra! h
      rw [h,hz] at hB
      exact hzero hB.symm
    have hrB := Finset.sum_pos (fun j _ => hr j) hne
    have HB := (div_eq_iff hrB.ne').mp hB
    have hb : (∑ j ∈ B,(c j-lam*r j))=cap := by
      rw [E]
      linarith
    exact le_antisymm (EA.le.trans (up A)) (hb.symm.le.trans (included B))

#print axioms finiteMultiplier_certificate
end WaterFill

open MeasureTheory ProbabilityTheory

namespace TaylorInv

theorem allocation_as_measurable_formula {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j+M.h' j) (cap : ℝ) (hc : 0 ≤ cap) (j : Fin J) :
    Measurable (fun ω => M.taAlloc cap ω j) := by
  let c (ω : Ω) (i : Fin J) := M.sEch i ω
  let r (ω : Ω) (i : Fin J) := M.r i ω
  let lam (ω : Ω) := WaterFill.finiteMultiplier (c ω) (r ω) cap
  have E (ω : Ω) : M.taAlloc cap ω j = max 0 (c ω j-lam ω*r ω j) := by
    have hd (i : Fin J) : 0 < M.densAtBase i ω :=
      (hA.ℓ_pos i).trans_le (densAtBase_mem_bounds M hA hb i ω).1
    have hr : ∀ i, 0 < r ω i := allocation_r_pos M ω hb hd
    obtain ⟨hl,hs,ht⟩ := WaterFill.finiteMultiplier_certificate (c ω) (r ω) hr cap hc
    exact congrFun (allocation_by_multiplier M ω hb hd (lam ω) cap hl hs ht) j
  have shift (i : Fin J) : Measurable (M.meanShift i) := by
    unfold Model.meanShift
    exact measurable_const.add (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (hA.X_measurable i p))
  have base (i : Fin J) : Measurable (M.baseStock i) := by
    have F : M.baseStock i = fun ω => M.meanShift i ω + M.noiseQuantile i :=
      funext fun ω => (stock_support_and_shift M hA hb i ω).2
    rw [F]
    exact (shift i).add_const _
  have rho (i : Fin J) : Measurable (fun ω => r ω i) := by
    have H := (hA.f_measurable i).comp ((base i).sub (shift i))
    exact measurable_const.div (measurable_const.mul H)
  have cen (i : Fin J) : Measurable (fun ω => c ω i) :=
    (base i).add (measurable_const.mul (rho i))
  have L : Measurable lam := by
    apply Measurable.iSup
    intro A
    exact ((Finset.measurable_sum A fun i _ => cen i).sub_const cap).div
      (Finset.measurable_sum A fun i _ => rho i)
  simp_rw [E]
  exact measurable_const.max ((cen j).sub (L.mul (rho j)))

#print axioms allocation_as_measurable_formula
end TaylorInv

namespace TaylorInv

theorem allocation_in_full_active_interval {J P : ℕ} {Ω : Type*}
    (M : Model J P Ω) (ω : Ω) (hJ : 0 < J)
    (hb : ∀ j, 0 < M.b j + M.h' j) (hd : ∀ j, 0 < M.densAtBase j ω)
    (cap : ℝ)
    (hlo : (∑ j, (M.sEch j ω - M.mMin ω * M.r j ω)) < cap)
    (hhi : cap < ∑ j, M.sEch j ω) :
    M.taAlloc cap ω = fun j =>
      M.baseStock j ω - ((∑ i, M.baseStock i ω) - cap) / (∑ i, M.r i ω) * M.r j ω := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let T := ∑ j, r j
  let C := ∑ j, c j
  let lam := (C-cap)/T
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have hr : ∀ j, 0 < r j := allocation_r_pos M ω hb hd
  have hT : 0 < T := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have hlo' : C - M.mMin ω * T < cap := by
    change (∑ j, (c j - M.mMin ω * r j)) < cap at hlo
    simpa [C,T,Finset.sum_sub_distrib,Finset.mul_sum] using hlo
  have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hhi.le) hT.le
  have hlammin : lam < M.mMin ω :=
    (div_lt_iff₀ hT).mpr (by linarith only [hlo'])
  have hmin (j) : M.mMin ω ≤ M.m j ω :=
    ciInf_le (Set.finite_range (fun j => M.m j ω)).bddBelow j
  have hel (j) : 0 ≤ c j - lam*r j := by
    rw [sub_nonneg]
    exact (le_div_iff₀ (hr j)).mp (hlammin.le.trans (hmin j))
  have hs : (∑ j, WaterFill.clipped c r lam j) = cap := by
    simp only [WaterFill.clipped,max_eq_right (hel _),Finset.sum_sub_distrib,← Finset.mul_sum]
    change C - lam*T = cap
    dsimp [lam]
    field_simp [hT.ne']
    <;> ring
  have E := allocation_by_multiplier M ω hb hd lam cap hlam hs.le (Or.inr hs)
  rw [E]
  funext j
  rw [max_eq_right (hel j)]
  change c j - lam*r j = _
  have E' : C = (∑ i, M.baseStock i ω) + M.h₀*T := by
    simp [C,c,Model.sEch,Finset.sum_add_distrib,Finset.mul_sum,T,r]
  change M.baseStock j ω + M.h₀*r j - (C-cap)/T*r j = _
  rw [E']
  change _ = M.baseStock j ω - ((∑ i,M.baseStock i ω)-cap)/T*r j
  field_simp [hT.ne']
  <;> ring

#print axioms allocation_in_full_active_interval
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

namespace TaylorInv

theorem allocation_box {J P : ℕ} {Ω : Type*}
    (M : Model J P Ω) (ω : Ω)
    (hb : ∀ j, 0 < M.b j+M.h' j) (hd : ∀ j, 0 < M.densAtBase j ω)
    (cap : ℝ) (hc : 0 ≤ cap) :
    M.taAlloc cap ω ∈ feasible cap ∧ ∀ j,M.taAlloc cap ω j ≤ max 0 (M.sEch j ω) := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let lam := WaterFill.finiteMultiplier c r cap
  have hr : ∀ j, 0 < r j := allocation_r_pos M ω hb hd
  obtain ⟨hl,hs,hh⟩ := WaterFill.finiteMultiplier_certificate c r hr cap hc
  change 0 ≤ lam at hl
  have H := allocation_by_multiplier M ω hb hd lam cap hl hs hh
  rw [H]
  refine ⟨⟨fun _ => le_max_left _ _,hs⟩,?_⟩
  intro j
  exact max_le_max_left _ (sub_le_self _ (mul_nonneg hl (hr j).le))

theorem ta_region3_unclipped {J P : ℕ} {Ω : Type*}
    (M : Model J P Ω) (ω : Ω)
    (hb : ∀ j, 0 < M.b j+M.h' j) (hd : ∀ j, 0 < M.densAtBase j ω)
    (h0 : 0 ≤ M.h₀) (hbase : ∀ j, 0 ≤ M.baseStock j ω)
    (cap : ℝ) (hcap : (∑ j,M.sEch j ω) ≤ cap) :
    M.taAlloc cap ω = fun j => M.sEch j ω := by
  have hc := allocation_sEch_nonneg M ω h0 hb hd hbase
  have E : ∀ j, WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) 0 j = M.sEch j ω := by
    intro j
    simp [WaterFill.clipped,max_eq_right (hc j)]
  have hs : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) 0 j) ≤ cap := by
    simpa only [E] using hcap
  have Ha := allocation_by_multiplier M ω hb hd 0 cap le_rfl hs (Or.inl rfl)
  simpa [max_eq_right (hc _)] using Ha

theorem ta_off_region_one {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j+M.h' j) (hJ : 0<J) (ω : Ω) (hbase : ∀ j, 0 ≤ M.baseStock j ω)
    (hω : ω ∉ M.region1 μ) :
    let T := ∑ j,M.r j ω
    let x := M.taAlloc (M.taOrder μ) ω
    (∀ j, |x j-M.baseStock j ω| ≤ |M.centredSum μ ω|/T*M.r j ω) ∧
    M.h₀*(M.taOrder μ-∑ j,x j) ≤ (M.centredSum μ ω)^2/T := by
  let T := ∑ j,M.r j ω
  let C := ∑ j,M.sEch j ω
  let S := M.centredSum μ ω
  let cap := M.taOrder μ
  let x := M.taAlloc cap ω
  change (∀ j, |x j-M.baseStock j ω| ≤ |S|/T*M.r j ω) ∧ M.h₀*(cap-∑ j,x j) ≤ S^2/T
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have hd (j : Fin J) := (hA.ℓ_pos j).trans_le (densAtBase_mem_bounds M hA hb j ω).1
  have hr (j : Fin J) := allocation_r_pos M ω hb hd j
  have hT : 0 < T := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have hc : S = (∑ j,M.baseStock j ω)-cap := stock_sum_centering M hA hb ω
  by_cases H : cap < C
  · have hlo : (∑ j,(M.sEch j ω-M.mMin ω*M.r j ω))<cap := lt_of_not_ge hω
    have Hx := allocation_in_full_active_interval M ω hJ hb hd cap hlo H
    change x = _ at Hx
    rw [← hc] at Hx
    have Hsum : (∑ j,x j)=cap := by
      rw [Hx]
      simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
      change (∑ j,M.baseStock j ω) - S/T*T = cap
      rw [div_mul_cancel₀ _ hT.ne',hc]
      ring
    constructor
    · intro j
      rw [Hx]
      dsimp
      rw [show M.baseStock j ω-S/T*M.r j ω-M.baseStock j ω= -(S/T*M.r j ω) by ring,
        abs_neg,abs_mul,abs_div,abs_of_pos hT,abs_of_pos (hr j)]
    · rw [Hsum,sub_self,mul_zero]
      exact div_nonneg (sq_nonneg _) hT.le
  · have hcap : C ≤ cap := le_of_not_gt H
    have Hx := ta_region3_unclipped M ω hb hd hA.h₀_nonneg hbase cap hcap
    change x = _ at Hx
    have E : C = (∑ j,M.baseStock j ω)+M.h₀*T := by
      dsimp [C,T]
      simp only [Model.sEch,Finset.sum_add_distrib,Finset.mul_sum]
    have hL : M.h₀*T ≤ -S := by linarith only [hcap,E,hc]
    have hn : 0 ≤ -S := (mul_nonneg hA.h₀_nonneg hT.le).trans hL
    have hs : |S| = -S := abs_of_nonpos (neg_nonneg.mp hn)
    have hh : M.h₀ ≤ |S|/T := by rw [hs]; exact (le_div_iff₀ hT).mpr hL
    constructor
    · intro j
      rw [Hx]
      dsimp [Model.sEch]
      rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hA.h₀_nonneg (hr j).le)]
      exact mul_le_mul_of_nonneg_right hh (hr j).le
    · rw [Hx]
      change M.h₀*(cap-C)≤S^2/T
      have hcap' : cap-C ≤ |S| := by
        rw [hs]
        linarith only [E,hc,mul_nonneg hA.h₀_nonneg hT.le]
      calc
        _ ≤ M.h₀*|S| := mul_le_mul_of_nonneg_left hcap' hA.h₀_nonneg
        _ ≤ (|S|/T)*|S| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        _ = _ := by rw [div_mul_eq_mul_div,← sq, sq_abs]

#print axioms allocation_box
#print axioms ta_region3_unclipped
#print axioms ta_off_region_one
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
open scoped ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem newsvendor_uniform_lower (l u : ℝ) (hl : 0 ≤ l) (hu : 0 < u)
    (j : Fin J) (hlj : l ≤ M.h' j) (huj : M.u j ≤ u) (ω : Ω) (z : ℝ) :
    l/(8*u) ≤ M.newsvendor j ω z := by
  let c := M.meanShift j ω
  let d := 1/(4*u)
  let a := z-c-d
  let b := z-c+d
  let S := Set.Icc a b
  let f := M.f j
  let g (e : ℝ) := M.h' j * max (z-(c+e)) 0 + M.b j * max (c+e-z) 0
  have hd : 0 < d := by dsimp [d]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hS : MeasurableSet S := measurableSet_Icc
  have hFin : volume S ≠ ⊤ := by simp [S,Real.volume_Icc]
  have hf : Integrable f := density_integrable M hA j
  have hg : Integrable (fun e => g e*f e) := mul_density_integrable M hA j _ (by unfold g; fun_prop)
  have HB : (∫ e in S,f e) ≤ 1/2 := by
    calc
      _ ≤ ∫ _ in S,u := integral_mono hf.integrableOn (integrableOn_const hFin)
        (fun e => (density_le_uniform M hA j e).trans huj)
      _ = (b-a)*u := by
        simp [S,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul]
      _ = 1/2 := by dsimp [a,b,d]; field_simp [hu.ne']; ring
  have HC : 1/2 ≤ ∫ e in Sᶜ,f e := by
    have H := integral_add_compl hS hf
    change (∫ e in S,f e) + (∫ e in Sᶜ,f e) = ∫ e,M.f j e at H
    rw [hA.f_integral j] at H
    linarith
  have Hge (e : ℝ) : l*|z-(c+e)| ≤ g e := by
    have w : l ≤ M.b j := hlj.trans (hA.h'_le_b j j)
    by_cases hz : 0 ≤ z-(c+e)
    · rw [abs_of_nonneg hz]
      unfold g
      rw [max_eq_left hz,max_eq_right (by linarith : c+e-z ≤ 0)]
      simpa using mul_le_mul_of_nonneg_right hlj hz
    · have h : 0 ≤ c+e-z := by linarith only [lt_of_not_ge hz]
      rw [abs_of_nonpos (le_of_not_ge hz),show -(z-(c+e))=c+e-z by ring]
      unfold g
      simp only [max_eq_left h,max_eq_right (le_of_not_ge hz),mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right w h
  have Hout (e : ℝ) (he : e ∈ Sᶜ) : d ≤ |z-(c+e)| := by
    change ¬ (a ≤ e ∧ e ≤ b) at he
    push_neg at he
    by_cases h : a ≤ e
    · have he' := he h
      have E : d ≤ -(z-(c+e)) := by dsimp [b] at he'; linarith
      exact E.trans (neg_le_abs _)
    · exact (show d ≤ z-(c+e) by dsimp [a] at h; linarith only [lt_of_not_ge h]).trans (le_abs_self _)
  have Hpt (e : ℝ) : (Sᶜ.indicator (fun x => l*d*f x)) e ≤ g e*f e := by
    have hfe := density_nonnegative M hA j e
    by_cases he : e ∈ Sᶜ
    · rw [Set.indicator_of_mem he]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Hout e he) hl).trans (Hge e)) hfe
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg ((mul_nonneg hl (abs_nonneg _)).trans (Hge e)) hfe
  have Hi : Integrable (Sᶜ.indicator (fun x => l*d*f x)) :=
    (hf.const_mul (l*d)).integrableOn.integrable_indicator hS.compl
  calc
    _ = l*d*(1/2) := by dsimp [d]; field_simp [hu.ne']; ring
    _ ≤ l*d*(∫ e in Sᶜ,f e) := mul_le_mul_of_nonneg_left HC (mul_nonneg hl hd.le)
    _ = ∫ e,(Sᶜ.indicator (fun x => l*d*f x)) e := by
      rw [integral_indicator hS.compl,integral_const_mul]
    _ ≤ _ := integral_mono Hi hg Hpt

include hA in
theorem optCostGiven_uniform_lower (l u : ℝ) (hl : 0 ≤ l) (hu : 0 < u)
    (hlj : ∀ j, l ≤ M.h' j) (huj : ∀ j, M.u j ≤ u)
    (cap : ℝ) (hc : 0 ≤ cap) (ω : Ω) :
    (J:ℝ)*(l/(8*u)) ≤ M.optCostGiven cap ω := by
  letI : Nonempty {z : Fin J → ℝ // z ∈ feasible cap} :=
    ⟨⟨fun _ => 0,fun _ => le_rfl,by simpa using hc⟩⟩
  apply le_ciInf
  intro z
  have hf := z.2.2
  have H : 0 ≤ M.h₀*(cap-∑ j,z.1 j) := mul_nonneg hA.h₀_nonneg (sub_nonneg.mpr hf)
  exact le_add_of_nonneg_left H |>.trans' (by
    calc
      _ = ∑ _ : Fin J,l/(8*u) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => newsvendor_uniform_lower M hA l u hl hu j (hlj j) (huj j) ω (z.1 j)))

#print axioms newsvendor_uniform_lower
#print axioms optCostGiven_uniform_lower
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hC : M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar)
variable (hh : 0 < hlow) (hℓ : 0 < ℓlow)
variable (hℓu : ℓlow ≤ ubar) (hhb : hlow ≤ bbar)

noncomputable def lowerW (B U : ℝ) : ℝ := 1/(2*B*U)
noncomputable def upperW (H L : ℝ) : ℝ := 1/(2*H*L)

include hC hh in
theorem retail_sum_pos (j : Fin J) : 0 < M.b j+M.h' j := by
  have H := hC.h'_mem j
  have G := hC.b_mem j
  linarith

include hC hh hℓ hℓu hhb in
theorem retail_weights (ω : Ω) (j : Fin J) :
    lowerW bbar ubar ≤ M.pc j ∧ M.pc j ≤ M.r j ω ∧ M.r j ω ≤ upperW hlow ℓlow := by
  have A := hC.assumptions
  have hq := retail_sum_pos M hC hh j
  have hu : 0 < M.u j := (A.ℓ_pos j).trans_le (A.ℓ_le_u j)
  have hB := hh.trans_le hhb
  have hU := hℓ.trans_le hℓu
  have hr := densAtBase_mem_bounds M A (retail_sum_pos M hC hh) j ω
  have hd := (A.ℓ_pos j).trans_le hr.1
  have Hq : M.b j+M.h' j ≤ 2*bbar := by linarith [(hC.b_mem j).2,(hC.h'_mem j).2,(hC.b_mem j).1]
  have Lq : 2*hlow ≤ M.b j+M.h' j := by linarith [(hC.b_mem j).1,(hC.h'_mem j).1,(hC.h'_mem j).2]
  unfold lowerW upperW Model.pc Model.r
  refine ⟨?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (mul_pos hq hu)
      (mul_le_mul Hq (hC.u_le j) hu.le (by positivity))
  · exact one_div_le_one_div_of_le (mul_pos hq hd)
      (mul_le_mul_of_nonneg_left hr.2 hq.le)
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul Lq ((hC.ℓ_ge j).trans hr.1) hℓ.le hq.le)

include hC hh hℓ hℓu hhb in
theorem uniform_weight_sum (ω : Ω) :
    (J:ℝ)*lowerW bbar ubar ≤ ∑ j,M.r j ω := by
  calc
    _ = ∑ _j : Fin J, lowerW bbar ubar := by simp
    _ ≤ _ := Finset.sum_le_sum (fun j _ =>
      let H := retail_weights M hC hh hℓ hℓu hhb ω j
      H.1.trans H.2.1)

include hC hℓ hℓu in
theorem uniform_alpha_upper (hJ : 0<J) : M.α ≤ ubar/ℓlow := by
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  apply ciSup_le
  intro j
  have hU := hℓ.trans_le hℓu
  exact (div_le_div_of_nonneg_right (hC.u_le j) (hC.assumptions.ℓ_pos j).le).trans
    (div_le_div_of_nonneg_left hU.le hℓ (hC.ℓ_ge j))

include hC hh hℓ hℓu hhb in
theorem ta_uniform_gap_good [IsProbabilityMeasure μ] (hJ : 0<J) (ω : Ω)
    (hbase : ∀ j, 0 ≤ M.baseStock j ω) (hgood : ω ∉ M.region1 μ) :
    let L := lowerW bbar ubar
    let R := upperW hlow ℓlow
    (∀ j, |M.taAlloc (M.taOrder μ) ω j-M.baseStock j ω|
      ≤ R/L * (|M.centredSum μ ω|/J)) ∧
    M.costTAGiven μ ω - M.costAFGiven ω ≤
      (1/L + (R/L)^2/(2*L)) * ((M.centredSum μ ω)^2/J) := by
  let L := lowerW bbar ubar
  let R := upperW hlow ℓlow
  let x := M.taAlloc (M.taOrder μ) ω
  let s := fun j => M.baseStock j ω
  let S := M.centredSum μ ω
  let T := ∑ j,M.r j ω
  have hL : 0<L := by dsimp [L,lowerW]; exact div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (hh.trans_le hhb)) (hℓ.trans_le hℓu))
  have hR : 0<R := by dsimp [R,upperW]; positivity
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hLJ : 0 < (J:ℝ)*L := mul_pos hJ' hL
  have hT := uniform_weight_sum M hC hh hℓ hℓu hhb ω
  change (J:ℝ)*L≤T at hT
  have H := ta_off_region_one M hC.assumptions (retail_sum_pos M hC hh) hJ ω hbase hgood
  change (∀ j, |x j-s j|≤|S|/T*M.r j ω) ∧ M.h₀*(M.taOrder μ-∑ j,x j)≤S^2/T at H
  have hx (j : Fin J) : |x j-s j| ≤ R/L*(|S|/J) := by
    refine (H.1 j).trans ?_
    have hr := retail_weights M hC hh hℓ hℓu hhb ω j
    have hr0 : 0 ≤ M.r j ω := hL.le.trans (hr.1.trans hr.2.1)
    calc
      _ ≤ (|S|/((J:ℝ)*L))*R := mul_le_mul
        (div_le_div_of_nonneg_left (abs_nonneg _) hLJ hT) hr.2.2 hr0
        (div_nonneg (abs_nonneg _) hLJ.le)
      _ = _ := by field_simp [hJ'.ne',hL.ne'] <;> ring
  refine ⟨hx,?_⟩
  let U := R/L*(|S|/J)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hQ (j : Fin J) : (x j-s j)^2/(2*M.pc j) ≤ U^2/(2*L) := by
    have hp : L ≤ M.pc j := (retail_weights M hC hh hℓ hℓu hhb ω j).1
    have hp0 : 0 < M.pc j := hL.trans_le hp
    have E : (x j-s j)^2≤U^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    exact (div_le_div_of_nonneg_right E (mul_nonneg (by norm_num) hp0.le)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) hL)
        (mul_le_mul_of_nonneg_left hp (by norm_num)))
  have hw : M.h₀*(M.taOrder μ-∑ j,x j) ≤ S^2/((J:ℝ)*L) :=
    H.2.trans (div_le_div_of_nonneg_left (sq_nonneg _) hLJ hT)
  have HE : M.costTAGiven μ ω - M.costAFGiven ω =
      M.h₀*(M.taOrder μ-∑ j,x j) + ∑ j,(M.newsvendor j ω (x j)-M.newsvendor j ω (s j)) := by
    unfold Model.costTAGiven Model.costAFGiven Model.cost
    simp only [sub_self,mul_zero,zero_add,Finset.sum_sub_distrib,x,s]
    ring
  rw [HE]
  calc
    _ ≤ S^2/((J:ℝ)*L)+ (J:ℝ)*(U^2/(2*L)) := by
      apply add_le_add hw
      calc
        _ ≤ ∑ _j : Fin J,U^2/(2*L) := Finset.sum_le_sum fun j _ =>
          (newsvendor_quadratic M hC.assumptions (retail_sum_pos M hC hh) j ω (x j)).2.trans (hQ j)
        _ = _ := by simp
    _ = _ := by
      change S^2/((J:ℝ)*L)+(J:ℝ)*(U^2/(2*L)) = (1/L+(R/L)^2/(2*L))*(S^2/J)
      dsimp only [U]
      rw [mul_pow,div_pow,div_pow,sq_abs]
      field_simp [hJ'.ne',hL.ne'] <;> ring

#print axioms retail_weights
#print axioms uniform_alpha_upper
#print axioms ta_uniform_gap_good
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hC : M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar)
variable (hh : 0 < hlow) (hℓ : 0 < ℓlow)
variable (hℓu : ℓlow ≤ ubar) (hhb : hlow ≤ bbar)

noncomputable def Lcost (l u : ℝ) : ℝ := l/(8*u)
noncomputable def Ucost (h B D : ℝ) : ℝ := (h+2*B)*max 0 D

include hC hh hℓ hℓu hhb in
theorem uniform_cost_integrables :
    (Integrable (M.costTAGiven μ) μ ∧ ∀ᵐ ω ∂μ, M.costTAGiven μ ω ≤ (J:ℝ)*Ucost h₀ bbar Dbar) ∧
    Integrable M.costAFGiven μ ∧
    ∀ cap : ℝ, 0 ≤ cap → Integrable (M.optCostGiven cap) μ := by
  let A := hC.assumptions
  have hb := retail_sum_pos M hC hh
  have hu := hℓ.trans_le hℓu
  have hB := hh.trans_le hhb
  have hbB (j : Fin J) := (hC.b_mem j).2
  have hhB (j : Fin J) := (hC.h'_mem j).2.trans ((hC.b_mem j).1.trans (hbB j))
  have hs := baseStock_ae_mem M A hb
  have hc := ta_order_bounds M A hb
  have hD : Dbar ≤ max 0 Dbar := le_max_right _ _
  have bound (z : ℝ) (hz : z ≤ J*Dbar) :
      (M.h₀+bbar)*z+bbar*J*Dbar ≤ (J:ℝ)*Ucost h₀ bbar Dbar := by
    have H := mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg J)))
      (add_nonneg A.h₀_nonneg hB.le)
    have H' := mul_le_mul_of_nonneg_left hD (mul_nonneg hB.le (Nat.cast_nonneg J))
    unfold Ucost
    rw [← hC.h₀_eq]
    nlinarith only [H,H']
  have hTA : ∀ᵐ ω ∂μ, M.costTAGiven μ ω ∈ Set.Icc 0 ((J:ℝ)*Ucost h₀ bbar Dbar) := by
    filter_upwards [A.demand_mem] with ω hw
    let cap := M.taOrder μ
    have hd (j : Fin J) : 0 < M.densAtBase j ω :=
      (A.ℓ_pos j).trans_le (densAtBase_mem_bounds M A hb j ω).1
    have Hf := (allocation_box M ω hb hd cap hc.1).1
    have H := cost_feasible_bounds M A bbar hB.le hbB hhB ω hw cap (M.taAlloc cap ω) Hf
    exact ⟨H.1,H.2.trans (bound cap hc.2)⟩
  have hAF : ∀ᵐ ω ∂μ, M.costAFGiven ω ∈ Set.Icc 0 ((J:ℝ)*Ucost h₀ bbar Dbar) := by
    filter_upwards [A.demand_mem,hs] with ω hw hω
    let cap := ∑ j,M.baseStock j ω
    have H := cost_feasible_bounds M A bbar hB.le hbB hhB ω hw cap (fun j => M.baseStock j ω)
      ⟨fun j => (hω j).1,le_rfl⟩
    have HB : cap ≤ (J:ℝ)*Dbar := by
      exact (Finset.sum_le_sum (fun j _ => (hω j).2)).trans_eq (by simp)
    exact ⟨H.1,H.2.trans (bound cap HB)⟩
  have mt : Measurable (M.costTAGiven μ) :=
    cost_measurable M A _ measurable_const _ (fun j => allocation_as_measurable_formula M A hb _ hc.1 j)
  have mf : Measurable M.costAFGiven :=
    cost_measurable M A _ (Finset.measurable_sum _ fun j _ => baseStock_measurable M A hb j)
      _ (fun j => baseStock_measurable M A hb j)
  refine ⟨⟨Integrable.of_mem_Icc _ _ mt.aemeasurable hTA,hTA.mono fun _ hw => hw.2⟩,
    Integrable.of_mem_Icc _ _ mf.aemeasurable hAF,?_⟩
  intro cap hcap
  have hOp : ∀ᵐ ω ∂μ, M.optCostGiven cap ω ∈ Set.Icc 0 ((M.h₀+bbar)*cap+bbar*(J:ℝ)*Dbar) := by
    filter_upwards [A.demand_mem] with ω hw
    let K := {z : Fin J → ℝ // z ∈ feasible cap}
    let F (z : K) := M.cost cap z.1 ω
    let z0 : K := ⟨fun _ => 0,fun _ => le_rfl,by simpa using hcap⟩
    letI : Nonempty K := ⟨z0⟩
    have H (z : K) := cost_feasible_bounds M A bbar hB.le hbB hhB ω hw cap z.1 z.2
    have hbd : BddBelow (Set.range F) := ⟨0,fun _ ⟨z,hz⟩ => hz ▸ (H z).1⟩
    exact ⟨le_ciInf fun z => (H z).1,(ciInf_le hbd z0).trans (H z0).2⟩
  exact Integrable.of_mem_Icc _ _ (optCostGiven_measurable M A cap hcap).aemeasurable hOp

include hC hh hℓ hℓu hhb in
theorem opt_expected_bounds :
    (J:ℝ)*Lcost hlow ubar ≤ M.costOPT μ ∧ M.costAF μ ≤ M.costOPT μ := by
  obtain ⟨_,hAF,hOpt⟩ := uniform_cost_integrables M hC hh hℓ hℓu hhb
  have A := hC.assumptions
  have hb := retail_sum_pos M hC hh
  have hu := hℓ.trans_le hℓu
  letI : Nonempty {cap : ℝ // 0 ≤ cap} := ⟨⟨0,le_rfl⟩⟩
  constructor
  · apply le_ciInf
    intro cap
    have H := integral_mono (integrable_const ((J:ℝ)*Lcost hlow ubar)) (hOpt cap.1 cap.2)
      (fun ω => optCostGiven_uniform_lower M A hlow ubar hh.le hu (fun j => (hC.h'_mem j).1)
        hC.u_le cap.1 cap.2 ω)
    simpa using H
  · apply le_ciInf
    intro cap
    exact integral_mono hAF (hOpt cap.1 cap.2) (fun ω => cost_af_pointwise_le_opt M A hb ω cap.1 cap.2)

include hC hh hℓ hℓu hhb in
theorem alloc_expected_abs_integrable (j : Fin J) :
    let R := upperW hlow ℓlow
    let U := max 0 Dbar+h₀*R
    Integrable (fun ω => |M.taAlloc (M.taOrder μ) ω j-M.baseStock j ω|) μ ∧
      (∫ ω, |M.taAlloc (M.taOrder μ) ω j-M.baseStock j ω| ∂μ) ≤ U := by
  let R := upperW hlow ℓlow
  let U := max 0 Dbar+h₀*R
  let A := hC.assumptions
  have hb := retail_sum_pos M hC hh
  have hc := ta_order_bounds M A hb
  have hM : Measurable (fun ω => |M.taAlloc (M.taOrder μ) ω j-M.baseStock j ω|) :=
    ((allocation_as_measurable_formula M A hb _ hc.1 j).sub (baseStock_measurable M A hb j)).abs
  have hB : ∀ᵐ ω ∂μ, |M.taAlloc (M.taOrder μ) ω j-M.baseStock j ω| ∈ Set.Icc 0 U := by
    filter_upwards [baseStock_ae_mem M A hb] with ω hw
    have hd (k : Fin J) : 0 < M.densAtBase k ω :=
      (A.ℓ_pos k).trans_le (densAtBase_mem_bounds M A hb k ω).1
    obtain ⟨hx,HB⟩ := allocation_box M ω hb hd _ hc.1
    have h0 := A.h₀_nonneg
    have hr := (retail_weights M hC hh hℓ hℓu hhb ω j).2.2
    have hb' : M.baseStock j ω ≤ max 0 Dbar := (hw j).2.trans (le_max_right _ _)
    have hU : 0 ≤ U := by dsimp [U,R,upperW]; rw [← hC.h₀_eq]; positivity
    have hm : M.sEch j ω ≤ U := by
      unfold Model.sEch
      dsimp [U]
      rw [← hC.h₀_eq]
      exact add_le_add hb' (mul_le_mul_of_nonneg_left hr h0)
    have hxb := (HB j).trans (max_le hU hm)
    have HS : M.baseStock j ω ≤ U := hb'.trans (le_add_of_nonneg_right (by
      dsimp [R,upperW]; rw [← hC.h₀_eq]; positivity))
    exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [HS,hx.1 j],by linarith only [hxb,(hw j).1]⟩⟩
  have hi := Integrable.of_mem_Icc _ _ hM.aemeasurable hB
  refine ⟨hi,?_⟩
  simpa using integral_mono_ae hi (integrable_const U) (hB.mono fun _ h => h.2)

#print axioms uniform_cost_integrables
#print axioms opt_expected_bounds
#print axioms alloc_expected_abs_integrable
end TaylorInv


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

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem centred_square_integral :
    (Integrable (fun ω => (M.centredSum μ ω)^2) μ) ∧
    (∫ ω, (M.centredSum μ ω)^2 ∂μ) =
      ∑ j, ∑ p, (M.β j p)^2 * variance (M.X j p) μ := by
  let V := Fin J × Fin P
  let X (q : V) := M.X q.1 q.2
  let b (q : V) := M.β q.1 q.2
  let Y (q : V) (ω : Ω) := b q * (X q ω - ∫ w, X q w ∂μ)
  have hX (q : V) : MemLp (X q) 2 μ := by
    refine memLp_of_bounded (a := -Mbar) (b := Mbar) ?_ (hA.X_measurable q.1 q.2).aestronglyMeasurable 2
    exact (hA.X_bound q.1 q.2).mono fun v hv => abs_le.mp hv
  have hY (q : V) : MemLp (Y q) 2 μ :=
    ((hX q).sub (memLp_const _)).const_mul _
  have E : M.centredSum μ = ∑ q, Y q := by
    funext w
    simp only [Finset.sum_apply]
    change M.centredSum μ w = ∑ q : Fin J × Fin P, Y q w
    rw [Fintype.sum_prod_type]
    rfl
  have hI (q : V) : (∫ w, Y q w ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_const_mul, integral_sub ((hX q).integrable (by norm_num)) (integrable_const _)]
    simp
  have hi : (∫ w, M.centredSum μ w ∂μ) = 0 := by
    rw [E]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun q _ => (hY q).integrable (by norm_num))]
    simp only [hI,Finset.sum_const_zero]
  have hZ : MemLp (M.centredSum μ) 2 μ := by
    rw [E]
    exact memLp_finsetSum' _ (fun q _ => hY q)
  refine ⟨hZ.integrable_sq,?_⟩
  have hind : iIndepFun Y μ :=
    hA.X_indep.comp (fun q y => b q*(y - ∫ w, X q w ∂μ))
      (fun q => measurable_const.mul (measurable_id.sub_const _))
  have hs : variance (∑ q, Y q) μ = ∑ q, variance (Y q) μ :=
    IndepFun.variance_sum (fun q _ => hY q)
      (fun i _ j _ hij => hind.indepFun hij)
  rw [← variance_of_integral_eq_zero hZ.aemeasurable hi, E, hs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  dsimp [Y,b,X]
  rw [variance_const_mul, variance_sub_const (hX (j,p)).aestronglyMeasurable]

#print axioms centred_square_integral
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TaylorInv

noncomputable def varianceProxy (P : ℕ) (B M : ℝ) : ℝ :=
  (P:ℝ)*(max 1 M)^2*(max 1 B)^2

theorem varianceProxy_pos {P : ℕ} (hP : 0<P) (B M : ℝ) : 0 < varianceProxy P B M := by
  unfold varianceProxy
  have H : (0:ℝ)<P := by exact_mod_cast hP
  exact mul_pos (mul_pos H (sq_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _))))
    (sq_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)))

noncomputable def regionCut (l u B H : ℝ) : ℝ := l/u * lowerW B u * H

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hC : M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar)
variable (hh : 0 < hlow) (hℓ : 0 < ℓlow)
variable (hℓu : ℓlow ≤ ubar) (hhb : hlow ≤ bbar)

include hC in
theorem uniform_centred_tail (a : ℝ) (ha : 0≤a) :
    μ {ω | a ≤ |M.centredSum μ ω|} ≤
      ENNReal.ofReal (2*Real.exp (-a^2/(2*(J:ℝ)*varianceProxy P Bbar Mbar))) := by
  let A := hC.assumptions
  let U := max 1 Mbar
  let B := max 1 Bbar
  have H : M.Assumptions Dbar ϵbar B U σbar μ :=
    { A with
      β_le := fun j p => (A.β_le j p).trans (le_max_right _ _)
      X_bound := fun j p => (A.X_bound j p).mono fun _ hw => hw.trans (le_max_right _ _) }
  refine (absolute_hoeffding M H a ha).trans (ENNReal.ofReal_le_ofReal ?_)
  have HA := coarse_hoeffding_rhs M H a
  convert HA using 2 <;> unfold varianceProxy U B <;> ring_nf

include hC hh hℓ hℓu hhb in
theorem region_one_uniform_implies_large (hJ : 0<J) :
    ∀ᵐ ω ∂μ, ω ∈ M.region1 μ →
      regionCut ℓlow ubar bbar hlow*(J:ℝ) ≤ |M.centredSum μ ω| := by
  have A := hC.assumptions
  have hb := retail_sum_pos M hC hh
  have hu := hℓ.trans_le hℓu
  have hL : 0 < lowerW bbar ubar := div_pos zero_lt_one
    (mul_pos (mul_pos (by norm_num) (hh.trans_le hhb)) hu)
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have hp : lowerW bbar ubar ≤ M.pMin := by
    apply le_ciInf
    intro j
    have huj : 0 < M.u j := (A.ℓ_pos j).trans_le (A.ℓ_le_u j)
    have hq : M.b j+M.h' j ≤ 2*bbar := by linarith [(hC.b_mem j).1,(hC.b_mem j).2,(hC.h'_mem j).2]
    exact one_div_le_one_div_of_le (mul_pos (hb j) huj)
      (mul_le_mul hq (hC.u_le j) huj.le (mul_nonneg (by norm_num) (hh.trans_le hhb).le))
  have hm : hlow ≤ M.hMin := le_ciInf (fun j => (hC.h'_mem j).1)
  have ha : 0 < M.α := zero_lt_one.trans_le (one_le_α_of_nonempty M A (Nat.ne_of_gt hJ))
  have Ha : ℓlow/ubar ≤ 1/M.α := by
    have K := one_div_le_one_div_of_le ha (uniform_alpha_upper M hC hℓ hℓu hJ)
    rwa [one_div_div] at K
  have HC : regionCut ℓlow ubar bbar hlow*(J:ℝ) ≤ 1/M.α*M.pMin*M.hMin*J := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg J)
    unfold regionCut
    exact mul_le_mul (mul_le_mul Ha hp hL.le (one_div_nonneg.mpr ha.le)) hm hh.le
      (mul_nonneg (one_div_nonneg.mpr ha.le) (hL.le.trans hp))
  have hA16 := A16_all M A hb
  filter_upwards [hA16] with ω hw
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
  have Hc := stock_sum_centering M A hb ω
  exact HC.trans ((show _ ≤ M.centredSum μ ω by linarith only [hω,hw,Hc]).trans (le_abs_self _))

theorem log_tail_threshold (V : ℝ) (hV : 0<V) (hJ : 0<J)
    (tail : ∀ a : ℝ, 0≤a → μ {ω | a ≤ |M.centredSum μ ω|} ≤
      ENNReal.ofReal (2*Real.exp (-a^2/(2*(J:ℝ)*V))))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    let a := Real.sqrt (2*(J:ℝ)*V*Real.log (2/δ))
    0 ≤ a ∧
    μ {ω | a < |M.centredSum μ ω|} ≤ ENNReal.ofReal δ ∧
    a^2 = 2*(J:ℝ)*V*Real.log (2/δ) := by
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  let R := 2*(J:ℝ)*V
  have hR : 0<R := by dsimp [R]; positivity
  have hlog : 0≤Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  let a := Real.sqrt (R*Real.log (2/δ))
  have ha := Real.sqrt_nonneg (R*Real.log (2/δ))
  have HA : a^2=R*Real.log (2/δ) := Real.sq_sqrt (mul_nonneg hR.le hlog)
  refine ⟨ha,?_,HA⟩
  have E : -a^2/(2*(J:ℝ)*V) = -Real.log (2/δ) := by
    change -a^2/R = _
    rw [HA]
    field_simp [hR.ne']
  have F : 2*Real.exp (-Real.log (2/δ)) = δ := by
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp [hδ.ne']
  change μ {ω | a < |M.centredSum μ ω|} ≤ _
  refine (measure_mono (show {ω | a < |M.centredSum μ ω|} ⊆ {ω | a ≤ |M.centredSum μ ω|} from
    by
      intro ω hw
      change a ≤ |M.centredSum μ ω|
      exact le_of_lt hw)).trans ?_
  simpa only [E,F] using tail a ha

#print axioms region_one_uniform_implies_large
#print axioms uniform_centred_tail
#print axioms log_tail_threshold
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hC : M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar)
variable (hh : 0 < hlow) (hℓ : 0 < ℓlow)
variable (hℓu : ℓlow ≤ ubar) (hhb : hlow ≤ bbar)

noncomputable def goodCoeff (L R : ℝ) : ℝ := 1/L+(R/L)^2/(2*L)
noncomputable def concentrationRate (d V : ℝ) : ℝ := d^2/(2*V)

include hC in
theorem centredSum_measurable_uniform : Measurable (M.centredSum μ) := by
  unfold Model.centredSum
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun p _ =>
    measurable_const.mul ((hC.assumptions.X_measurable j p).sub_const _)

include hC in
theorem centredSquare_coarse :
    (∫ ω, (M.centredSum μ ω)^2 ∂μ) ≤ (J:ℝ)*(P:ℝ)*Bbar^2*σbar^2 := by
  rw [(centred_square_integral M hC.assumptions).2]
  have H (j : Fin J) (p : Fin P) : (M.β j p)^2 * variance (M.X j p) μ ≤ Bbar^2 * σbar^2 := by
    have H := hC.assumptions.β_le j p
    have He : (M.β j p)^2 ≤ Bbar^2 :=
      by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    exact mul_le_mul He (hC.assumptions.X_variance j p) (variance_nonneg _ _) (sq_nonneg _)
  calc
    _ ≤ ∑ _j : Fin J, ∑ _p : Fin P, Bbar^2*σbar^2 :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun p _ => H j p))
    _ = _ := by simp; ring

include hC hh hℓ hℓu hhb in
theorem uniform_expected_gap (hJ : 0<J) (hP : 0<P) :
    let V := varianceProxy P Bbar Mbar
    let d := regionCut ℓlow ubar bbar hlow
    let κ := concentrationRate d V
    let L := lowerW bbar ubar
    let R := upperW hlow ℓlow
    let Q := goodCoeff L R
    let W := Ucost h₀ bbar Dbar
    M.costTA μ-M.costOPT μ ≤ Q*((P:ℝ)*Bbar^2*σbar^2)+2*W/κ := by
  let V := varianceProxy P Bbar Mbar
  let d := regionCut ℓlow ubar bbar hlow
  let κ := concentrationRate d V
  let L := lowerW bbar ubar
  let R := upperW hlow ℓlow
  let Q := goodCoeff L R
  let W := Ucost h₀ bbar Dbar
  change _ ≤ Q*((P:ℝ)*Bbar^2*σbar^2)+2*W/κ
  have hB := hh.trans_le hhb
  have hu := hℓ.trans_le hℓu
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hL : 0<L := by dsimp [L,lowerW]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,goodCoeff]; positivity
  have hW : 0 ≤ W := by
    dsimp [W,Ucost]
    rw [← hC.h₀_eq]
    exact mul_nonneg (add_nonneg hC.assumptions.h₀_nonneg (by positivity)) (le_max_left _ _)
  have hV := varianceProxy_pos hP Bbar Mbar
  have hd : 0<d := by dsimp [d,regionCut,lowerW]; positivity
  have hκ : 0<κ := div_pos (sq_pos_of_pos hd) (mul_pos (by norm_num) hV)
  let S := M.centredSum μ
  let E : Set Ω := {ω | d*(J:ℝ) ≤ |S ω|}
  have hE : MeasurableSet E := measurableSet_le measurable_const (centredSum_measurable_uniform M hC).abs
  obtain ⟨⟨hti,htu⟩,hafi,hOi⟩ := uniform_cost_integrables M hC hh hℓ hℓu hhb
  have haf : ∀ᵐ ω ∂μ, 0≤M.costAFGiven ω := by
    let A := hC.assumptions
    have hb := retail_sum_pos M hC hh
    filter_upwards [A.demand_mem,baseStock_ae_mem M A hb] with ω hw hs
    exact (cost_feasible_bounds M A bbar hB.le (fun j => (hC.b_mem j).2)
      (fun j => (hC.h'_mem j).2.trans ((hC.b_mem j).1.trans (hC.b_mem j).2)) ω hw
      _ _ ⟨fun j => (hs j).1,le_rfl⟩).1
  have htail : μ E ≤ ENNReal.ofReal (2*Real.exp (-κ*(J:ℝ))) := by
    have H := uniform_centred_tail M hC (d*(J:ℝ)) (mul_nonneg hd.le hJ'.le)
    have E' : -(d*(J:ℝ))^2/(2*(J:ℝ)*V) = -κ*(J:ℝ) := by
      dsimp [κ,concentrationRate]
      field_simp [hJ'.ne',hV.ne'] <;> ring
    change μ E ≤ ENNReal.ofReal (2*Real.exp (-(d*(J:ℝ))^2/(2*(J:ℝ)*V))) at H
    rwa [E'] at H
  have hμ : μ.real E ≤ 2*Real.exp (-κ*(J:ℝ)) := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal (by positivity)] at H
  let A (ω : Ω) : ℝ := (Q/(J:ℝ))*(S ω)^2
  let B (ω : Ω) : ℝ := E.indicator (fun _ => (J:ℝ)*W) ω
  have hAi : Integrable A μ := (centred_square_integral M hC.assumptions).1.const_mul _
  have hBi : Integrable B μ := (integrable_const ((J:ℝ)*W)).integrableOn.integrable_indicator hE
  have hpt : (fun ω => M.costTAGiven μ ω-M.costAFGiven ω) ≤ᵐ[μ] (fun ω => A ω+B ω) := by
    filter_upwards [region_one_uniform_implies_large M hC hh hℓ hℓu hhb hJ,
      baseStock_ae_mem M hC.assumptions (retail_sum_pos M hC hh),htu,haf] with ω H hs hta hfa
    by_cases hw : ω∈E
    · have hA0 : 0≤A ω := mul_nonneg (div_nonneg hQ hJ'.le) (sq_nonneg _)
      have HB : B ω = (J:ℝ)*W := Set.indicator_of_mem hw _
      rw [HB]
      linarith only [hta,hfa,hA0]
    · have hgood : ω∉M.region1 μ := fun h => hw (H h)
      have HD := (ta_uniform_gap_good M hC hh hℓ hℓu hhb hJ ω (fun j => (hs j).1) hgood).2
      have HB : B ω = 0 := Set.indicator_of_notMem hw _
      rw [HB,add_zero]
      exact HD.trans_eq (by dsimp [A,Q,goodCoeff,S,L,R]; ring)
  have hJV : (J:ℝ)*Real.exp (-κ*(J:ℝ)) ≤ 1/κ := by
    apply (le_div_iff₀ hκ).mpr
    have he := Real.add_one_le_exp (κ*(J:ℝ))
    have hmul := mul_le_mul_of_nonneg_right (show κ*(J:ℝ)≤Real.exp (κ*(J:ℝ)) by linarith)
      (Real.exp_pos (-κ*(J:ℝ))).le
    rw [← Real.exp_add,show κ*(J:ℝ) + -κ*(J:ℝ)=0 by ring,Real.exp_zero] at hmul
    nlinarith only [hmul]
  have hAFOpt := (opt_expected_bounds M hC hh hℓ hℓu hhb).2
  calc
    M.costTA μ-M.costOPT μ ≤ M.costTA μ-M.costAF μ := sub_le_sub_left hAFOpt _
    _ = ∫ ω,M.costTAGiven μ ω-M.costAFGiven ω ∂μ := by rw [integral_sub hti hafi]; rfl
    _ ≤ ∫ ω,A ω+B ω ∂μ := integral_mono_ae (hti.sub hafi) (hAi.add hBi) hpt
    _ = (Q/(J:ℝ))*(∫ ω,(S ω)^2 ∂μ)+(J:ℝ)*W*(μ.real E) := by
      rw [integral_add hAi hBi]
      change (∫ ω,(Q/(J:ℝ))*(S ω)^2 ∂μ) + (∫ ω,E.indicator (fun _ => (J:ℝ)*W) ω ∂μ) = _
      rw [integral_const_mul,integral_indicator_const _ hE]
      simp only [smul_eq_mul]
      ring
    _ ≤ (Q/(J:ℝ))*((J:ℝ)*(P:ℝ)*Bbar^2*σbar^2)+(J:ℝ)*W*(2*Real.exp (-κ*(J:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (centredSquare_coarse M hC) (div_nonneg hQ hJ'.le))
        (mul_le_mul_of_nonneg_left hμ (mul_nonneg hJ'.le hW))
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hJV (show 0 ≤ 2*W by positivity)
      have HE : (Q/(J:ℝ))*((J:ℝ)*(P:ℝ)*Bbar^2*σbar^2) = Q*((P:ℝ)*Bbar^2*σbar^2) := by
        field_simp [hJ'.ne'] <;> ring
      rw [HE]
      apply add_le_add_right _ _
      calc
        (J:ℝ)*W*(2*Real.exp (-κ*(J:ℝ))) = (2*W)*((J:ℝ)*Real.exp (-κ*(J:ℝ))) := by ring
        _ ≤ (2*W)*(1/κ) := H
        _ = 2*W/κ := by ring

#print axioms centredSquare_coarse
#print axioms uniform_expected_gap
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hC : M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar)
variable (hh : 0 < hlow) (hℓ : 0 < ℓlow)
variable (hℓu : ℓlow ≤ ubar) (hhb : hlow ≤ bbar)


include hC hh hℓ hℓu hhb in
theorem uniform_expected_gap_AF (hJ : 0<J) (hP : 0<P) :
    let V := varianceProxy P Bbar Mbar
    let d := regionCut ℓlow ubar bbar hlow
    let κ := concentrationRate d V
    let L := lowerW bbar ubar
    let R := upperW hlow ℓlow
    let Q := goodCoeff L R
    let W := Ucost h₀ bbar Dbar
    M.costTA μ-M.costAF μ ≤ Q*((P:ℝ)*Bbar^2*σbar^2)+2*W/κ := by
  let V := varianceProxy P Bbar Mbar
  let d := regionCut ℓlow ubar bbar hlow
  let κ := concentrationRate d V
  let L := lowerW bbar ubar
  let R := upperW hlow ℓlow
  let Q := goodCoeff L R
  let W := Ucost h₀ bbar Dbar
  change _ ≤ Q*((P:ℝ)*Bbar^2*σbar^2)+2*W/κ
  have hB := hh.trans_le hhb
  have hu := hℓ.trans_le hℓu
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hL : 0<L := by dsimp [L,lowerW]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,goodCoeff]; positivity
  have hW : 0 ≤ W := by
    dsimp [W,Ucost]
    rw [← hC.h₀_eq]
    exact mul_nonneg (add_nonneg hC.assumptions.h₀_nonneg (by positivity)) (le_max_left _ _)
  have hV := varianceProxy_pos hP Bbar Mbar
  have hd : 0<d := by dsimp [d,regionCut,lowerW]; positivity
  have hκ : 0<κ := div_pos (sq_pos_of_pos hd) (mul_pos (by norm_num) hV)
  let S := M.centredSum μ
  let E : Set Ω := {ω | d*(J:ℝ) ≤ |S ω|}
  have hE : MeasurableSet E := measurableSet_le measurable_const (centredSum_measurable_uniform M hC).abs
  obtain ⟨⟨hti,htu⟩,hafi,hOi⟩ := uniform_cost_integrables M hC hh hℓ hℓu hhb
  have haf : ∀ᵐ ω ∂μ, 0≤M.costAFGiven ω := by
    let A := hC.assumptions
    have hb := retail_sum_pos M hC hh
    filter_upwards [A.demand_mem,baseStock_ae_mem M A hb] with ω hw hs
    exact (cost_feasible_bounds M A bbar hB.le (fun j => (hC.b_mem j).2)
      (fun j => (hC.h'_mem j).2.trans ((hC.b_mem j).1.trans (hC.b_mem j).2)) ω hw
      _ _ ⟨fun j => (hs j).1,le_rfl⟩).1
  have htail : μ E ≤ ENNReal.ofReal (2*Real.exp (-κ*(J:ℝ))) := by
    have H := uniform_centred_tail M hC (d*(J:ℝ)) (mul_nonneg hd.le hJ'.le)
    have E' : -(d*(J:ℝ))^2/(2*(J:ℝ)*V) = -κ*(J:ℝ) := by
      dsimp [κ,concentrationRate]
      field_simp [hJ'.ne',hV.ne'] <;> ring
    change μ E ≤ ENNReal.ofReal (2*Real.exp (-(d*(J:ℝ))^2/(2*(J:ℝ)*V))) at H
    rwa [E'] at H
  have hμ : μ.real E ≤ 2*Real.exp (-κ*(J:ℝ)) := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal (by positivity)] at H
  let A (ω : Ω) : ℝ := (Q/(J:ℝ))*(S ω)^2
  let B (ω : Ω) : ℝ := E.indicator (fun _ => (J:ℝ)*W) ω
  have hAi : Integrable A μ := (centred_square_integral M hC.assumptions).1.const_mul _
  have hBi : Integrable B μ := (integrable_const ((J:ℝ)*W)).integrableOn.integrable_indicator hE
  have hpt : (fun ω => M.costTAGiven μ ω-M.costAFGiven ω) ≤ᵐ[μ] (fun ω => A ω+B ω) := by
    filter_upwards [region_one_uniform_implies_large M hC hh hℓ hℓu hhb hJ,
      baseStock_ae_mem M hC.assumptions (retail_sum_pos M hC hh),htu,haf] with ω H hs hta hfa
    by_cases hw : ω∈E
    · have hA0 : 0≤A ω := mul_nonneg (div_nonneg hQ hJ'.le) (sq_nonneg _)
      have HB : B ω = (J:ℝ)*W := Set.indicator_of_mem hw _
      rw [HB]
      linarith only [hta,hfa,hA0]
    · have hgood : ω∉M.region1 μ := fun h => hw (H h)
      have HD := (ta_uniform_gap_good M hC hh hℓ hℓu hhb hJ ω (fun j => (hs j).1) hgood).2
      have HB : B ω = 0 := Set.indicator_of_notMem hw _
      rw [HB,add_zero]
      exact HD.trans_eq (by dsimp [A,Q,goodCoeff,S,L,R]; ring)
  have hJV : (J:ℝ)*Real.exp (-κ*(J:ℝ)) ≤ 1/κ := by
    apply (le_div_iff₀ hκ).mpr
    have he := Real.add_one_le_exp (κ*(J:ℝ))
    have hmul := mul_le_mul_of_nonneg_right (show κ*(J:ℝ)≤Real.exp (κ*(J:ℝ)) by linarith)
      (Real.exp_pos (-κ*(J:ℝ))).le
    rw [← Real.exp_add,show κ*(J:ℝ) + -κ*(J:ℝ)=0 by ring,Real.exp_zero] at hmul
    nlinarith only [hmul]
  calc
    M.costTA μ-M.costAF μ = ∫ ω,M.costTAGiven μ ω-M.costAFGiven ω ∂μ := by rw [integral_sub hti hafi]; rfl
    _ ≤ ∫ ω,A ω+B ω ∂μ := integral_mono_ae (hti.sub hafi) (hAi.add hBi) hpt
    _ = (Q/(J:ℝ))*(∫ ω,(S ω)^2 ∂μ)+(J:ℝ)*W*(μ.real E) := by
      rw [integral_add hAi hBi]
      change (∫ ω,(Q/(J:ℝ))*(S ω)^2 ∂μ) + (∫ ω,E.indicator (fun _ => (J:ℝ)*W) ω ∂μ) = _
      rw [integral_const_mul,integral_indicator_const _ hE]
      simp only [smul_eq_mul]
      ring
    _ ≤ (Q/(J:ℝ))*((J:ℝ)*(P:ℝ)*Bbar^2*σbar^2)+(J:ℝ)*W*(2*Real.exp (-κ*(J:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (centredSquare_coarse M hC) (div_nonneg hQ hJ'.le))
        (mul_le_mul_of_nonneg_left hμ (mul_nonneg hJ'.le hW))
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hJV (show 0 ≤ 2*W by positivity)
      have HE : (Q/(J:ℝ))*((J:ℝ)*(P:ℝ)*Bbar^2*σbar^2) = Q*((P:ℝ)*Bbar^2*σbar^2) := by
        field_simp [hJ'.ne'] <;> ring
      rw [HE]
      apply add_le_add_right _ _
      calc
        (J:ℝ)*W*(2*Real.exp (-κ*(J:ℝ))) = (2*W)*((J:ℝ)*Real.exp (-κ*(J:ℝ))) := by ring
        _ ≤ (2*W)*(1/κ) := H
        _ = 2*W/κ := by ring

#print axioms uniform_expected_gap_AF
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

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem baseStock_zero_of_sum_zero (j : Fin J) (h : ¬0<M.b j+M.h' j) (ω : Ω) :
    M.baseStock j ω=0 := by
  obtain ⟨hb,hh⟩ := retail_costs_zero_of_sum_zero M hA j h
  have E : M.critFrac j=0 := by simp [Model.critFrac,hb]
  have F : {z | M.critFrac j ≤ M.condCDF j ω z} = Set.univ := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true,E]
    exact integral_nonneg (density_nonnegative M hA j)
  unfold Model.baseStock
  rw [F,Real.sInf_univ]

include hA in
theorem baseStock_pos_bounded_scalar (j : Fin J) (h : 0<M.b j+M.h' j) (ω : Ω)
    (hw : ∀ e∈Set.Icc (M.lo j) (M.hi j), 0≤M.meanShift j ω+e ∧ M.meanShift j ω+e≤Dbar)
    (U : ℝ) (hU : 0<U) (huj : M.u j≤U) :
    1/(2*U) ≤ M.baseStock j ω ∧ M.baseStock j ω ≤ Dbar := by
  let s := M.baseStock j ω
  let c := M.meanShift j ω
  have hω := hw _ (stock_support_and_shift_scalar M hA j h ω).1
  change 0≤c+(s-c) ∧ c+(s-c)≤Dbar at hω
  rw [add_sub_cancel] at hω
  have hl := (hw (M.lo j) ⟨le_rfl,support_order M hA j⟩).1
  have hl' : -M.meanShift j ω ≤ M.lo j := by linarith
  have H := cdf_le_density_bound M hA j ω s hl'
  rw [cdf_at_base_exact_scalar M hA j h ω,max_eq_left hω.1] at H
  have Hhalf : 1/2 ≤ M.critFrac j := by
    unfold Model.critFrac
    apply (le_div_iff₀ h).mpr
    linarith only [hA.h'_le_b j j]
  have Em : 1/2 ≤ U*s := Hhalf.trans (H.trans (mul_le_mul_of_nonneg_right huj hω.1))
  refine ⟨(div_le_iff₀ (mul_pos (by norm_num) hU)).mpr ?_,hω.2⟩
  nlinarith only [Em]

theorem feasible_closed_compact {J : ℕ} (cap : ℝ) : IsCompact (feasible (J:=J) cap) := by
  have E : feasible (J:=J) cap =
      (⋂ j : Fin J, {z : Fin J → ℝ | 0 ≤ z j}) ∩ {z | ∑ j,z j ≤ cap} := by
    ext z
    simp [feasible]
  have hc : IsClosed (feasible (J:=J) cap) := by
    rw [E]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  apply (isCompact_Icc (a := (fun _ : Fin J => (0:ℝ))) (b := fun _ => cap)).of_isClosed_subset hc
  intro z hz
  change (∀ j,0≤z j) ∧ (∑ j,z j)≤cap at hz
  exact ⟨hz.1,fun j => (Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ j)).trans hz.2⟩

theorem allocation_minimizer_general (cap : ℝ) (hc : 0≤cap) (ω : Ω) :
    M.taAlloc cap ω ∈ feasible cap ∧ ∀ z ∈ feasible cap,
      M.taylorObj (M.taAlloc cap ω) ω ≤ M.taylorObj z ω := by
  have hcont : Continuous (fun z : Fin J → ℝ => M.taylorObj z ω) := by
    unfold Model.taylorObj
    exact continuous_finsetSum _ (fun j _ =>
      (continuous_const.mul ((continuous_apply j).sub continuous_const)).add
        (continuous_const.mul (((continuous_apply j).sub continuous_const).pow 2)))
  have hne : (feasible (J:=J) cap).Nonempty :=
    ⟨fun _ => 0,fun _ => le_rfl,by simpa using hc⟩
  obtain ⟨z,hz,hmin⟩ := (feasible_closed_compact (J:=J) cap).exists_isMinOn hne hcont.continuousOn
  have hex : ∃ y : Fin J → ℝ,y∈feasible cap ∧ ∀ z'∈feasible cap,M.taylorObj y ω≤M.taylorObj z' ω :=
    ⟨z,hz,hmin⟩
  exact Classical.epsilon_spec hex

#print axioms baseStock_pos_bounded_scalar
#print axioms allocation_minimizer_general
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

noncomputable def weightedCentered (ν : Measure Ω) (g : Fin J→Fin P→ℝ) (ω : Ω) : ℝ :=
  ∑ j,∑ p,g j p*(M.X j p ω-∫ v,M.X j p v ∂ν)

include hA in
theorem weighted_square_integral (g : Fin J → Fin P → ℝ) :
    (Integrable (fun ω => (weightedCentered M μ g ω)^2) μ) ∧
    (∫ ω, (weightedCentered M μ g ω)^2 ∂μ) =
      ∑ j, ∑ p, (g j p)^2 * variance (M.X j p) μ := by
  let V := Fin J × Fin P
  let X (q : V) := M.X q.1 q.2
  let b (q : V) := g q.1 q.2
  let Y (q : V) (ω : Ω) := b q * (X q ω - ∫ w, X q w ∂μ)
  have hX (q : V) : MemLp (X q) 2 μ := by
    refine memLp_of_bounded (a := -Mbar) (b := Mbar) ?_ (hA.X_measurable q.1 q.2).aestronglyMeasurable 2
    exact (hA.X_bound q.1 q.2).mono fun v hv => abs_le.mp hv
  have hY (q : V) : MemLp (Y q) 2 μ :=
    ((hX q).sub (memLp_const _)).const_mul _
  have E : weightedCentered M μ g = ∑ q, Y q := by
    funext w
    simp only [Finset.sum_apply]
    change weightedCentered M μ g w = ∑ q : Fin J × Fin P, Y q w
    rw [Fintype.sum_prod_type]
    rfl
  have hI (q : V) : (∫ w, Y q w ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_const_mul, integral_sub ((hX q).integrable (by norm_num)) (integrable_const _)]
    simp
  have hi : (∫ w, weightedCentered M μ g w ∂μ) = 0 := by
    rw [E]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun q _ => (hY q).integrable (by norm_num))]
    simp only [hI,Finset.sum_const_zero]
  have hZ : MemLp (weightedCentered M μ g) 2 μ := by
    rw [E]
    exact memLp_finsetSum' _ (fun q _ => hY q)
  refine ⟨hZ.integrable_sq,?_⟩
  have hind : iIndepFun Y μ :=
    hA.X_indep.comp (fun q y => b q*(y - ∫ w, X q w ∂μ))
      (fun q => measurable_const.mul (measurable_id.sub_const _))
  have hs : variance (∑ q, Y q) μ = ∑ q, variance (Y q) μ :=
    IndepFun.variance_sum (fun q _ => hY q)
      (fun i _ j _ hij => hind.indepFun hij)
  rw [← variance_of_integral_eq_zero hZ.aemeasurable hi, E, hs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  dsimp [Y,b,X]
  rw [variance_const_mul, variance_sub_const (hX (j,p)).aestronglyMeasurable]

#print axioms weighted_square_integral
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

noncomputable def positiveRetailers {J P : ℕ} {Ω : Type*} (M : Model J P Ω) : Finset (Fin J) :=
  Finset.univ.filter (fun j => 0<M.b j+M.h' j)

noncomputable def zeroHoldingCoeff (B U L D : ℝ) : ℝ := (U/L)*(B*U*(max 0 D)^2)*(2*U)^2

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem zero_holding_gap (h0 : M.h₀=0)
    (B U L : ℝ) (hB : 0≤B) (hU : 0<U) (hL : 0<L)
    (hb : ∀ j,M.b j≤B) (hu : ∀ j,M.u j≤U) (hl : ∀ j,L≤M.ℓ j)
    (cap : ℝ) (hcap : 0≤cap) (ω : Ω)
    (hw : ∀ j,∀ e∈Set.Icc (M.lo j) (M.hi j),
      0≤M.meanShift j ω+e ∧ M.meanShift j ω+e≤Dbar)
    (hne : (positiveRetailers M).Nonempty) :
    M.cost cap (M.taAlloc cap ω) ω - M.costAFGiven ω ≤
    zeroHoldingCoeff B U L Dbar *
      (((∑ j,M.baseStock j ω)-cap)^2 / ((positiveRetailers M).card:ℝ)) := by
  let I := positiveRetailers M
  let n : ℝ := I.card
  let s := fun j => M.baseStock j ω
  let S := ∑ j,s j
  let D := max 0 Dbar
  let C := (U/L)*(B*U*D^2)
  let x := M.taAlloc cap ω
  let θ := min 1 (cap/S)
  let y (j : Fin J) := θ*s j
  have hn : 0<n := by
    change (0:ℝ)<((positiveRetailers M).card:ℝ)
    exact_mod_cast hne.card_pos
  have hU2 : 0<2*U := mul_pos (by norm_num) hU
  have reg (j : Fin J) (hj : j∈I) : 1/(2*U)≤ s j ∧ s j≤Dbar :=
    baseStock_pos_bounded_scalar M hA j ((Finset.mem_filter.mp hj).2) ω (hw j) U hU (hu j)
  have zreg (j : Fin J) (hj : j∉I) : s j=0 :=
    baseStock_zero_of_sum_zero M hA j (by
      intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) ω
  have hstock (j : Fin J) : 0≤ s j := by
    by_cases hj : j∈I
    · exact (div_nonneg zero_le_one hU2.le).trans (reg j hj).1
    · rw [zreg j hj]
  have hs : n/(2*U)≤S := by
    calc
      _ = ∑ _j ∈ I,1/(2*U) := by dsimp [n]; simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ I,s j := Finset.sum_le_sum (fun j hj => (reg j hj).1)
      _ = S := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => zreg j hj)
  have hSn : 0<n/(2*U) := div_pos hn hU2
  have hS : 0<S := hSn.trans_le hs
  have hθ : 0≤θ := le_min zero_le_one (div_nonneg hcap hS.le)
  have hθ1 : θ≤1 := min_le_left _ _
  have hy : y∈feasible cap := by
    refine ⟨fun j => mul_nonneg hθ (hstock j),?_⟩
    change (∑ j,θ*s j)≤cap
    rw [← Finset.mul_sum]
    exact (le_div_iff₀ hS).mp (min_le_right _ _)
  have Hθ : 1-θ≤(2*U)*(|S-cap|/n) := by
    have H0 : 1-θ≤|S-cap|/S := by
      by_cases h : 1≤cap/S
      · change 1-min 1 (cap/S)≤_
        rw [min_eq_left h,sub_self]
        positivity
      · have h' := le_of_not_ge h
        have hcap' : cap≤S := by simpa using (div_le_iff₀ hS).mp h'
        change 1-min 1 (cap/S)≤_
        rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr hcap')]
        field_simp [hS.ne'] <;> try ring_nf <;> exact le_rfl
    refine H0.trans ((div_le_div_of_nonneg_left (abs_nonneg _) hSn hs).trans_eq ?_)
    field_simp [hn.ne',hU.ne'] <;> ring
  have hval (j : Fin J) :
      M.newsvendor j ω (x j)-M.newsvendor j ω (s j) ≤
       (U/L)*((M.b j+M.h' j)*M.densAtBase j ω/2*(x j-s j)^2) := by
    by_cases hj : 0<M.b j+M.h' j
    · have hD := (stock_support_and_shift_scalar M hA j hj ω).1
      have hd : L≤M.densAtBase j ω := (hl j).trans (hA.f_mem j _ hD).1
      have hu' : 0<M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
      have HK : M.u j ≤ U/L*M.densAtBase j ω := by
        apply (hu j).trans
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hd hU.le)
      refine (newsvendor_quadratic_scalar M hA j hj ω (x j)).2.trans ?_
      unfold Model.pc
      rw [show (x j-s j)^2/(2*(1/((M.b j+M.h' j)*M.u j))) =
        (M.b j+M.h' j)/2*(x j-s j)^2*M.u j by
          field_simp [hj.ne',hu'.ne'] <;> ring]
      have E := mul_le_mul_of_nonneg_left HK (show 0≤(M.b j+M.h' j)/2*(x j-s j)^2 by positivity)
      exact E.trans_eq (by ring)
    · obtain ⟨hb0,hh0⟩ := retail_costs_zero_of_sum_zero M hA j hj
      rw [newsvendor_zero_of_sum_zero M hA j hj,newsvendor_zero_of_sum_zero M hA j hj,hb0,hh0]
      simp
  have HT (z : Fin J → ℝ) :
      M.taylorObj z ω=∑ j,(M.b j+M.h' j)*M.densAtBase j ω/2*(z j-s j)^2 := by
    simp [Model.taylorObj,h0,s]
  have HM := (allocation_minimizer_general M cap hcap ω).2 y hy
  have HU : M.taylorObj y ω ≤ n*((B*U*D^2)*(1-θ)^2) := by
    rw [HT,← Finset.sum_subset (Finset.subset_univ I) (f := fun j =>
      (M.b j+M.h' j)*M.densAtBase j ω/2*(y j-s j)^2)]
    · calc
        _ ≤ ∑ _j ∈ I,(B*U*D^2)*(1-θ)^2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hpr : 0 < M.b j+M.h' j := (Finset.mem_filter.mp hj).2
          have hd : 0≤M.densAtBase j ω := density_nonnegative M hA j _
          have hu' : M.densAtBase j ω ≤ U := (density_le_uniform M hA j (M.baseStock j ω-M.meanShift j ω)).trans (hu j)
          have hh : M.h' j≤B := (hA.h'_le_b j j).trans (hb j)
          have hq : M.b j+M.h' j≤2*B := by linarith only [hh,hb j]
          have hk : (M.b j+M.h' j)*M.densAtBase j ω/2 ≤ B*U := by
            have E := mul_le_mul hq hu' hd (show 0≤2*B by positivity)
            linarith only [E]
          have hs' : (s j)^2≤D^2 := pow_le_pow_left₀ (hstock j)
            ((reg j hj).2.trans (le_max_right _ _)) 2
          calc
            _ = (((M.b j+M.h' j)*M.densAtBase j ω/2)*(s j)^2)*(1-θ)^2 := by dsimp [y]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul hk hs' (sq_nonneg _) (mul_nonneg hB hU.le)) (sq_nonneg _)
        _ = _ := by dsimp [n]; simp
    · intro j _ hj
      have hbad : ¬0<M.b j+M.h' j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      obtain ⟨hb0,hh0⟩ := retail_costs_zero_of_sum_zero M hA j hbad
      simp [hb0,hh0]
  have Eg : M.cost cap x ω-M.costAFGiven ω=∑ j,(M.newsvendor j ω (x j)-M.newsvendor j ω (s j)) := by
    simp [Model.cost,Model.costAFGiven,h0,s,Finset.sum_sub_distrib]
  calc
    _ = _ := Eg
    _ ≤ (U/L)*M.taylorObj x ω := by
      rw [HT,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hval j
    _ ≤ (U/L)*M.taylorObj y ω := mul_le_mul_of_nonneg_left HM (by positivity)
    _ ≤ (U/L)*(n*((B*U*D^2)*(1-θ)^2)) := mul_le_mul_of_nonneg_left HU (by positivity)
    _ ≤ (U/L)*(n*((B*U*D^2)*((2*U)*(|S-cap|/n))^2)) := by
      have H := pow_le_pow_left₀ (sub_nonneg.mpr hθ1) Hθ 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left H (by positivity)) hn.le) (by positivity)
    _ = _ := by
      change _ = (U/L)*(B*U*D^2)*(2*U)^2*((S-cap)^2/n)
      rw [mul_pow,div_pow,sq_abs]
      field_simp [hn.ne',hL.ne'] <;> ring

#print axioms zero_holding_gap
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

abbrev PositiveIndex (M : Model J P Ω) := { j : Fin J // j∈positiveRetailers M }

theorem sum_positive_subtype (g : Fin J→ℝ) :
    (∑ j : PositiveIndex M, g j.val) = ∑ j ∈ positiveRetailers M,g j := by
  rw [Finset.univ_eq_attach,Finset.sum_attach]

include hA in
theorem zero_holding_positive_allocation (h0 : M.h₀=0) (cap : ℝ) (hc : 0≤cap) (ω : Ω)
    (j : PositiveIndex M) :
    let c : PositiveIndex M → ℝ := fun i => M.baseStock i.val ω
    let r : PositiveIndex M → ℝ := fun i => M.r i.val ω
    M.taAlloc cap ω j.val = WaterFill.clipped c r (WaterFill.finiteMultiplier c r cap) j := by
  classical
  let V := PositiveIndex M
  let c (i : V) := M.baseStock i.val ω
  let r (i : V) := M.r i.val ω
  let lam := WaterFill.finiteMultiplier c r cap
  let p := WaterFill.clipped c r lam
  let x := M.taAlloc cap ω
  let y (i : Fin J) := if h : i∈positiveRetailers M then p ⟨i,h⟩ else 0
  have H (i : V) : 0<M.b i.val+M.h' i.val := (Finset.mem_filter.mp i.prop).2
  have D (i : V) : 0<M.densAtBase i.val ω := (hA.ℓ_pos i.val).trans_le
    ((hA.f_mem i.val _ (stock_support_and_shift_scalar M hA i.val (H i) ω).1).1)
  have hr (i : V) : 0<r i := one_div_pos.mpr (mul_pos (H i) (D i))
  obtain ⟨hl,hs,hb⟩ := WaterFill.finiteMultiplier_certificate c r hr cap hc
  change (∑ i,p i)≤cap at hs
  have hy_i (i : V) : y i.val = p i := by
    change (if h : i.val∈positiveRetailers M then p ⟨i.val,h⟩ else 0)=_
    rw [dif_pos i.prop]
  have Hy_zero (i : Fin J) (hi : i∉positiveRetailers M) : y i=0 := dif_neg hi
  have hy : y∈feasible cap := by
    refine ⟨?_,?_⟩
    · intro i
      by_cases hi : i∈positiveRetailers M
      · rw [hy_i ⟨i,hi⟩]; exact le_max_left _ _
      · rw [Hy_zero i hi]
    · have E : (∑ i,y i)=∑ i,p i := by
        rw [← Finset.sum_subset (Finset.subset_univ (positiveRetailers M)) (fun i _ hi => Hy_zero i hi)]
        rw [← sum_positive_subtype M y]
        simp only [hy_i]
        apply Finset.sum_congr
        · ext i
          simp
        · intro i hi
          rfl
      rw [E]
      exact hs
  have hx := allocation_minimizer_general M cap hc ω
  have hxcap : (∑ i : V,x i.val)≤cap := by
    rw [sum_positive_subtype M x]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx.1.1 i)).trans hx.1.2
  have obj (z : Fin J→ℝ) :
      M.taylorObj z ω = WaterFill.loss c r (fun i : V => z i.val) := by
    unfold Model.taylorObj WaterFill.loss
    simp only [h0,neg_zero,zero_mul,zero_add]
    let F (i : Fin J) := (M.b i+M.h' i)*M.densAtBase i ω/2*(z i-M.baseStock i ω)^2
    change (∑ j,F j)=_
    rw [← Finset.sum_subset (Finset.subset_univ (positiveRetailers M)) (f := F)]
    · rw [← sum_positive_subtype M F]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [F,c,r]
      unfold Model.r
      field_simp [(H i).ne',(D i).ne'] <;> ring
    · intro i _ hi
      have E : ¬0<M.b i+M.h' i := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      obtain ⟨hb0,hh0⟩ := retail_costs_zero_of_sum_zero M hA i E
      simp [F,hb0,hh0]
  have hxy := hx.2 y hy
  rw [obj x,obj y] at hxy
  simp only [hy_i] at hxy
  have E := (WaterFill.clipped_minimizes_uniquely c r hr lam cap hl hb
    (fun i : V => x i.val) (fun i => hx.1.1 i.val) hxcap).2 hxy
  exact congrFun E j

include hA in
theorem zero_holding_true_cost_measurable (h0 : M.h₀=0) (cap : ℝ) (hc : 0≤cap) :
    Measurable (fun ω => M.cost cap (M.taAlloc cap ω) ω) := by
  let V := PositiveIndex M
  let c (ω : Ω) (i : V) := M.baseStock i.val ω
  let r (ω : Ω) (i : V) := M.r i.val ω
  let lam (ω : Ω) := WaterFill.finiteMultiplier (c ω) (r ω) cap
  have H (i : V) : 0<M.b i.val+M.h' i.val := (Finset.mem_filter.mp i.prop).2
  have cm (i : V) : Measurable (fun ω => c ω i) := by
    have E : (fun ω => c ω i) = fun ω => M.meanShift i.val ω+M.noiseQuantile i.val :=
      funext fun ω => (stock_support_and_shift_scalar M hA i.val (H i) ω).2
    rw [E]
    exact (meanShift_measurable M hA i.val).add_const _
  have rm (i : V) : Measurable (fun ω => r ω i) := by
    have D := (hA.f_measurable i.val).comp ((cm i).sub (meanShift_measurable M hA i.val))
    exact measurable_const.div (measurable_const.mul D)
  have lm : Measurable lam := by
    apply Measurable.iSup
    intro A
    exact ((Finset.measurable_sum A fun i _ => cm i).sub_const cap).div
      (Finset.measurable_sum A fun i _ => rm i)
  have hcoord (i : V) : Measurable (fun ω => M.taAlloc cap ω i.val) := by
    have E : (fun ω => M.taAlloc cap ω i.val) =
        fun ω => WaterFill.clipped (c ω) (r ω) (lam ω) i :=
      funext fun ω => zero_holding_positive_allocation M hA h0 cap hc ω i
    rw [E]
    exact measurable_const.max ((cm i).sub (lm.mul (rm i)))
  have hn (j : Fin J) : Measurable (fun ω => M.newsvendor j ω (M.taAlloc cap ω j)) := by
    by_cases hj : j∈positiveRetailers M
    · simp_rw [newsvendor_eq_curve M]
      exact (noiseCostCurve_continuous M hA j).measurable.comp
        ((hcoord (⟨j,hj⟩ : V)).sub (meanShift_measurable M hA j))
    · have H : ¬0<M.b j+M.h' j := fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp_rw [newsvendor_zero_of_sum_zero M hA j H]
      exact measurable_const
  simp only [Model.cost,h0,zero_mul,zero_add]
  exact Finset.measurable_sum _ fun j _ => hn j

include hA in
theorem zero_holding_true_cost_integrable [IsProbabilityMeasure μ]
    (h0 : M.h₀=0) (cap : ℝ) (hc : 0≤cap)
    (B : ℝ) (hB : 0≤B) (hb : ∀ j,M.b j≤B) :
    Integrable (fun ω => M.cost cap (M.taAlloc cap ω) ω) μ := by
  have H : ∀ᵐ ω ∂μ, M.cost cap (M.taAlloc cap ω) ω ∈ Set.Icc 0 ((M.h₀+B)*cap+B*J*Dbar) := by
    filter_upwards [hA.demand_mem] with ω hw
    exact cost_feasible_bounds M hA B hB hb (fun j => (hA.h'_le_b j j).trans (hb j))
      ω hw cap (M.taAlloc cap ω) (allocation_minimizer_general M cap hc ω).1
  exact Integrable.of_mem_Icc _ _ (zero_holding_true_cost_measurable M hA h0 cap hc).aemeasurable H

#print axioms zero_holding_true_cost_integrable
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

noncomputable def activeBeta (j : Fin J) (p : Fin P) : ℝ :=
  if j∈positiveRetailers M then M.β j p else 0

include hA in
theorem active_stock_sum_centering (ω : Ω) :
    weightedCentered M μ (activeBeta M) ω = (∑ j,M.baseStock j ω)-M.taOrder μ := by
  let K : ℝ := ∑ j, if j∈positiveRetailers M then (M.γ j+M.noiseQuantile j) else 0
  let Z (v : Ω) : ℝ := ∑ j,∑ p,activeBeta M j p*M.X j p v
  have E (v : Ω) : (∑ j,M.baseStock j v) = K+Z v := by
    calc
      _ = ∑ j, ((if j∈positiveRetailers M then M.γ j+M.noiseQuantile j else 0)
          +∑ p,activeBeta M j p*M.X j p v) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases H : j∈positiveRetailers M
        · have HP : 0 < M.b j+M.h' j := (Finset.mem_filter.mp H).2
          rw [(stock_support_and_shift_scalar M hA j HP v).2,Model.meanShift]
          simp [H,activeBeta]
          ring
        · have HP : ¬0<M.b j+M.h' j := fun h =>
            H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          simp [baseStock_zero_of_sum_zero M hA j HP v,H,activeBeta]
      _ = _ := by simp only [K,Z,Finset.sum_add_distrib]
  have hi (j : Fin J) (p : Fin P) : Integrable (M.X j p) μ :=
    Integrable.of_mem_Icc (-Mbar) Mbar (hA.X_measurable j p).aemeasurable
      ((hA.X_bound j p).mono fun v hv => abs_le.mp hv)
  have hc (j : Fin J) (p : Fin P) : Integrable (fun v => activeBeta M j p*M.X j p v) μ :=
    (hi j p).const_mul _
  have hr (j : Fin J) : Integrable (fun v => ∑ p,activeBeta M j p*M.X j p v) μ :=
    integrable_finsetSum _ (fun p _ => hc j p)
  have hz : Integrable Z μ := integrable_finsetSum _ (fun j _ => hr j)
  have hEZ : (∫ v, Z v ∂μ) = ∑ j,∑ p,activeBeta M j p*∫ v,M.X j p v ∂μ := by
    unfold Z
    rw [integral_finsetSum _ (fun j _ => hr j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum _ (fun p _ => hc j p)]
    simp only [integral_const_mul]
  have H : M.taOrder μ=K+∑ j,∑ p,activeBeta M j p*∫ v,M.X j p v ∂μ := by
    unfold Model.taOrder
    simp_rw [E]
    rw [integral_add (integrable_const K) hz,hEZ]
    simp
  rw [E,H]
  simp only [weightedCentered,mul_sub,Finset.sum_sub_distrib,Z]
  ring

include hA in
theorem active_moment_bound :
    ∫ ω,(weightedCentered M μ (activeBeta M) ω)^2 ∂μ ≤
      ((positiveRetailers M).card:ℝ)*(P:ℝ)*Bbar^2*σbar^2 := by
  rw [(weighted_square_integral M hA (activeBeta M)).2]
  let I := positiveRetailers M
  have H (j : Fin J) (p : Fin P) : (M.β j p)^2 * variance (M.X j p) μ ≤ Bbar^2*σbar^2 := by
    have H := hA.β_le j p
    have He : (M.β j p)^2≤Bbar^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    exact mul_le_mul He (hA.X_variance j p) (variance_nonneg _ _) (sq_nonneg _)
  rw [← Finset.sum_subset (Finset.subset_univ I) (f := fun j =>
    ∑ p,(activeBeta M j p)^2 * variance (M.X j p) μ)]
  · calc
      _ ≤ ∑ _j ∈ I, ∑ _p : Fin P,Bbar^2*σbar^2 := Finset.sum_le_sum (fun j hj =>
        Finset.sum_le_sum (fun p _ => by simpa [activeBeta,show j∈positiveRetailers M from hj] using H j p))
      _ = _ := by simp [I,mul_assoc]
  · intro j _ hj
    simp [activeBeta,show j∉positiveRetailers M from hj]

include hA in
theorem zero_holding_expected_gap (h0 : M.h₀=0)
    (B U L : ℝ) (hB : 0≤B) (hU : 0<U) (hL : 0<L)
    (hb : ∀ j,M.b j≤B) (hu : ∀ j,M.u j≤U) (hl : ∀ j,L≤M.ℓ j) :
    M.costTA μ-M.costAF μ ≤ zeroHoldingCoeff B U L Dbar*((P:ℝ)*Bbar^2*σbar^2) := by
  let C := zeroHoldingCoeff B U L Dbar
  let I := positiveRetailers M
  let n : ℝ := I.card
  let Z := weightedCentered M μ (activeBeta M)
  have hC : 0≤C := by dsimp [C,zeroHoldingCoeff]; positivity
  have hBound : 0≤C*((P:ℝ)*Bbar^2*σbar^2) := by positivity
  by_cases hI : I.Nonempty
  · have hn : 0<n := by
      change (0:ℝ)<(I.card:ℝ)
      exact_mod_cast hI.card_pos
    have hcap : 0≤M.taOrder μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hA.demand_mem] with ω hω
      apply Finset.sum_nonneg
      intro j _
      by_cases hj : 0<M.b j+M.h' j
      · exact (div_nonneg zero_le_one (mul_nonneg (by norm_num) hU.le)).trans
          (baseStock_pos_bounded_scalar M hA j hj ω (hω j) U hU (hu j)).1
      · rw [baseStock_zero_of_sum_zero M hA j hj]
    have hAF : Integrable M.costAFGiven μ := by
      rw [costAFGiven_constant M hA]
      exact integrable_const _
    have hTA : Integrable (M.costTAGiven μ) μ :=
      zero_holding_true_cost_integrable M hA h0 (M.taOrder μ) hcap B hB hb
    have hM : Integrable (fun ω => (C/n)*(Z ω)^2) μ :=
      (weighted_square_integral M hA (activeBeta M)).1.const_mul _
    have hpt : (fun ω => M.costTAGiven μ ω-M.costAFGiven ω) ≤ᵐ[μ]
        (fun ω => (C/n)*(Z ω)^2) := by
      filter_upwards [hA.demand_mem] with ω hw
      have E := zero_holding_gap M hA h0 B U L hB hU hL hb hu hl (M.taOrder μ) hcap ω hw hI
      rw [← active_stock_sum_centering M hA ω] at E
      change (M.costTAGiven μ ω-M.costAFGiven ω)≤_
      exact E.trans_eq (by dsimp only [C,n,I,Z]; ring)
    calc
      _ = ∫ ω,M.costTAGiven μ ω-M.costAFGiven ω ∂μ := by rw [integral_sub hTA hAF]; rfl
      _ ≤ ∫ ω,(C/n)*(Z ω)^2 ∂μ := integral_mono_ae (hTA.sub hAF) hM hpt
      _ ≤ _ := by
        rw [integral_const_mul]
        have E := mul_le_mul_of_nonneg_left (active_moment_bound M hA) (div_nonneg hC hn.le)
        refine E.trans_eq ?_
        change C/n*(n*(P:ℝ)*Bbar^2*σbar^2)=_
        field_simp [hn.ne'] <;> ring
  · have E (j : Fin J) : ¬0<M.b j+M.h' j := fun H =>
      hI ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
    have H (cap : ℝ) (z : Fin J→ℝ) (ω : Ω) : M.cost cap z ω=0 := by
      simp only [Model.cost,h0,zero_mul,zero_add,newsvendor_zero_of_sum_zero M hA _ (E _),Finset.sum_const_zero]
    simpa [Model.costTA,Model.costAF,Model.costTAGiven,Model.costAFGiven,H] using hBound

#print axioms active_stock_sum_centering
#print axioms zero_holding_expected_gap
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv
universe u

theorem solution (P : ℕ) (h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar : ℝ)
    (hh₀ : 0 ≤ h₀) (hh₀low : h₀ ≤ hlow) (hlowbar : hlow ≤ hbar)
    (hbarb : hbar ≤ bbar) (hℓlow : 0 < ℓlow) (hℓu : ℓlow ≤ ubar) :
    ∃ K : ℝ, ∀ (J : ℕ), 1 ≤ J → ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (M : Model J P Ω),
      M.InClass μ h₀ hlow hbar bbar ℓlow ubar Dbar ϵbar Bbar Mbar σbar →
      M.costTA μ - M.costAF μ ≤ K := by
  by_cases hP0 : P=0
  · subst P
    refine ⟨0,?_⟩
    intro J hJ Ω _ μ _ M hC
    let j : Fin J := ⟨0,hJ⟩
    exact (hC.assumptions.β_ne_zero j (Subsingleton.elim _ _)).elim
  have hP : 0<P := Nat.pos_of_ne_zero hP0
  let V := varianceProxy P Bbar Mbar
  let d := regionCut ℓlow ubar bbar hlow
  let κ := concentrationRate d V
  let L := lowerW bbar ubar
  let R := upperW hlow ℓlow
  let Q := goodCoeff L R
  let W := Ucost h₀ bbar Dbar
  let Kpos := Q*((P:ℝ)*Bbar^2*σbar^2)+2*W/κ
  let Kzero := zeroHoldingCoeff bbar ubar ℓlow Dbar*((P:ℝ)*Bbar^2*σbar^2)
  refine ⟨max Kpos Kzero,?_⟩
  intro J hJ Ω _ μ _ M hC
  have hb : hlow≤bbar := hlowbar.trans hbarb
  by_cases h : 0<hlow
  · exact (uniform_expected_gap_AF M hC h hℓlow hℓu hb hJ hP).trans (le_max_left _ _)
  · have hzero : M.h₀=0 := hC.h₀_eq.trans (le_antisymm (hh₀low.trans (le_of_not_gt h)) hh₀)
    have hB : 0≤bbar := (hh₀.trans hh₀low).trans hb
    exact (zero_holding_expected_gap M hC.assumptions hzero bbar ubar ℓlow hB
      (hℓlow.trans_le hℓu) hℓlow (fun j => (hC.b_mem j).2) hC.u_le hC.ℓ_ge).trans (le_max_right _ _)

#print axioms solution
