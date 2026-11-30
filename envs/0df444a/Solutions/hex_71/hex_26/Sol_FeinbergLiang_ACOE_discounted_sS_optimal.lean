-- Prove2me | solution 1 for FeinbergLiang.ACOE.discounted_sS_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:36:47.267782+00:00
-- url     : https://prove2.me/submissions/1859eace-a06d-418c-9940-37b44bf40e5d

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_ce.hex_89.Thm_FeinbergLiang_ACOE_vDisc_stationary_le_of_super
import Theorems.hex_78.hex_15.Thm_FeinbergLiang_ACOE_vDisc_stationary_eq
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
import Theorems.hex_24.hex_4a.Thm_FeinbergLiang_ACOE_KConvex_sS
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_UB

noncomputable def Lf (D : InventoryData) (y : ℝ) : ℝ := ∫ d, D.h (y - d) ∂D.μ
noncomputable def ED (D : InventoryData) : ℝ := ∫ d, d ∂D.μ

lemma ae_nonneg (D : InventoryData) : ∀ᵐ d ∂D.μ, 0 ≤ d := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [this]; exact D.demand_nonneg

lemma cost_eq (D : InventoryData) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a)) := rfl

lemma Lf_nonneg (D : InventoryData) (y : ℝ) : 0 ≤ Lf D y := (inventory_basic D).2.2.2.2.1 y

lemma ED_nonneg (D : InventoryData) : 0 ≤ ED D := integral_nonneg_of_ae (ae_nonneg D)

lemma int_id (D : InventoryData) : Integrable (fun d : ℝ => d) D.μ := (inventory_basic D).2.2.2.2.2.2.1

lemma ite_nonneg' (a : ℝ≥0) : (0:ℝ) ≤ (if 0 < a then 1 else 0) := by split_ifs <;> norm_num
lemma ite_le_one' (a : ℝ≥0) : (if 0 < a then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

lemma costarg_nonneg (D : InventoryData) (x : ℝ) (a : ℝ≥0) :
    0 ≤ D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) := by
  exact add_nonneg (add_nonneg (mul_nonneg D.K_nonneg (ite_nonneg' a))
    (mul_nonneg D.cbar_pos.le a.2)) (Lf_nonneg D (x + a))

lemma lint_q (D : InventoryData) (x : ℝ) (a : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂((inventoryMDP D).q (x, a)) = ∫⁻ d, f (x + a - d) ∂D.μ :=
  (inventory_basic D).2.1 x a f hf

lemma lint_affine (D : InventoryData) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    ∫⁻ d, ENNReal.ofReal (A + c * d) ∂D.μ = ENNReal.ofReal (A + c * ED D) := by
  have hi : Integrable (fun d : ℝ => A + c * d) D.μ :=
    (integrable_const A).add ((int_id D).const_mul c)
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_add (integrable_const A) ((int_id D).const_mul c), integral_const,
      integral_const_mul]; simp [ED]
  · filter_upwards [ae_nonneg D] with d hd
    show (0:ℝ) ≤ A + c * d
    positivity



noncomputable def M0 (D : InventoryData) : ℝ := D.K + Lf D 0 + D.cbar * ED D

lemma M0_nonneg (D : InventoryData) : 0 ≤ M0 D := by
  have := Lf_nonneg D 0; have := mul_nonneg D.cbar_pos.le (ED_nonneg D); have := D.K_nonneg
  unfold M0; linarith

lemma vOpt_le_linear (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (z : ℝ) (hz : z ≤ 0) :
    vOpt (inventoryMDP D) β z ≤ ENNReal.ofReal (M0 D / (1 - β) - D.cbar * z) := by
  have hc := (inventory_basic D).1
  have h1 : 0 < 1 - β := by linarith [hβ.2]
  set A := M0 D / (1 - β) with hA
  have hA0 : 0 ≤ A := div_nonneg (M0_nonneg D) h1.le
  have hAeq : (1 - β) * A = M0 D := by rw [hA]; field_simp
  let f : ℝ → ℝ≥0∞ := fun x => if x ≤ 0 then ENNReal.ofReal (A - D.cbar * x) else ⊤
  have hf : Measurable f := by
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_const.mul measurable_id))
  have hint : ∫⁻ d, f (0 - d) ∂D.μ = ENNReal.ofReal (A + D.cbar * ED D) := by
    rw [← lint_affine D A D.cbar hA0 D.cbar_pos.le]
    apply lintegral_congr_ae
    filter_upwards [ae_nonneg D] with d hd
    simp only [f, show (0:ℝ) - d ≤ 0 by linarith, if_true]
    congr 1; ring
  have hsup : ∀ x, (inventoryMDP D).cost x (sSPolicy 0 0 x) +
      ENNReal.ofReal β * ∫⁻ y, f y ∂((inventoryMDP D).q (x, sSPolicy 0 0 x)) ≤ f x := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · have hpt : x + ((sSPolicy 0 0 x : ℝ≥0) : ℝ) = 0 := by
        unfold sSPolicy
        split_ifs with h
        · rw [Real.coe_toNNReal _ (by linarith)]; ring
        · simp; linarith
      rw [lint_q D x _ f hf, hpt, hint, cost_eq, hpt]
      simp only [f, hx, if_true]
      rw [← ENNReal.ofReal_mul hβ.1, ← ENNReal.ofReal_add
        (by have := costarg_nonneg D x (sSPolicy 0 0 x); rwa [hpt] at this)
        (mul_nonneg hβ.1 (add_nonneg hA0 (mul_nonneg D.cbar_pos.le (ED_nonneg D))))]
      apply ENNReal.ofReal_le_ofReal
      have hite := ite_le_one' (sSPolicy 0 0 x)
      have hK := D.K_nonneg
      have ha : ((sSPolicy 0 0 x : ℝ≥0) : ℝ) = -x := by linarith
      rw [ha]
      have hED := ED_nonneg D; have hcb := D.cbar_pos
      have : D.K * (if 0 < sSPolicy 0 0 x then 1 else 0) ≤ D.K := by nlinarith
      have hM : M0 D = D.K + Lf D 0 + D.cbar * ED D := rfl
      have hA2 : A - β * A = M0 D := by rw [← hAeq]; ring
      have hp : β * (D.cbar * ED D) ≤ D.cbar * ED D := by
        have := mul_le_mul_of_nonneg_right hβ.2.le (mul_nonneg hcb.le hED); simpa using this
      rw [mul_add]
      linarith
    · simp only [f, show ¬ x ≤ 0 by linarith, if_false]; exact le_top
  calc vOpt (inventoryMDP D) β z ≤ vDisc (inventoryMDP D)
        (Policy.ofStationary (sSPolicy 0 0) (measurable_sSPolicy 0 0)) β z := iInf_le _ _
    _ ≤ f z := vDisc_stationary_le_of_super _ hc _ _ β hβ.1 f hf hsup z
    _ = _ := by simp [f, hz]

lemma mDisc_bound (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) * mDisc (inventoryMDP D) β ≤ ENNReal.ofReal (M0 D) := by
  have h1 : 0 < 1 - β := by linarith [hβ.2]
  have hm : mDisc (inventoryMDP D) β ≤ ENNReal.ofReal (M0 D / (1 - β)) := by
    calc mDisc (inventoryMDP D) β ≤ vOpt (inventoryMDP D) β 0 := iInf_le _ _
      _ ≤ _ := by simpa using vOpt_le_linear D β hβ 0 le_rfl
  calc _ ≤ ENNReal.ofReal (1 - β) * ENNReal.ofReal (M0 D / (1 - β)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul h1.le]; congr 1; field_simp




def Good (D : InventoryData) (β : ℝ) (v : ℝ → ℝ≥0∞) (φ : ℝ → ℝ≥0) : Prop :=
  0 ≤ β ∧ β < 1 ∧ Measurable v ∧ (∀ x, v x ≠ ⊤) ∧
  (∀ x (a : ℝ≥0), v x ≤ (inventoryMDP D).cost x a +
      ENNReal.ofReal β * ∫⁻ y, v y ∂((inventoryMDP D).q (x, a))) ∧
  (∀ x, v x = (inventoryMDP D).cost x (φ x) +
      ENNReal.ofReal β * ∫⁻ y, v y ∂((inventoryMDP D).q (x, φ x)))

section good
variable {D : InventoryData} {β : ℝ} {v : ℝ → ℝ≥0∞} {φ : ℝ → ℝ≥0}

lemma Good.le411 (h : Good D β v φ) (z y : ℝ) (hzy : z ≤ y) :
    v z ≤ ENNReal.ofReal (D.K + D.cbar * (y - z)) + v y := by
  obtain ⟨hβ0, -, hvm, -, hle, hφ⟩ := h
  set t := y + (φ y : ℝ) with ht
  have hty : y ≤ t := by simp [ht]
  set a : ℝ≥0 := Real.toNNReal (t - z) with ha
  have ha' : (a : ℝ) = t - z := Real.coe_toNNReal _ (by linarith)
  have h1 := hle z a
  rw [lint_q D z a v hvm, show z + (a:ℝ) = t by rw [ha']; ring] at h1
  have h2 := hφ y
  rw [lint_q D y (φ y) v hvm] at h2
  rw [h2, ← add_assoc]
  refine h1.trans ?_
  show _ ≤ _ + ENNReal.ofReal β * ∫⁻ d, v (t - d) ∂D.μ
  gcongr ?_ + _
  rw [cost_eq, cost_eq, ← ENNReal.ofReal_add (by have := D.K_nonneg; have := D.cbar_pos; nlinarith)
    (costarg_nonneg D y (φ y))]
  apply ENNReal.ofReal_le_ofReal
  rw [show z + (a:ℝ) = t by rw [ha']; ring, ha', ← ht]
  have := ite_le_one' a; have := ite_nonneg' (φ y); have hK := D.K_nonneg
  have : D.K * (if 0 < a then 1 else 0) ≤ D.K := by nlinarith
  have : 0 ≤ D.K * (if 0 < φ y then 1 else 0) := mul_nonneg hK (ite_nonneg' _)
  have : D.cbar * (t - z) = D.cbar * (y - z) + D.cbar * (φ y : ℝ) := by rw [ht]; ring
  linarith

lemma Good.lint_ne_top (h : Good D β v φ) (y : ℝ) : ∫⁻ d, v (y - d) ∂D.μ ≠ ⊤ := by
  have hb : ∀ᵐ d ∂D.μ, v (y - d) ≤ ENNReal.ofReal (D.K + D.cbar * d) + v y := by
    filter_upwards [ae_nonneg D] with d hd
    simpa using h.le411 (y - d) y (by linarith)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hb)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lint_affine D D.K D.cbar D.K_nonneg D.cbar_pos.le]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h.2.2.2.1 y⟩

noncomputable def Ev (D : InventoryData) (v : ℝ → ℝ≥0∞) (y : ℝ) : ℝ := ∫ d, (v (y - d)).toReal ∂D.μ

lemma Good.integrable (h : Good D β v φ) (y : ℝ) :
    Integrable (fun d => (v (y - d)).toReal) D.μ :=
  integrable_toReal_of_lintegral_ne_top
    ((h.2.2.1.comp (measurable_const.sub measurable_id)).aemeasurable) (h.lint_ne_top y)

lemma Good.lint_eq (h : Good D β v φ) (y : ℝ) :
    ∫⁻ d, v (y - d) ∂D.μ = ENNReal.ofReal (Ev D v y) := by
  rw [Ev, ofReal_integral_eq_lintegral_ofReal (h.integrable y)
    (Eventually.of_forall fun d => ENNReal.toReal_nonneg)]
  congr 1; funext d; rw [ENNReal.ofReal_toReal (h.2.2.2.1 _)]

lemma Ev_nonneg (D : InventoryData) (v : ℝ → ℝ≥0∞) (y : ℝ) : 0 ≤ Ev D v y :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

lemma Good.le_real (h : Good D β v φ) (x : ℝ) (a : ℝ≥0) :
    (v x).toReal ≤ D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) +
      β * Ev D v (x + a) := by
  have h1 := h.2.2.2.2.1 x a
  rw [lint_q D x a v h.2.2.1, show (fun d => v (x + a - d)) = fun d => v ((x + a) - d) from rfl,
    h.lint_eq, cost_eq, ← ENNReal.ofReal_mul h.1, ← ENNReal.ofReal_add (costarg_nonneg D x a)
    (mul_nonneg h.1 (Ev_nonneg D v _)), ← ENNReal.ofReal_toReal (h.2.2.2.1 x)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (costarg_nonneg D x a)
    (mul_nonneg h.1 (Ev_nonneg D v _)))).1 h1

lemma Good.eq_real (h : Good D β v φ) (x : ℝ) :
    (v x).toReal = D.K * (if 0 < φ x then 1 else 0) + D.cbar * (φ x : ℝ) + Lf D (x + φ x) +
      β * Ev D v (x + φ x) := by
  have h1 := h.2.2.2.2.2 x
  rw [lint_q D x _ v h.2.2.1, show (fun d => v (x + φ x - d)) = fun d => v ((x + φ x) - d) from rfl,
    h.lint_eq, cost_eq, ← ENNReal.ofReal_mul h.1, ← ENNReal.ofReal_add (costarg_nonneg D x _)
    (mul_nonneg h.1 (Ev_nonneg D v _))] at h1
  rw [h1, ENNReal.toReal_ofReal (add_nonneg (costarg_nonneg D x _)
    (mul_nonneg h.1 (Ev_nonneg D v _)))]

lemma Good.le411_real (h : Good D β v φ) (z y : ℝ) (hzy : z ≤ y) :
    (v z).toReal ≤ D.K + D.cbar * (y - z) + (v y).toReal := by
  have h1 := h.le411 z y hzy
  have hnn : 0 ≤ D.K + D.cbar * (y - z) := by
    have := D.K_nonneg; have := D.cbar_pos; nlinarith
  rw [← ENNReal.ofReal_toReal (h.2.2.2.1 y), ← ENNReal.ofReal_add hnn ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal (h.2.2.2.1 z)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn ENNReal.toReal_nonneg)).1 h1


lemma Good.le_nonneg (h : Good D β v φ) (x a : ℝ) (ha : 0 ≤ a) :
    (v x).toReal ≤ D.K + D.cbar * a + Lf D (x + a) + β * Ev D v (x + a) := by
  have h1 := h.le_real x (Real.toNNReal a)
  rw [Real.coe_toNNReal _ ha] at h1
  have := ite_le_one' (Real.toNNReal a); have := D.K_nonneg
  have : D.K * (if 0 < Real.toNNReal a then 1 else 0) ≤ D.K := by nlinarith
  linarith

lemma Good.le_zero (h : Good D β v φ) (x : ℝ) :
    (v x).toReal ≤ Lf D x + β * Ev D v x := by
  have h1 := h.le_real x 0
  simpa using h1

lemma Good.Ev_ge (h : Good D β v φ) (mr : ℝ) (hmr : ∀ x, mr ≤ (v x).toReal) (y : ℝ) :
    mr ≤ Ev D v y := by
  have := integral_mono (integrable_const mr) (h.integrable y) (fun d => hmr (y - d))
  simpa [Ev] using this

end good

section sS
variable {D : InventoryData} {β : ℝ} {v : ℝ → ℝ≥0∞} {s S : ℝ}

lemma Good.pol_lt (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) (x : ℝ) (hx : x < s) :
    (v x).toReal = D.K + D.cbar * (S - x) + Lf D S + β * Ev D v S := by
  have h1 := h.eq_real x
  have hp : sSPolicy s S x = Real.toNNReal (S - x) := by simp [sSPolicy, hx]
  have hc : ((sSPolicy s S x : ℝ≥0) : ℝ) = S - x := by rw [hp, Real.coe_toNNReal _ (by linarith)]
  have hpos : 0 < sSPolicy s S x := by rw [← NNReal.coe_pos, hc]; linarith
  rw [h1, hc, if_pos hpos, show x + (S - x) = S by ring]; ring

lemma Good.pol_ge (h : Good D β v (sSPolicy s S)) (x : ℝ) (hx : s ≤ x) :
    (v x).toReal = Lf D x + β * Ev D v x := by
  have h1 := h.eq_real x
  have hp : sSPolicy s S x = 0 := by simp [sSPolicy, not_lt.2 hx]
  rw [h1, hp]; simp

noncomputable def Gf (D : InventoryData) (β : ℝ) (v : ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  D.cbar * y + Lf D y + β * Ev D v y

lemma Good.GS_min (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) (y : ℝ) :
    Gf D β v S ≤ Gf D β v y := by
  set x := min s y - 1 with hx
  have hxs : x < s := by have := min_le_left s y; linarith
  have hxy : x < y := by have := min_le_right s y; linarith
  have h1 := h.pol_lt hsS x hxs
  have h2 := h.le_nonneg x (y - x) (by linarith)
  rw [show x + (y - x) = y by ring] at h2
  unfold Gf; nlinarith

lemma Good.vs_le_P (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) :
    (v s).toReal ≤ D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S := by
  have h2 := h.le_nonneg s (S - s) (by linarith)
  rwa [show s + (S - s) = S by ring] at h2

lemma Good.Ev_s (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) :
    Ev D v s = (D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S) + D.cbar * ED D +
      (D.μ.real {0}) * ((v s).toReal - (D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S)) := by
  set P := D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S with hP
  have hcongr : (fun d => (v (s - d)).toReal) =ᵐ[D.μ]
      fun d => (P + D.cbar * d) + ({0} : Set ℝ).indicator (fun _ => (v s).toReal - P) d := by
    filter_upwards [ae_nonneg D] with d hd
    rcases hd.lt_or_eq with hd | hd
    · have hne : d ∉ ({0} : Set ℝ) := by simp [hd.ne']
      rw [Set.indicator_of_notMem hne, h.pol_lt hsS (s - d) (by linarith), hP]; ring
    · subst hd; simp
  have i1 : Integrable (fun a : ℝ => P + D.cbar * a) D.μ := (integrable_const P).add ((int_id D).const_mul _)
  have i2 : Integrable (fun a : ℝ => ({0} : Set ℝ).indicator (fun _ => (v s).toReal - P) a) D.μ :=
    (integrable_const _).indicator (measurableSet_singleton 0)
  rw [Ev, integral_congr_ae hcongr, integral_add i1 i2,
    integral_add (integrable_const P) ((int_id D).const_mul _), integral_const, integral_const_mul,
    integral_indicator_const _ (measurableSet_singleton 0)]
  simp [ED, smul_eq_mul]

lemma Good.key_s (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) :
    Lf D s + β * (D.cbar * ED D) ≤ (1 - β) * (D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S) := by
  set P := D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S with hP
  have hQ := h.pol_ge s le_rfl
  have hE := h.Ev_s hsS
  rw [← hP] at hE
  have hQP := h.vs_le_P hsS
  rw [← hP] at hQP
  set p0 := D.μ.real {0}
  have hp0 : 0 ≤ p0 := measureReal_nonneg
  have hp1 : p0 ≤ 1 := by
    simp only [p0, measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hβ0 := h.1; have hβ1 := h.2.1
  rw [hE] at hQ
  have hbp : β * p0 ≤ 1 := by nlinarith
  have : 0 ≤ (P - (v s).toReal) * (1 - β * p0) := mul_nonneg (by linarith) (by linarith)
  nlinarith


lemma Good.s_bound (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S)
    (hlin : ∀ z ≤ 0, (v z).toReal ≤ M0 D / (1 - β) - D.cbar * z) :
    (1 - β) * D.cbar * s + Lf D s ≤ D.K + Lf D 0 + M0 D + D.cbar * ED D := by
  have hk := h.key_s hsS
  have hG := h.GS_min hsS 0
  have hβ0 := h.1; have hβ1 := h.2.1
  have h1 : 0 < 1 - β := by linarith
  have hEv0 : Ev D v 0 ≤ M0 D / (1 - β) + D.cbar * ED D := by
    have hi : Integrable (fun d : ℝ => M0 D / (1 - β) + D.cbar * d) D.μ :=
      (integrable_const _).add ((int_id D).const_mul _)
    have := integral_mono_ae (h.integrable 0) hi (by
      filter_upwards [ae_nonneg D] with d hd
      have := hlin (0 - d) (by linarith)
      linarith)
    rw [integral_add (integrable_const _) ((int_id D).const_mul _), integral_const,
      integral_const_mul] at this
    simpa [Ev, ED] using this
  unfold Gf at hG
  simp only [mul_zero, zero_add] at hG
  have hED := ED_nonneg D; have hcb := D.cbar_pos; have hK := D.K_nonneg
  have hL0 := Lf_nonneg D 0; have hM := M0_nonneg D
  have hEv0' : (1 - β) * Ev D v 0 ≤ M0 D + (1 - β) * (D.cbar * ED D) := by
    have := mul_le_mul_of_nonneg_left hEv0 h1.le
    rw [mul_add, mul_div_cancel₀ _ h1.ne'] at this; exact this
  have hEvn : 0 ≤ Ev D v 0 := Ev_nonneg D v 0

  have hP : (1 - β) * (D.K + D.cbar * (S - s) + Lf D S + β * Ev D v S) ≤
      (1 - β) * (D.K + (Lf D 0 + β * Ev D v 0) - D.cbar * s) := by
    apply mul_le_mul_of_nonneg_left _ h1.le; linarith
  have e1 : (1 - β) * (D.K + (Lf D 0 + β * Ev D v 0) - D.cbar * s) =
      (1 - β) * D.K + (1 - β) * Lf D 0 + β * ((1 - β) * Ev D v 0) - (1 - β) * D.cbar * s := by ring
  have f1 : (1 - β) * D.K ≤ D.K := by nlinarith
  have f2 : (1 - β) * Lf D 0 ≤ Lf D 0 := by nlinarith
  have f3 : β * ((1 - β) * Ev D v 0) ≤ M0 D + D.cbar * ED D := by
    have : (1 - β) * (D.cbar * ED D) ≤ D.cbar * ED D := by
      have := mul_le_mul_of_nonneg_right (show 1 - β ≤ 1 by linarith) (mul_nonneg hcb.le hED)
      simpa using this
    have h4 : 0 ≤ (1 - β) * Ev D v 0 := mul_nonneg h1.le hEvn
    have : β * ((1 - β) * Ev D v 0) ≤ (1 - β) * Ev D v 0 := by nlinarith
    linarith
  have f4 : 0 ≤ β * (D.cbar * ED D) := by positivity
  linarith

lemma Good.y0_exists (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) (mr : ℝ)
    (hmr : ∀ x, mr ≤ (v x).toReal) (hmr1 : ∃ y, (v y).toReal < mr + 1)
    (hmrM : (1 - β) * mr ≤ M0 D) (xU : ℝ) (hxU : ∀ t, xU < t → M0 D + 1 < Lf D t) :
    ∃ y0, s ≤ y0 ∧ y0 ≤ xU ∧ (v y0).toReal < mr + 1 := by
  obtain ⟨y, hy⟩ := hmr1
  have hy0 : ∃ y0, s ≤ y0 ∧ (v y0).toReal < mr + 1 := by
    rcases lt_or_ge y s with hys | hys
    · refine ⟨s, le_rfl, lt_of_le_of_lt ?_ hy⟩
      have h1 := h.vs_le_P hsS
      have h2 := h.pol_lt hsS y hys
      have := D.cbar_pos
      nlinarith
    · exact ⟨y, hys, hy⟩
  obtain ⟨y0, hs0, hv0⟩ := hy0
  refine ⟨y0, hs0, ?_, hv0⟩
  by_contra hc
  push Not at hc
  have h1 := h.pol_ge y0 hs0
  have h2 := h.Ev_ge mr hmr y0
  have h3 := hxU y0 hc
  have hβ0 := h.1
  nlinarith

lemma Good.S_upper (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S) (mr : ℝ)
    (hmr : ∀ x, mr ≤ (v x).toReal) (y0 xU : ℝ) (hy0s : s ≤ y0) (hy0U : y0 ≤ xU)
    (hy0 : (v y0).toReal < mr + 1) :
    S < xU + (D.K + 1) / D.cbar := by
  have hG := h.GS_min hsS s
  have h1 := h.pol_ge S hsS
  have h2 := h.pol_ge s le_rfl
  have h3 := h.le411_real s y0 hy0s
  have h4 := hmr S
  unfold Gf at hG
  have hcb := D.cbar_pos
  have : D.cbar * S < D.K + 1 + D.cbar * xU := by nlinarith
  have h5 : (S - xU) * D.cbar < D.K + 1 := by nlinarith
  have := (lt_div_iff₀ hcb).2 h5
  linarith


lemma Good.maxp (h : Good D β v (sSPolicy s S)) (hcont : Continuous fun x => (v x).toReal)
    (mr : ℝ) (hmr0 : 0 ≤ mr) (y0 xU b : ℝ) (hy0s : s ≤ y0) (hy0U : y0 ≤ xU)
    (hy0 : (v y0).toReal < mr + 1) (hb : -b ≤ s) (hxU0 : 0 ≤ xU) (hb0 : 0 ≤ b)
    (δ : ℝ) (hδ : 0 < δ) (hp0 : 0 < D.μ.real (Set.Ioi δ)) (Z : ℝ) (hZ : s ≤ Z) (A : ℝ)
    (hA : ∀ t ∈ Set.Icc s Z, Lf D t + D.cbar * ED D ≤ A) (hA0 : 0 ≤ A) :
    (v Z).toReal ≤ mr + (D.K + 1 + D.cbar * (xU + b)) +
      A * ((Z - s) / (δ * D.μ.real (Set.Ioi δ)) + 1 / D.μ.real (Set.Ioi δ) + 1) := by
  set p := D.μ.real (Set.Ioi δ) with hp
  set K2 := D.K + 1 + D.cbar * (xU + b) with hK2
  set R : ℝ → ℝ := fun τ => τ / (δ * p) + 1 / p + 1 with hR
  have hβ0 := h.1; have hβ1 := h.2.1
  have hcb := D.cbar_pos; have hK := D.K_nonneg; have hED := ED_nonneg D
  have hK2n : 0 ≤ K2 := by rw [hK2]; positivity
  set e : ℝ → ℝ := fun t => (v t).toReal - (mr + K2 + A * R (t - s)) with he
  have hec : ContinuousOn e (Set.Icc s Z) := by
    apply Continuous.continuousOn
    simp only [he, hR]; fun_prop
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hZ) hec
  set Mx := max (e ts) 0 with hMx
  have hMx0 : 0 ≤ Mx := le_max_right _ _
  have hdp : 0 < δ * p := mul_pos hδ hp0
  have hRge : ∀ τ, 0 ≤ τ → 1 ≤ R τ := by
    intro τ hτ; simp only [hR]; have : 0 ≤ τ / (δ * p) := div_nonneg hτ hdp.le
    have : 0 ≤ 1 / p := by positivity
    linarith
  have claim : ∀ t ∈ Set.Icc s Z, e t ≤ β * Mx := by
    intro t ht
    set τ := t - s with hτ
    have hτ0 : 0 ≤ τ := by rw [hτ]; linarith [ht.1]

    set g : ℝ → ℝ := fun d => A * ((τ - d) / (δ * p) + 1 / p + 1) with hg
    have hgi : Integrable g D.μ := by
      have : g = fun d => A * (τ / (δ * p) + 1 / p + 1) - (A / (δ * p)) * d := by
        funext d; simp only [hg]; field_simp; ring
      rw [this]; exact (integrable_const _).sub ((int_id D).const_mul _)
    set Maj : ℝ → ℝ := fun d => (mr + K2 + Mx) + D.cbar * d + (Set.Iic τ).indicator g d with hMaj
    have hi1 : Integrable (fun d : ℝ => (mr + K2 + Mx) + D.cbar * d) D.μ :=
      (integrable_const _).add ((int_id D).const_mul _)
    have hi2 : Integrable (fun d => (Set.Iic τ).indicator g d) D.μ := hgi.indicator measurableSet_Iic
    have hMaji : Integrable Maj D.μ := hi1.add hi2
    have hle1 : Ev D v t ≤ ∫ d, Maj d ∂D.μ := by
      apply integral_mono_ae (h.integrable t) hMaji
      filter_upwards [ae_nonneg D] with d hd
      simp only [hMaj]
      rcases le_or_gt d τ with hdτ | hdτ
      · rw [Set.indicator_of_mem (show d ∈ Set.Iic τ from hdτ)]
        have hmem : t - d ∈ Set.Icc s Z := ⟨by rw [hτ] at hdτ; linarith, by linarith [ht.2]⟩
        have h1 : e (t - d) ≤ e ts := hmax hmem
        have h2 : e ts ≤ Mx := le_max_left _ _
        simp only [he, hR] at h1
        simp only [hg]
        have : t - d - s = τ - d := by rw [hτ]; ring
        rw [this] at h1
        have : 0 ≤ D.cbar * d := mul_nonneg hcb.le hd
        linarith
      · rw [Set.indicator_of_notMem (show d ∉ Set.Iic τ from not_le.2 hdτ)]
        have hts' : t - d ≤ y0 := by rw [hτ] at hdτ; linarith
        have h1 := h.le411_real (t - d) y0 hts'
        have : D.cbar * (y0 - (t - d)) ≤ D.cbar * (xU + b) + D.cbar * d := by
          have : y0 - (t - d) ≤ (xU + b) + d := by linarith [ht.1]
          nlinarith
        linarith
    have hint : ∫ d, Maj d ∂D.μ ≤ (mr + K2 + Mx) + D.cbar * ED D + (A * R τ - A) := by
      have h3 : ∫ d, (Set.Iic τ).indicator g d ∂D.μ ≤ A * R τ - A := by
        have hj : Integrable (fun d => A * R τ - (A / p) * (Set.Ioi δ).indicator (fun _ => (1:ℝ)) d)
            D.μ := (integrable_const _).sub (((integrable_const _).indicator measurableSet_Ioi).const_mul _)
        have := integral_mono_ae hi2 hj (by
          filter_upwards [ae_nonneg D] with d hd
          rcases le_or_gt d τ with hdτ | hdτ
          · rw [Set.indicator_of_mem (show d ∈ Set.Iic τ from hdτ)]
            simp only [hg, hR]
            by_cases hdδ : d ∈ Set.Ioi δ
            · rw [Set.indicator_of_mem hdδ]
              have : 1 ≤ d / δ := by rw [le_div_iff₀ hδ]; simpa using hdδ.le
              have e1 : (τ - d) / (δ * p) = τ / (δ * p) - (d / δ) / p := by field_simp
              rw [e1]
              have : 1 / p ≤ (d / δ) / p := by gcongr
              have : A * (1 / p) ≤ A * ((d / δ) / p) := mul_le_mul_of_nonneg_left this hA0
              have e2 : A / p * 1 = A * (1 / p) := by ring
              nlinarith
            · rw [Set.indicator_of_notMem hdδ]
              have : 0 ≤ d / (δ * p) := div_nonneg hd hdp.le
              have e1 : (τ - d) / (δ * p) = τ / (δ * p) - d / (δ * p) := by ring
              rw [e1]; nlinarith
          · rw [Set.indicator_of_notMem (show d ∉ Set.Iic τ from not_le.2 hdτ)]
            have h1 : (Set.Ioi δ).indicator (fun _ => (1:ℝ)) d ≤ 1 := by
              by_cases hdδ : d ∈ Set.Ioi δ
              · rw [Set.indicator_of_mem hdδ]
              · rw [Set.indicator_of_notMem hdδ]; norm_num
            have h2 : 0 ≤ (Set.Ioi δ).indicator (fun _ => (1:ℝ)) d := by
              by_cases hdδ : d ∈ Set.Ioi δ
              · rw [Set.indicator_of_mem hdδ]; norm_num
              · rw [Set.indicator_of_notMem hdδ]
            have hR1 : 1 / p + 1 ≤ R τ := by
              simp only [hR]; have : 0 ≤ τ / (δ * p) := div_nonneg hτ0 hdp.le; linarith
            have : A / p * (Set.Ioi δ).indicator (fun _ => (1:ℝ)) d ≤ A / p := by
              have : 0 ≤ A / p := div_nonneg hA0 hp0.le
              nlinarith
            have : A / p ≤ A * R τ - A := by
              have := mul_le_mul_of_nonneg_left hR1 hA0
              have e3 : A * (1 / p + 1) = A / p + A := by ring
              linarith
            linarith)
        rw [integral_sub (integrable_const _) (((integrable_const _).indicator measurableSet_Ioi).const_mul _),
          integral_const, integral_const_mul, integral_indicator_const _ measurableSet_Ioi] at this
        have hU : D.μ.real Set.univ = 1 := by simp [measureReal_def]
        simp only [hU, smul_eq_mul, mul_one, one_mul] at this
        rw [← hp] at this
        have e4 : A / p * p = A := by field_simp
        linarith
      rw [show (fun d => Maj d) = fun d => ((mr + K2 + Mx) + D.cbar * d) + (Set.Iic τ).indicator g d from rfl,
        integral_add hi1 hi2, integral_add (integrable_const _) ((int_id D).const_mul _),
        integral_const, integral_const_mul]
      have hU : D.μ.real Set.univ = 1 := by simp [measureReal_def]
      simp only [hU, smul_eq_mul, one_mul]
      unfold ED at *
      linarith
    have hv := h.pol_ge t ht.1
    have hAt := hA t ht
    simp only [he]
    have hRt := hRge τ hτ0
    have f1 : 0 ≤ (1 - β) * (mr + K2) := mul_nonneg (by linarith) (by linarith)
    have f2 : 0 ≤ (1 - β) * (A * (R τ - 1)) := mul_nonneg (by linarith) (mul_nonneg hA0 (by linarith))
    have f3 : β * (D.cbar * ED D) ≤ D.cbar * ED D := by
      have := mul_le_mul_of_nonneg_right hβ1.le (mul_nonneg hcb.le hED); simpa using this
    have f4 : β * Ev D v t ≤ β * ((mr + K2 + Mx) + D.cbar * ED D + (A * R τ - A)) :=
      mul_le_mul_of_nonneg_left (hle1.trans hint) hβ0
    rw [← hτ]
    nlinarith
  have hts2 := claim ts hts
  have hets : e ts ≤ 0 := by
    by_contra hc
    push Not at hc
    have : Mx = e ts := max_eq_left hc.le
    rw [this] at hts2
    nlinarith
  have hZm : Z ∈ Set.Icc s Z := ⟨hZ, le_rfl⟩
  have := (hmax hZm).trans hets
  simp only [he, hR] at this
  linarith

end sS

end FLA_UB

namespace FLA_UB

lemma goodOfOpt (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) (s S : ℝ)
    (hopt : IsDiscOptimal (inventoryMDP D)
      (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β) :
    Good D β (vOpt (inventoryMDP D) β) (sSPolicy s S) := by
  have hc := (inventory_basic D).1
  obtain ⟨hm, heq⟩ := vDisc_stationary_eq (inventoryMDP D) hc (sSPolicy s S)
    (measurable_sSPolicy s S) β hβ.1
  have hI := inventory_discounted_structure D β hβ hβs
  have hE : vDisc (inventoryMDP D) (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β =
      vOpt (inventoryMDP D) β := funext hopt
  rw [hE] at hm heq
  exact ⟨hβ.1, hβ.2, hm, hI.1, hI.2.2.2.1, heq⟩

lemma vr_facts (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hfin : ∀ x, vOpt (inventoryMDP D) β x ≠ ⊤) :
    (∀ x, (mDisc (inventoryMDP D) β).toReal ≤ (vOpt (inventoryMDP D) β x).toReal) ∧
    (∃ y, (vOpt (inventoryMDP D) β y).toReal < (mDisc (inventoryMDP D) β).toReal + 1) ∧
    (1 - β) * (mDisc (inventoryMDP D) β).toReal ≤ M0 D ∧
    (∀ z ≤ 0, (vOpt (inventoryMDP D) β z).toReal ≤ M0 D / (1 - β) - D.cbar * z) ∧
    mDisc (inventoryMDP D) β ≠ ⊤ := by
  have hmle : ∀ x, mDisc (inventoryMDP D) β ≤ vOpt (inventoryMDP D) β x :=
    fun x => iInf_le (fun y => vOpt (inventoryMDP D) β y) x
  have hmt : mDisc (inventoryMDP D) β ≠ ⊤ := ne_top_of_le_ne_top (hfin 0) (hmle 0)
  refine ⟨fun x => ENNReal.toReal_mono (hfin x) (hmle x), ?_, ?_, ?_, hmt⟩
  · have hlt : mDisc (inventoryMDP D) β <
        ENNReal.ofReal ((mDisc (inventoryMDP D) β).toReal + 1) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hmt,
        ENNReal.ofReal_one]
      exact ENNReal.lt_add_right hmt one_ne_zero
    unfold mDisc at hlt
    obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
    exact ⟨y, ENNReal.toReal_lt_of_lt_ofReal hy⟩
  · have h := mDisc_bound D β hβ
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hβ.2]),
      ENNReal.toReal_ofReal (M0_nonneg D)] at this
  · intro z hz
    have h1 : 0 < 1 - β := by linarith [hβ.2]
    have h2 := div_nonneg (M0_nonneg D) h1.le
    have h3 : 0 ≤ -(D.cbar * z) := by nlinarith [D.cbar_pos]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (vOpt_le_linear D β hβ z hz)

lemma consts (D : InventoryData) (α0 : ℝ) (hα0s : alphaStar D < (α0 : EReal)) :
    ∃ a xU δ : ℝ, a ≤ 0 ∧ 0 ≤ xU ∧ 0 < δ ∧ 0 < D.μ.real (Set.Ioi δ) ∧
      (∀ s ≤ a, D.K + Lf D 0 + M0 D + D.cbar * ED D < (1 - α0) * D.cbar * s + Lf D s) ∧
      (∀ t, xU < t → M0 D + 1 < Lf D t) := by
  have hB := inventory_basic D
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_atTop.1 (hB.2.2.2.2.2.2.2 α0 hα0s))
    (D.K + Lf D 0 + M0 D + D.cbar * ED D + 1))
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 ((tendsto_atTop.1
    (hB.2.2.2.2.2.1.mono_left atTop_le_cocompact)) (M0 D + 2))
  have hpos : ∃ δ : ℝ, 0 < δ ∧ D.μ (Set.Ioi δ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : D.μ (⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1))) = 0 :=
      measure_iUnion_null fun n => hc _ (by positivity)
    have hU : (⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1))) = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi]
      constructor
      · rintro ⟨n, hn⟩
        exact lt_trans (by positivity) hn
      · intro hx
        exact exists_nat_one_div_lt hx
    rw [hU] at h0
    exact D.demand_pos.ne' h0
  obtain ⟨δ, hδ, hμ⟩ := hpos
  refine ⟨min a 0, max x1 0, δ, min_le_right _ _, le_max_right _ _, hδ, ?_, ?_, ?_⟩
  · exact ENNReal.toReal_pos hμ (measure_ne_top _ _)
  · intro s hs
    have := ha s (hs.trans (min_le_left _ _))
    exact lt_of_lt_of_le (by linarith : D.K + Lf D 0 + M0 D + D.cbar * ED D <
      D.K + Lf D 0 + M0 D + D.cbar * ED D + 1) this
  · intro t ht
    have := hx1 t ((le_max_left _ _).trans ht.le)
    exact lt_of_lt_of_le (by linarith : M0 D + 1 < M0 D + 2) this

noncomputable def K2 (D : InventoryData) (xU b : ℝ) : ℝ := D.K + 1 + D.cbar * (xU + b)
noncomputable def Rf (D : InventoryData) (δ τ : ℝ) : ℝ :=
  τ / (δ * D.μ.real (Set.Ioi δ)) + 1 / D.μ.real (Set.Ioi δ) + 1
noncomputable def Ap (D : InventoryData) (b t : ℝ) : ℝ :=
  max (Lf D (-b)) (Lf D (max t (-b))) + D.cbar * ED D
noncomputable def Ureal (D : InventoryData) (xU b δ z : ℝ) : ℝ :=
  if z < -b then D.K + 1 + D.cbar * (xU - z) else K2 D xU b + Ap D b z * Rf D δ (z + b)
noncomputable def Ubreal (D : InventoryData) (xU b δ w : ℝ) : ℝ :=
  D.K + 1 + D.cbar * (xU + |w| + 1) + K2 D xU b + Ap D b (w + 1) * Rf D δ (max (w + 1 + b) 0)

lemma Lf_cont (D : InventoryData) : Continuous (Lf D) := (inventory_basic D).2.2.1

lemma Lf_le_max (D : InventoryData) (x y z : ℝ) (h1 : x ≤ z) (h2 : z ≤ y) :
    Lf D z ≤ max (Lf D x) (Lf D y) :=
  (inventory_basic D).2.2.2.1.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨h1, h2⟩

lemma Ap_nonneg (D : InventoryData) (b t : ℝ) : 0 ≤ Ap D b t := by
  unfold Ap
  have := Lf_nonneg D (-b)
  have := le_max_left (Lf D (-b)) (Lf D (max t (-b)))
  have := mul_nonneg D.cbar_pos.le (ED_nonneg D)
  linarith

lemma Ap_mono (D : InventoryData) (b t t' : ℝ) (h : t ≤ t') : Ap D b t ≤ Ap D b t' := by
  unfold Ap
  have h1 := Lf_le_max D (-b) (max t' (-b)) (max t (-b)) (le_max_right _ _) (max_le_max h le_rfl)
  have h2 : max (Lf D (-b)) (Lf D (max t (-b))) ≤ max (Lf D (-b)) (Lf D (max t' (-b))) :=
    max_le (le_max_left _ _) h1
  linarith

lemma Lf_le_Ap (D : InventoryData) (b t z : ℝ) (h1 : -b ≤ t) (h2 : t ≤ z) :
    Lf D t + D.cbar * ED D ≤ Ap D b z := by
  unfold Ap
  have := Lf_le_max D (-b) (max z (-b)) t h1 (h2.trans (le_max_left _ _))
  linarith

lemma Rf_nonneg (D : InventoryData) (δ : ℝ) (hδ : 0 < δ) (hp : 0 < D.μ.real (Set.Ioi δ))
    (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Rf D δ τ := by
  unfold Rf
  have := div_nonneg hτ (mul_pos hδ hp).le
  have := div_nonneg zero_le_one hp.le
  linarith

lemma Rf_mono (D : InventoryData) (δ : ℝ) (hδ : 0 < δ) (hp : 0 < D.μ.real (Set.Ioi δ))
    (τ τ' : ℝ) (h : τ ≤ τ') : Rf D δ τ ≤ Rf D δ τ' := by
  unfold Rf
  have := (div_le_div_iff_of_pos_right (mul_pos hδ hp)).2 h
  linarith

lemma measurable_Ureal (D : InventoryData) (xU b δ : ℝ) : Measurable (Ureal D xU b δ) := by
  have hLc := Lf_cont D
  have hc : Continuous fun z => K2 D xU b + Ap D b z * Rf D δ (z + b) := by
    unfold Ap Rf; fun_prop
  unfold Ureal
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) hc.measurable

lemma continuous_Ubreal (D : InventoryData) (xU b δ : ℝ) : Continuous (Ubreal D xU b δ) := by
  have hLc := Lf_cont D
  unfold Ubreal Ap Rf; fun_prop

lemma U_le_Ub (D : InventoryData) (xU b δ : ℝ) (hxU0 : 0 ≤ xU) (hb0 : 0 ≤ b) (hδ : 0 < δ)
    (hp0 : 0 < D.μ.real (Set.Ioi δ)) (z w : ℝ) (hzw : |z - w| ≤ 1) :
    Ureal D xU b δ z ≤ Ubreal D xU b δ w := by
  have hcb := D.cbar_pos
  have hzw' := abs_le.1 hzw
  have hw := le_abs_self w
  have hw' := neg_abs_le w
  have hwa := abs_nonneg w
  have hK2 : 0 ≤ K2 D xU b := by
    unfold K2; have := mul_nonneg hcb.le (add_nonneg hxU0 hb0); linarith [D.K_nonneg]
  have hA := Ap_nonneg D b (w + 1)
  have hR := Rf_nonneg D δ hδ hp0 (max (w + 1 + b) 0) (le_max_right _ _)
  have hAR := mul_nonneg hA hR
  have h4 : 0 ≤ D.cbar * (xU + |w| + 1) := mul_nonneg hcb.le (by linarith)
  unfold Ureal Ubreal
  split_ifs with hzb
  · have : D.cbar * (xU - z) ≤ D.cbar * (xU + |w| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hcb.le
    linarith
  · push Not at hzb
    have h1 : Ap D b z ≤ Ap D b (w + 1) := Ap_mono D b z (w + 1) (by linarith)
    have h2 : Rf D δ (z + b) ≤ Rf D δ (max (w + 1 + b) 0) :=
      Rf_mono D δ hδ hp0 _ _ (le_max_of_le_left (by linarith))
    have h3 : Ap D b z * Rf D δ (z + b) ≤ Ap D b (w + 1) * Rf D δ (max (w + 1 + b) 0) :=
      mul_le_mul h1 h2 (Rf_nonneg D δ hδ hp0 _ (by linarith)) hA
    linarith [D.K_nonneg]

lemma Ub_lint (D : InventoryData) (xU b δ x : ℝ) (hxU0 : 0 ≤ xU) (hb0 : 0 ≤ b) (hδ : 0 < δ)
    (hp0 : 0 < D.μ.real (Set.Ioi δ)) :
    ∫⁻ d, ENNReal.ofReal (Ubreal D xU b δ (x - d)) ∂D.μ ≠ ⊤ := by
  have hcb := D.cbar_pos
  set C := D.K + 1 + D.cbar * (xU + |x| + 1) + K2 D xU b +
    Ap D b (x + 1) * Rf D δ (max (x + 1 + b) 0) with hCdef
  have hC : 0 ≤ C := by
    have hK2 : 0 ≤ K2 D xU b := by
      unfold K2; have := mul_nonneg hcb.le (add_nonneg hxU0 hb0); linarith [D.K_nonneg]
    have := mul_nonneg (Ap_nonneg D b (x + 1)) (Rf_nonneg D δ hδ hp0 (max (x + 1 + b) 0) (le_max_right _ _))
    have := mul_nonneg hcb.le (show 0 ≤ xU + |x| + 1 by linarith [abs_nonneg x])
    linarith [D.K_nonneg]
  have hle : ∀ᵐ d ∂D.μ, ENNReal.ofReal (Ubreal D xU b δ (x - d)) ≤
      ENNReal.ofReal (C + D.cbar * d) := by
    filter_upwards [ae_nonneg D] with d hd
    apply ENNReal.ofReal_le_ofReal
    unfold Ubreal
    have h1 : |x - d| ≤ |x| + d :=
      abs_le.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h2 : Ap D b (x - d + 1) ≤ Ap D b (x + 1) := Ap_mono D b _ _ (by linarith)
    have h3 : Rf D δ (max (x - d + 1 + b) 0) ≤ Rf D δ (max (x + 1 + b) 0) :=
      Rf_mono D δ hδ hp0 _ _ (max_le_max (by linarith) le_rfl)
    have h4 := mul_le_mul h2 h3 (Rf_nonneg D δ hδ hp0 _ (le_max_right _ _)) (Ap_nonneg D b _)
    have h5 : D.cbar * (xU + |x - d| + 1) ≤ D.cbar * (xU + |x| + 1 + d) :=
      mul_le_mul_of_nonneg_left (by linarith) hcb.le
    have h6 : D.cbar * (xU + |x| + 1 + d) = D.cbar * (xU + |x| + 1) + D.cbar * d := by ring
    linarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lint_affine D C D.cbar hC hcb.le]
  exact ENNReal.ofReal_ne_top

section sS2
variable {D : InventoryData} {β : ℝ} {v : ℝ → ℝ≥0∞} {s S : ℝ}

lemma Good.U_bound (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S)
    (hcont : Continuous fun x => (v x).toReal)
    (mr : ℝ) (hmr0 : 0 ≤ mr) (hmr : ∀ x, mr ≤ (v x).toReal) (hmr1 : ∃ y, (v y).toReal < mr + 1)
    (hmrM : (1 - β) * mr ≤ M0 D) (xU b δ : ℝ) (hxU : ∀ t, xU < t → M0 D + 1 < Lf D t)
    (hb : -b ≤ s) (hxU0 : 0 ≤ xU) (hb0 : 0 ≤ b) (hδ : 0 < δ)
    (hp0 : 0 < D.μ.real (Set.Ioi δ)) (z : ℝ) :
    (v z).toReal - mr ≤ Ureal D xU b δ z := by
  obtain ⟨y0, hy0s, hy0U, hy0⟩ := h.y0_exists hsS mr hmr hmr1 hmrM xU hxU
  have hcb := D.cbar_pos
  rcases lt_or_ge z s with hzs | hzs
  · have h1 := h.le411_real z y0 (hzs.le.trans hy0s)
    have h1' : D.cbar * (y0 - z) ≤ D.cbar * (xU - z) :=
      mul_le_mul_of_nonneg_left (by linarith) hcb.le
    have h2 : (v z).toReal - mr ≤ D.K + 1 + D.cbar * (xU - z) := by linarith
    unfold Ureal
    split_ifs with hzb
    · exact h2
    · push Not at hzb
      have h3 := Ap_nonneg D b z
      have h4 := Rf_nonneg D δ hδ hp0 (z + b) (by linarith)
      have h5 : D.cbar * (xU - z) ≤ D.cbar * (xU + b) :=
        mul_le_mul_of_nonneg_left (by linarith) hcb.le
      have h6 := mul_nonneg h3 h4
      unfold K2
      linarith
  · have hzb : ¬ z < -b := by linarith
    have hm := h.maxp hcont mr hmr0 y0 xU b hy0s hy0U hy0 hb hxU0 hb0 δ hδ hp0 z hzs (Ap D b z)
      (fun t ht => Lf_le_Ap D b t z (by linarith [ht.1]) ht.2) (Ap_nonneg D b z)
    unfold Ureal
    rw [if_neg hzb]
    have hR : (z - s) / (δ * D.μ.real (Set.Ioi δ)) + 1 / D.μ.real (Set.Ioi δ) + 1 ≤
        Rf D δ (z + b) := by
      unfold Rf
      have := (div_le_div_iff_of_pos_right (mul_pos hδ hp0)).2 (show z - s ≤ z + b by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left hR (Ap_nonneg D b z)
    unfold K2
    linarith

end sS2

end FLA_UB


namespace FLA_UB

section mil
variable {D : InventoryData} {β : ℝ} {v : ℝ → ℝ≥0∞} {φ : ℝ → ℝ≥0}

lemma Good.lhs_eq (h : Good D β v φ) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a + ENNReal.ofReal β * ∫⁻ y, v y ∂((inventoryMDP D).q (x, a)) =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) +
        β * Ev D v (x + a)) := by
  rw [lint_q D x a v h.2.2.1, show (fun d => v (x + a - d)) = fun d => v ((x + a) - d) from rfl,
    h.lint_eq, cost_eq, ← ENNReal.ofReal_mul h.1, ← ENNReal.ofReal_add (costarg_nonneg D x a)
    (mul_nonneg h.1 (Ev_nonneg D v _))]

lemma Good.Ev_cont (h : Good D β v φ) (hcont : Continuous fun x => (v x).toReal) :
    Continuous (Ev D v) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hcb := D.cbar_pos
  show ContinuousAt (fun y => ∫ d, (v (y - d)).toReal ∂D.μ) x0
  apply MeasureTheory.continuousAt_of_dominated
    (bound := fun d => D.K + D.cbar * 2 + (v (x0 + 1)).toReal + D.cbar * d)
  · exact Eventually.of_forall fun y =>
      ((h.2.2.1.comp (measurable_const.sub measurable_id)).ennreal_toReal).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show x0 - 1 < x0 by linarith) (show x0 < x0 + 1 by linarith)]
      with y hy
    filter_upwards [ae_nonneg D] with d hd
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 := h.le411_real (y - d) (x0 + 1) (by linarith [hy.1, hy.2])
    have h2 : D.cbar * (x0 + 1 - (y - d)) ≤ D.cbar * (2 + d) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) hcb.le
    have h3 : D.cbar * (2 + d) = D.cbar * 2 + D.cbar * d := by ring
    linarith
  · exact (integrable_const _).add ((int_id D).const_mul _)
  · exact Eventually.of_forall fun d =>
      (hcont.comp (continuous_id.sub continuous_const)).continuousAt

lemma Good.Ev_KConvex (h : Good D β v φ) (hK : KConvex D.K fun x => (v x).toReal) :
    KConvex D.K (Ev D v) := by
  intro x y hxy l hl0 hl1
  have hle : ∀ d, (v ((1 - l) * x + l * y - d)).toReal ≤
      (1 - l) * (v (x - d)).toReal + l * (v (y - d)).toReal + l * D.K := by
    intro d
    have := hK (x - d) (y - d) (by linarith) l hl0 hl1
    rwa [show (1 - l) * (x - d) + l * (y - d) = (1 - l) * x + l * y - d by ring] at this
  have i1 := (h.integrable x).const_mul (1 - l)
  have i2 := (h.integrable y).const_mul l
  have i12 : Integrable (fun d => (1 - l) * (v (x - d)).toReal + l * (v (y - d)).toReal) D.μ :=
    i1.add i2
  have i3 : Integrable (fun d => (1 - l) * (v (x - d)).toReal + l * (v (y - d)).toReal + l * D.K)
    D.μ := i12.add (integrable_const _)
  have hm := integral_mono (h.integrable ((1 - l) * x + l * y)) i3 hle
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const] at hm
  simpa [Ev] using hm

lemma Gf_KConvex (h : Good D β v φ) (hK : KConvex D.K fun x => (v x).toReal) :
    KConvex D.K (Gf D β v) := by
  intro x y hxy l hl0 hl1
  have hE := h.Ev_KConvex hK x y hxy l hl0 hl1
  have hL : Lf D ((1 - l) * x + l * y) ≤ (1 - l) * Lf D x + l * Lf D y := by
    have := (inventory_basic D).2.2.2.1.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0:ℝ) ≤ 1 - l by linarith) hl0.le (by ring)
    simp only [smul_eq_mul] at this
    exact this
  have hβ0 := h.1
  have hβ1 := h.2.1
  have h1 := mul_le_mul_of_nonneg_left hE hβ0
  have h2 : β * (l * D.K) ≤ l * D.K := by
    have := mul_nonneg hl0.le D.K_nonneg
    nlinarith
  unfold Gf
  nlinarith

end mil

section mil2
variable {D : InventoryData} {β : ℝ} {v : ℝ → ℝ≥0∞} {s S : ℝ}

lemma Good.G_coercive (h : Good D β v (sSPolicy s S)) (hsS : s ≤ S)
    (hβs : alphaStar D < (β : EReal)) :
    Tendsto (Gf D β v) (cocompact ℝ) atTop := by
  have hcb := D.cbar_pos
  have hβ0 := h.1
  rw [cocompact_eq_atBot_atTop]
  refine Tendsto.sup ?_ ?_
  · have hEv : ∀ y, y < s →
        D.K + D.cbar * S + Lf D S + β * Ev D v S - D.cbar * y ≤ Ev D v y := by
      intro y hy
      have hi : Integrable (fun _ : ℝ =>
          D.K + D.cbar * S + Lf D S + β * Ev D v S - D.cbar * y) D.μ := integrable_const _
      have := integral_mono_ae hi (h.integrable y) (by
        filter_upwards [ae_nonneg D] with d hd
        rw [h.pol_lt hsS (y - d) (by linarith)]
        have := mul_nonneg hcb.le hd
        linarith)
      simpa [Ev] using this
    have hgr := (inventory_basic D).2.2.2.2.2.2.2 β hβs
    have hgr' := tendsto_atTop_add_const_right atBot
      (β * (D.K + D.cbar * S + Lf D S + β * Ev D v S)) hgr
    refine tendsto_atTop_mono' atBot ?_ hgr'
    filter_upwards [eventually_lt_atBot s] with y hy
    have h1 := hEv y hy
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0
    show (1 - β) * D.cbar * y + ∫ d, D.h (y - d) ∂D.μ +
      β * (D.K + D.cbar * S + Lf D S + β * Ev D v S) ≤ Gf D β v y
    unfold Gf
    unfold Lf at h2 ⊢
    linarith
  · refine tendsto_atTop_mono (fun y => ?_) (tendsto_id.const_mul_atTop hcb)
    unfold Gf
    have := Lf_nonneg D y
    have := mul_nonneg hβ0 (Ev_nonneg D v y)
    simp only [id]
    linarith

lemma Good.opt_of (h : Good D β v (sSPolicy s S)) (hvopt : v = vOpt (inventoryMDP D) β)
    (s' S' : ℝ) (hsS' : s' ≤ S') (hS : ∀ y, Gf D β v S' ≤ Gf D β v y)
    (hthr : Gf D β v s' = D.K + Gf D β v S')
    (hlow : ∀ x, x < s' → D.K + Gf D β v S' < Gf D β v x)
    (hKy : ∀ x, s' ≤ x → ∀ y, x ≤ y → Gf D β v x ≤ D.K + Gf D β v y)
    (ψ : ℝ → ℝ≥0) (hψm : Measurable ψ)
    (hψ : ∀ x, (ψ x = 0 ∧ s' ≤ x) ∨ (ψ x = Real.toNNReal (S' - x) ∧ x ≤ s')) :
    IsDiscOptimal (inventoryMDP D) (Policy.ofStationary ψ hψm) β := by
  have hcb := D.cbar_pos
  have hK0 := D.K_nonneg
  have hrep : ∀ x, ∃ a : ℝ, 0 ≤ a ∧
      (v x).toReal + D.cbar * x = D.K * (if 0 < sSPolicy s S x then 1 else 0) +
        Gf D β v (x + a) ∧ (0 < sSPolicy s S x ∨ a = 0) := by
    intro x
    refine ⟨(sSPolicy s S x : ℝ), NNReal.coe_nonneg _, ?_, ?_⟩
    · rw [h.eq_real x]; unfold Gf; ring
    · rcases eq_zero_or_pos (sSPolicy s S x) with h0 | h0
      · right; rw [h0]; rfl
      · left; exact h0
  have hhi : ∀ x, s' ≤ x → Gf D β v x ≤ (v x).toReal + D.cbar * x := by
    intro x hx
    obtain ⟨a, ha, he, hc⟩ := hrep x
    rw [he]
    rcases hc with hc | hc
    · rw [if_pos hc, mul_one]; exact hKy x hx (x + a) (by linarith)
    · subst hc
      have := mul_nonneg hK0 (ite_nonneg' (sSPolicy s S x))
      rw [add_zero]; linarith
  have hlo : ∀ x, x ≤ s' → D.K + Gf D β v S' ≤ (v x).toReal + D.cbar * x := by
    intro x hx
    obtain ⟨a, ha, he, hc⟩ := hrep x
    rw [he]
    rcases hc with hc | hc
    · rw [if_pos hc, mul_one]; linarith [hS (x + a)]
    · subst hc
      have := mul_nonneg hK0 (ite_nonneg' (sSPolicy s S x))
      rw [add_zero]
      rcases hx.lt_or_eq with hx | hx
      · linarith [hlow x hx]
      · subst hx; linarith [hthr]
  have hsup : ∀ x, (inventoryMDP D).cost x (ψ x) + ENNReal.ofReal β *
      ∫⁻ y, v y ∂((inventoryMDP D).q (x, ψ x)) ≤ v x := by
    intro x
    rw [h.lhs_eq x (ψ x), ← ENNReal.ofReal_toReal (h.2.2.2.1 x)]
    apply ENNReal.ofReal_le_ofReal
    rcases hψ x with ⟨h0, hx⟩ | ⟨h0, hx⟩
    · rw [h0]
      have := hhi x hx
      unfold Gf at this
      simp only [lt_irrefl, if_false, NNReal.coe_zero, mul_zero, add_zero, zero_add]
      linarith
    · have hc : ((ψ x : ℝ≥0) : ℝ) = S' - x := by rw [h0, Real.coe_toNNReal _ (by linarith)]
      rw [hc, show x + (S' - x) = S' by ring]
      have := hlo x hx
      have := ite_le_one' (ψ x)
      have : D.K * (if 0 < ψ x then 1 else 0) ≤ D.K := by nlinarith
      unfold Gf at *
      linarith
  intro x
  have hc := (inventory_basic D).1
  refine le_antisymm ?_ (iInf_le _ _)
  have := vDisc_stationary_le_of_super (inventoryMDP D) hc ψ hψm β h.1 v h.2.2.1 hsup x
  rw [hvopt] at this
  exact this

end mil2

lemma Galpha_eq (D : InventoryData) (α : ℝ) (φ : ℝ → ℝ≥0)
    (h : Good D α (vOpt (inventoryMDP D) α) φ) (x : ℝ) :
    Galpha D α x = ((Gf D α (vOpt (inventoryMDP D) α) x : ℝ) : EReal) := by
  unfold Galpha
  rw [h.lint_eq, ← ENNReal.ofReal_mul h.1, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg h.1 (Ev_nonneg _ _ _)), ← EReal.coe_add]
  congr 1

end FLA_UB

theorem solution (D : InventoryData) (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hαstar : alphaStar D < (α : EReal)) :
    (∀ x, Galpha D α x ≠ ⊤) ∧
    (∃ S : ℝ, ∀ x, Galpha D α S ≤ Galpha D α x) ∧
    ∀ S : ℝ, (∀ x, Galpha D α S ≤ Galpha D α x) →
      BddBelow {x : ℝ | x ≤ S ∧ Galpha D α x ≤ (D.K : EReal) + Galpha D α S} ∧
      IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy (lowerThreshold (Galpha D α) D.K S) S)
          (measurable_sSPolicy _ _)) α ∧
      IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicyLe (lowerThreshold (Galpha D α) D.K S) S)
          (measurable_sSPolicyLe _ _)) α := by
  obtain ⟨hfin, hcont, hKc, -, s0, S0, hs0S0, hopt0⟩ :=
    inventory_discounted_structure D α hα hαstar
  have hG := FLA_UB.goodOfOpt D α hα hαstar s0 S0 hopt0
  have hEq := FLA_UB.Galpha_eq D α _ hG
  have hGc : Continuous (FLA_UB.Gf D α (vOpt (inventoryMDP D) α)) := by
    have h1 := FLA_UB.Lf_cont D
    have h2 := hG.Ev_cont hcont
    unfold FLA_UB.Gf
    fun_prop
  have hco := hG.G_coercive hs0S0 hαstar
  have hGK := FLA_UB.Gf_KConvex hG hKc
  have hmin_iff : ∀ S, (∀ x, Galpha D α S ≤ Galpha D α x) ↔
      ∀ x, FLA_UB.Gf D α (vOpt (inventoryMDP D) α) S ≤ FLA_UB.Gf D α (vOpt (inventoryMDP D) α) x := by
    intro S
    simp only [hEq, EReal.coe_le_coe_iff]
  have hset : ∀ S, {x : ℝ | x ≤ S ∧ Galpha D α x ≤ (D.K : EReal) + Galpha D α S} =
      {x | x ≤ S ∧ FLA_UB.Gf D α (vOpt (inventoryMDP D) α) x ≤
        D.K + FLA_UB.Gf D α (vOpt (inventoryMDP D) α) S} := by
    intro S
    ext x
    simp only [hEq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ⟨fun x => by rw [hEq]; exact EReal.coe_ne_top _, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hGc.exists_forall_le hco
    exact ⟨S, (hmin_iff S).2 hS⟩
  · intro S hS
    have hS' := (hmin_iff S).1 hS
    obtain ⟨hbdd, hle, hthr, hlow, hKy⟩ := KConvex_sS D.K D.K_nonneg _ hGK hGc hco S hS'
    have hlt : lowerThreshold (Galpha D α) D.K S =
        sInf {x | x ≤ S ∧ FLA_UB.Gf D α (vOpt (inventoryMDP D) α) x ≤
          D.K + FLA_UB.Gf D α (vOpt (inventoryMDP D) α) S} := by
      unfold lowerThreshold
      rw [hset S]
    rw [← hlt] at hle hthr hlow hKy
    refine ⟨by rw [hset S]; exact hbdd, ?_, ?_⟩
    · refine hG.opt_of rfl _ S hle hS' hthr hlow hKy _ _ fun x => ?_
      by_cases hx : x < lowerThreshold (Galpha D α) D.K S
      · right; exact ⟨by simp [sSPolicy, hx], hx.le⟩
      · left; exact ⟨by simp [sSPolicy, hx], not_lt.1 hx⟩
    · refine hG.opt_of rfl _ S hle hS' hthr hlow hKy _ _ fun x => ?_
      by_cases hx : x ≤ lowerThreshold (Galpha D α) D.K S
      · right; exact ⟨by simp [sSPolicyLe, hx], hx⟩
      · left; exact ⟨by simp [sSPolicyLe, hx], (not_le.1 hx).le⟩
