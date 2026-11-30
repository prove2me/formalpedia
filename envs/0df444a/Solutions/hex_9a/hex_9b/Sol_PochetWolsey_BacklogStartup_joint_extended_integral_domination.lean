-- Prove2me | solution 1 for PochetWolsey.BacklogStartup.joint_extended_integral_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:27.621597+00:00
-- url     : https://prove2.me/submissions/c93c2c93-27e9-4ad6-b771-2840c3421bf0

import Mathlib
import Definitions.hex_82.hex_4d.Def_PochetWolsey_BacklogStartup_JointModel

namespace PochetWolsey.BacklogStartup

noncomputable section

def planS {n : ℕ} (d a w : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc (m + 1) n, period d u * period a u *
    ∏ j ∈ Finset.Ico (m + 1) u, (1 - switchOff w j)

def planR {n : ℕ} (d y a z : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 m, period d u * (1 - period y u - period a u) *
    ∏ j ∈ Finset.Ioc u m, (1 - period z j)

def mkPlan {n : ℕ} (d y z w a : Fin n → ℝ) : JointPoint n where
  x := fun i => period d (i.val + 1) + (planS d a w (i.val + 1) - planR d y a z (i.val + 1))
                 - (planS d a w i.val - planR d y a z i.val)
  s := fun i => planS d a w i.val
  r := fun i => planR d y a z i.val
  y := y
  z := z
  w := w

def CAff (f : ℝ → ℝ) (m : ℝ) : Prop :=
  MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ico (0:ℝ) 1)) ∧
    ∫ θ in Set.Ico (0:ℝ) 1, f θ = m

end

end PochetWolsey.BacklogStartup

namespace PochetWolsey.BacklogStartup
open MeasureTheory

theorem CAff.congr {f g : ℝ → ℝ} {m : ℝ} (hf : CAff f m) (h : ∀ θ ∈ Set.Ico (0:ℝ) 1, f θ = g θ) :
    CAff g m := by
  have hae : f =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)] g :=
    (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall h)
  refine ⟨hf.1.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  exact hf.2

theorem caff_vol : volume (Set.Ico (0:ℝ) 1) = 1 := by
  simp [Real.volume_Ico]

instance caff_prob : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact caff_vol⟩

theorem CAff.const (k : ℝ) : CAff (fun _ => k) k := by
  refine ⟨integrable_const k, ?_⟩
  simp [Measure.real]

theorem CAff.add {f g : ℝ → ℝ} {m m' : ℝ} (hf : CAff f m) (hg : CAff g m') :
    CAff (fun θ => f θ + g θ) (m + m') := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1, hf.2, hg.2]

theorem CAff.sub {f g : ℝ → ℝ} {m m' : ℝ} (hf : CAff f m) (hg : CAff g m') :
    CAff (fun θ => f θ - g θ) (m - m') := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2]

theorem CAff.mul_left {f : ℝ → ℝ} {m : ℝ} (c : ℝ) (hf : CAff f m) :
    CAff (fun θ => c * f θ) (c * m) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul, hf.2]

theorem CAff.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, CAff (f i) (m i)) :
    CAff (fun θ => ∑ i ∈ s, f i θ) (∑ i ∈ s, m i) := by
  refine ⟨integrable_finsetSum s (fun i hi => (h i hi).1), ?_⟩
  rw [integral_finsetSum s (fun i hi => (h i hi).1)]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).2)

theorem CAff.exists_le {f : ℝ → ℝ} {m : ℝ} (hf : CAff f m) :
    ∃ θ ∈ Set.Ico (0:ℝ) 1, f θ ≤ m := by
  have hN : volume.restrict (Set.Ico (0:ℝ) 1) (Set.Ico (0:ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl]
    simp
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_integral hf.1 hN
  refine ⟨x, by simpa using hx, ?_⟩
  rw [← hf.2]; exact hle

theorem caff_indicator (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CAff (fun θ => (Set.Iio t).indicator (fun _ => (1:ℝ)) θ) t := by
  refine ⟨(integrable_const (1:ℝ)).indicator measurableSet_Iio, ?_⟩
  show ∫ θ in Set.Ico (0:ℝ) 1, (Set.Iio t).indicator 1 θ = t
  rw [integral_indicator_one measurableSet_Iio]
  rw [Measure.real, Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio t ∩ Set.Ico (0:ℝ) 1 = Set.Ico 0 t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 ht1⟩
  rw [this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0]

theorem caff_ceil_eq (a θ : ℝ) (hθ : θ ∈ Set.Ico (0:ℝ) 1) :
    ((⌊a⌋ : ℤ) : ℝ) + (Set.Iio (Int.fract a)).indicator (fun _ => (1:ℝ)) θ
      = ((⌈a - θ⌉ : ℤ) : ℝ) := by
  obtain ⟨h0, h1⟩ := hθ
  have hf0 := Int.fract_nonneg a
  have hf1 := Int.fract_lt_one a
  have ha : a = (⌊a⌋ : ℝ) + Int.fract a := (Int.floor_add_fract a).symm
  by_cases hlt : θ < Int.fract a
  · rw [Set.indicator_of_mem (show θ ∈ Set.Iio (Int.fract a) from hlt)]
    have : ⌈a - θ⌉ = ⌊a⌋ + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; push_cast; ring
  · rw [Set.indicator_of_notMem (show θ ∉ Set.Iio (Int.fract a) from hlt)]
    push Not at hlt
    have : ⌈a - θ⌉ = ⌊a⌋ := by
      rw [Int.ceil_eq_iff]; constructor <;> linarith
    rw [this, add_zero]

theorem CAff.ceil (a : ℝ) : CAff (fun θ => ((⌈a - θ⌉ : ℤ) : ℝ)) a := by
  have h := (CAff.const ((⌊a⌋ : ℤ) : ℝ)).add
    (caff_indicator (Int.fract a) (Int.fract_nonneg a) (Int.fract_lt_one a).le)
  rw [Int.floor_add_fract] at h
  exact h.congr (fun θ hθ => caff_ceil_eq a θ hθ)

end PochetWolsey.BacklogStartup

namespace PochetWolsey.BacklogStartup

theorem pf_period_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : period v (i.val + 1) = v i := by
  unfold period
  rw [dif_pos ⟨by omega, i.isLt⟩]
  congr 1

theorem pf_period_out {n : ℕ} (v : Fin n → ℝ) (t : ℕ) (h : ¬ (1 ≤ t ∧ t ≤ n)) :
    period v t = 0 := by
  unfold period; rw [dif_neg h]

theorem pf_stock {n : ℕ} (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ n) :
    stock (fun j : Fin (n + 1) => f j.val) m = f m := by
  unfold stock; rw [dif_pos hm]

theorem pf_period_nonneg {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℕ) :
    0 ≤ period v t := by
  unfold period; split_ifs <;> simp [hv]

theorem pf_period_le_one {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i ≤ 1) (t : ℕ) :
    period v t ≤ 1 := by
  unfold period; split_ifs <;> simp [hv]

theorem pf_bin_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : Binary v) (i : Fin n) : 0 ≤ v i := by
  rcases hv i with h | h <;> simp [h]

theorem pf_bin_le_one {n : ℕ} {v : Fin n → ℝ} (hv : Binary v) (i : Fin n) : v i ≤ 1 := by
  rcases hv i with h | h <;> simp [h]

theorem pf_S_rec {n : ℕ} (d a w : Fin n → ℝ) (m : ℕ) (hm : m + 1 ≤ n) :
    planS d a w m = period d (m + 1) * period a (m + 1) +
      (1 - switchOff w (m + 1)) * planS d a w (m + 1) := by
  unfold planS
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mem_Ico] at hu
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
  ring

theorem pf_R_rec {n : ℕ} (d y a z : Fin n → ℝ) (m : ℕ) :
    planR d y a z (m + 1) = period d (m + 1) * (1 - period y (m + 1) - period a (m + 1)) +
      (1 - period z (m + 1)) * planR d y a z m := by
  unfold planR
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mem_Icc] at hu
  rw [Finset.prod_Ioc_succ_top (by omega)]
  ring

theorem pf_S_nonneg {n : ℕ} (d a w : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (ha : Binary a)
    (hw : Binary w) (m : ℕ) : 0 ≤ planS d a w m := by
  unfold planS
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg (mul_nonneg (pf_period_nonneg d hd u) (pf_period_nonneg a (pf_bin_nonneg ha) u))
  apply Finset.prod_nonneg
  intro j _
  unfold switchOff
  linarith [pf_period_le_one w (pf_bin_le_one hw) (j + 1)]

theorem pf_S_le {n : ℕ} (d a w : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (ha : Binary a)
    (hw : Binary w) (m : ℕ) : planS d a w m ≤ ∑ u ∈ Finset.Ioc m n, period d u := by
  unfold planS
  rw [Finset.Icc_add_one_left_eq_Ioc]
  apply Finset.sum_le_sum
  intro u _
  have h1 := pf_period_nonneg d hd u
  have h2 := pf_period_nonneg a (pf_bin_nonneg ha) u
  have h3 := pf_period_le_one a (pf_bin_le_one ha) u
  have hp0 : 0 ≤ ∏ j ∈ Finset.Ico (m + 1) u, (1 - switchOff w j) := by
    apply Finset.prod_nonneg; intro j _; unfold switchOff
    linarith [pf_period_le_one w (pf_bin_le_one hw) (j + 1)]
  have hp1 : ∏ j ∈ Finset.Ico (m + 1) u, (1 - switchOff w j) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j _; unfold switchOff
      linarith [pf_period_le_one w (pf_bin_le_one hw) (j + 1)]
    · intro j _; unfold switchOff
      linarith [pf_period_nonneg w (pf_bin_nonneg hw) (j + 1)]
  calc period d u * period a u * ∏ j ∈ Finset.Ico (m + 1) u, (1 - switchOff w j)
      ≤ period d u * period a u * 1 := by
        apply mul_le_mul_of_nonneg_left hp1 (mul_nonneg h1 h2)
    _ ≤ period d u * 1 * 1 := by gcongr
    _ = period d u := by ring

theorem pf_beta_nonneg {n : ℕ} (y a : Fin n → ℝ) (hay : ∀ t, a t + y t ≤ 1) (u : ℕ) :
    0 ≤ 1 - period y u - period a u := by
  unfold period; split_ifs with h
  · linarith [hay ⟨u - 1, by omega⟩]
  · norm_num

theorem pf_beta_le_one {n : ℕ} (y a : Fin n → ℝ) (hy : Binary y) (ha : Binary a) (u : ℕ) :
    1 - period y u - period a u ≤ 1 := by
  linarith [pf_period_nonneg y (pf_bin_nonneg hy) u, pf_period_nonneg a (pf_bin_nonneg ha) u]

theorem pf_R_nonneg {n : ℕ} (d y a z : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (hz : Binary z) (hay : ∀ t, a t + y t ≤ 1) (m : ℕ) : 0 ≤ planR d y a z m := by
  unfold planR
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg (mul_nonneg (pf_period_nonneg d hd u) (pf_beta_nonneg y a hay u))
  apply Finset.prod_nonneg
  intro j _
  linarith [pf_period_le_one z (pf_bin_le_one hz) j]

theorem pf_R_le {n : ℕ} (d y a z : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (hy : Binary y)
    (ha : Binary a) (hz : Binary z) (hay : ∀ t, a t + y t ≤ 1) (m : ℕ) :
    planR d y a z m ≤ ∑ u ∈ Finset.Ioc 0 m, period d u := by
  unfold planR
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  apply Finset.sum_le_sum
  intro u _
  have h1 := pf_period_nonneg d hd u
  have h2 := pf_beta_nonneg y a hay u
  have h3 := pf_beta_le_one y a hy ha u
  have hp1 : ∏ j ∈ Finset.Ioc u m, (1 - period z j) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j _; linarith [pf_period_le_one z (pf_bin_le_one hz) j]
    · intro j _; linarith [pf_period_nonneg z (pf_bin_nonneg hz) j]
  calc period d u * (1 - period y u - period a u) * ∏ j ∈ Finset.Ioc u m, (1 - period z j)
      ≤ period d u * (1 - period y u - period a u) * 1 := by
        apply mul_le_mul_of_nonneg_left hp1 (mul_nonneg h1 h2)
    _ ≤ period d u * 1 * 1 := by gcongr
    _ = period d u := by ring

theorem pf_x_eq {n : ℕ} (d y z w a : Fin n → ℝ) (i : Fin n) :
    (mkPlan d y z w a).x i = d i * y i + switchOff w (i.val + 1) * planS d a w (i.val + 1)
      + z i * planR d y a z i.val := by
  show period d (i.val + 1) + (planS d a w (i.val + 1) - planR d y a z (i.val + 1))
                 - (planS d a w i.val - planR d y a z i.val) = _
  rw [pf_S_rec d a w i.val (by omega), pf_R_rec]
  simp only [pf_period_succ]
  ring

theorem mkPlan_feasible {n : ℕ} (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (M : ℝ)
    (hM : demandSum d 1 n ≤ M) (y z w a : Fin n → ℝ)
    (hy : Binary y) (hz : Binary z) (hw : Binary w) (ha : Binary a)
    (hsw : ∀ t ∈ Finset.Icc 1 n,
      period z t - switchOff w (t - 1) = period y t - setupState y0 y (t - 1))
    (hzy : ∀ t, z t ≤ y t) (hay : ∀ t, a t + y t ≤ 1) :
    mkPlan d y z w a ∈ JointFeasible y0 d M := by
  
  have hx : ∀ i : Fin n, 0 ≤ (mkPlan d y z w a).x i ∧
      (mkPlan d y z w a).x i ≤ M * y i := by
    intro i
    rw [pf_x_eq]
    have hS0 := pf_S_nonneg d a w hd ha hw (i.val + 1)
    have hR0 := pf_R_nonneg d y a z hd hz hay i.val
    have hSl := pf_S_le d a w hd ha hw (i.val + 1)
    have hRl := pf_R_le d y a z hd hy ha hz hay i.val
    have hw0 : 0 ≤ switchOff w (i.val + 1) := pf_period_nonneg w (pf_bin_nonneg hw) _
    have hw1 : switchOff w (i.val + 1) ≤ 1 := pf_period_le_one w (pf_bin_le_one hw) _
    have hz0 := pf_bin_nonneg hz i
    have hz1 := pf_bin_le_one hz i
    have hd0 := hd i
    have hy0 := pf_bin_nonneg hy i
    refine ⟨by positivity, ?_⟩
    rcases hy i with h | h
    · 
      have hzi : z i = 0 := le_antisymm (h ▸ hzy i) hz0
      have hwi : switchOff w (i.val + 1) = 0 := by
        by_cases hlt : i.val + 1 < n
        · have := hsw (i.val + 2) (by rw [Finset.mem_Icc]; omega)
          have e1 : (i.val + 2 - 1) = i.val + 1 := by omega
          rw [e1] at this
          have e2 : setupState y0 y (i.val + 1) = 0 := by
            unfold setupState; rw [if_neg (by omega), pf_period_succ, h]
          rw [e2] at this
          have hz2 : period z (i.val + 2) ≤ period y (i.val + 2) := by
            have := pf_period_succ z ⟨i.val + 1, hlt⟩
            have := pf_period_succ y ⟨i.val + 1, hlt⟩
            simp only at *
            linarith [hzy ⟨i.val + 1, hlt⟩]
          linarith
        · unfold switchOff; exact pf_period_out w _ (by omega)
      rw [h, hzi, hwi]; simp
    · 
      have hsplit : demandSum d 1 n = (∑ u ∈ Finset.Ioc 0 i.val, period d u) + d i +
          ∑ u ∈ Finset.Ioc (i.val + 1) n, period d u := by
        unfold demandSum
        rw [show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_add_one_left_eq_Ioc 0 n,
          ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (i.val + 1)) (by omega : i.val + 1 ≤ n),
          Finset.sum_Ioc_succ_top (Nat.zero_le _), pf_period_succ]
      simp only [h, mul_one]
      nlinarith
  refine ⟨⟨fun i => (hx i).1, fun i => pf_S_nonneg d a w hd ha hw i.val,
    fun i => pf_R_nonneg d y a z hd hz hay i.val, ?_, ?_⟩, hy, hz, hw, ?_⟩
  · show stock (fun i : Fin (n + 1) => planR d y a z i.val) 0 = 0
    unfold stock planR; simp
  · intro t ht
    refine ⟨hsw t ht, ?_⟩
    rw [Finset.mem_Icc] at ht
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, t = i.val + 1 := ⟨⟨t - 1, by omega⟩, by simp; omega⟩
    show period z (i.val + 1) ≤ period y (i.val + 1)
    rw [pf_period_succ, pf_period_succ]; exact hzy i
  · intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, t = i.val + 1 := ⟨⟨t - 1, by omega⟩, by simp; omega⟩
    show stock (fun j : Fin (n + 1) => planS d a w j.val) (i.val + 1 - 1)
        - stock (fun j : Fin (n + 1) => planR d y a z j.val) (i.val + 1 - 1)
        + period (mkPlan d y z w a).x (i.val + 1) =
      period d (i.val + 1) + stock (fun j : Fin (n + 1) => planS d a w j.val) (i.val + 1)
        - stock (fun j : Fin (n + 1) => planR d y a z j.val) (i.val + 1) ∧
      period (mkPlan d y z w a).x (i.val + 1) ≤ M * period y (i.val + 1)
    have hi := i.isLt
    simp only [pf_period_succ, Nat.add_sub_cancel]
    rw [pf_stock _ _ (by omega), pf_stock _ _ (by omega), pf_stock _ _ (by omega),
      pf_stock _ _ (by omega)]
    refine ⟨?_, (hx i).2⟩
    show planS d a w i.val - planR d y a z i.val +
      (period d (i.val + 1) + (planS d a w (i.val + 1) - planR d y a z (i.val + 1))
                 - (planS d a w i.val - planR d y a z i.val)) = _
    rw [pf_period_succ]
    ring

end PochetWolsey.BacklogStartup

namespace PochetWolsey.BacklogStartup

noncomputable section

open Finset

section Acc
variable {n : ℕ}

lemma rd_period_fin (v : Fin n → ℝ) (i : Fin n) : period v (i.val + 1) = v i := by
  unfold period
  rw [dif_pos (by omega)]
  congr 1

lemma rd_period_of (v : Fin n → ℝ) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n) :
    period v t = v ⟨t - 1, by omega⟩ := by
  unfold period
  rw [dif_pos ⟨h1, h2⟩]

lemma rd_period_out (v : Fin n → ℝ) (t : ℕ) (h : ¬ (1 ≤ t ∧ t ≤ n)) : period v t = 0 := by
  unfold period
  rw [dif_neg h]

lemma rd_stock_fin (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : stock v i.val = v i := by
  unfold stock
  rw [dif_pos (by omega)]

def Wc (w : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, switchOff w i

def Zc (z : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, period z (i + 1)

lemma Wc_succ (w : Fin n → ℝ) (j : ℕ) : Wc w (j + 1) = Wc w j + switchOff w j := by
  unfold Wc; rw [sum_range_succ]

lemma Zc_succ (z : Fin n → ℝ) (j : ℕ) : Zc z (j + 1) = Zc z j + period z (j + 1) := by
  unfold Zc; rw [sum_range_succ]

lemma ceil_step {a b : ℝ} (h1 : a ≤ b) (h2 : b ≤ a + 1) : ⌈a⌉ ≤ ⌈b⌉ ∧ ⌈b⌉ ≤ ⌈a⌉ + 1 := by
  refine ⟨Int.ceil_mono h1, ?_⟩
  have := Int.ceil_mono h2
  rwa [Int.ceil_add_one] at this

lemma prod_steps_Ico (f : ℕ → ℤ) (a : ℕ) :
    ∀ b, a ≤ b → (∀ j, a ≤ j → j < b → f j ≤ f (j + 1) ∧ f (j + 1) ≤ f j + 1) →
      ∏ j ∈ Ico a b, (1 - ((f (j + 1) - f j : ℤ) : ℝ)) = if f b = f a then 1 else 0 := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simp
  | succ b hab ih =>
    intro hstep
    rw [prod_Ico_succ_top hab, ih (fun j h1 h2 => hstep j h1 (by omega))]
    have hmono : ∀ j, a ≤ j → j ≤ b → f a ≤ f j := by
      intro j hj1 hj2
      induction j, hj1 using Nat.le_induction with
      | base => exact le_refl _
      | succ j hj ihj => exact (ihj (by omega)).trans (hstep j hj (by omega)).1
    have h1 := hmono b hab le_rfl
    obtain ⟨hs1, hs2⟩ := hstep b hab (by omega)
    by_cases hb : f b = f a
    · rw [if_pos hb]
      by_cases hb' : f (b + 1) = f b
      · rw [if_pos (hb'.trans hb), hb']; simp
      · have : f (b + 1) = f b + 1 := by omega
        rw [if_neg (by omega), this]; push_cast; ring
    · rw [if_neg hb, if_neg (by omega)]; ring

lemma prod_steps_Ioc (f : ℕ → ℤ) (a : ℕ) :
    ∀ b, a ≤ b → (∀ j, a < j → j ≤ b → f (j - 1) ≤ f j ∧ f j ≤ f (j - 1) + 1) →
      ∏ j ∈ Ioc a b, (1 - ((f j - f (j - 1) : ℤ) : ℝ)) = if f b = f a then 1 else 0 := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simp
  | succ b hab ih =>
    intro hstep
    rw [prod_Ioc_succ_top hab, ih (fun j h1 h2 => hstep j h1 (by omega))]
    have hmono : ∀ j, a ≤ j → j ≤ b → f a ≤ f j := by
      intro j hj1 hj2
      induction j, hj1 using Nat.le_induction with
      | base => exact le_refl _
      | succ j hj ihj =>
        have := (hstep (j + 1) (by omega) (by omega)).1
        simp only [Nat.add_sub_cancel] at this
        exact (ihj (by omega)).trans this
    have h1 := hmono b hab le_rfl
    obtain ⟨hs1, hs2⟩ := hstep (b + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hs1 hs2 ⊢
    by_cases hb : f b = f a
    · rw [if_pos hb]
      by_cases hb' : f (b + 1) = f b
      · rw [if_pos (hb'.trans hb), hb']; simp
      · have : f (b + 1) = f b + 1 := by omega
        rw [if_neg (by omega), this]; push_cast; ring
    · rw [if_neg hb, if_neg (by omega)]; ring

end Acc

section Theta
variable {n : ℕ}

def TA (y0 : ℝ) (z : Fin n → ℝ) (θ : ℝ) (j : ℕ) : ℤ := ⌈y0 + Zc z j - θ⌉
def TB (w : Fin n → ℝ) (θ : ℝ) (j : ℕ) : ℤ := ⌈Wc w j - θ⌉
def TC (w al : Fin n → ℝ) (θ : ℝ) (u : ℕ) : ℤ := ⌈Wc w u - period al u - θ⌉

def yN (y0 : ℝ) (z w : Fin n → ℝ) (θ : ℝ) (u : ℕ) : ℝ := ((TA y0 z θ u - TB w θ u : ℤ) : ℝ)
def zN (y0 : ℝ) (z : Fin n → ℝ) (θ : ℝ) (u : ℕ) : ℝ := ((TA y0 z θ u - TA y0 z θ (u - 1) : ℤ) : ℝ)
def wN (w : Fin n → ℝ) (θ : ℝ) (u : ℕ) : ℝ := ((TB w θ u - TB w θ (u - 1) : ℤ) : ℝ)
def aN (d w al : Fin n → ℝ) (θ : ℝ) (u : ℕ) : ℝ :=
  if 0 < period d u then ((TB w θ u - TC w al θ u : ℤ) : ℝ) else 0

def yT (y0 : ℝ) (z w : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ := fun i => yN y0 z w θ (i.val + 1)
def zT (y0 : ℝ) (z : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ := fun i => zN y0 z θ (i.val + 1)
def wT (w : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ := fun i => wN w θ (i.val + 1)
def aT (d w al : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ := fun i => aN d w al θ (i.val + 1)

lemma rd_period_mk (f : ℕ → ℝ) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n) :
    period (fun i : Fin n => f (i.val + 1)) t = f t := by
  rw [rd_period_of _ t h1 h2]
  simp only
  congr 1; omega

lemma rd_switchOff_mk (f : ℕ → ℝ) (j : ℕ) (h : j < n) :
    switchOff (fun i : Fin n => f (i.val + 1)) j = f (j + 1) := by
  unfold switchOff
  exact rd_period_mk f (j + 1) (by omega) (by omega)

lemma rd_period_mem01 (v : Fin n → ℝ) (hv : UnitBox v) (t : ℕ) : 0 ≤ period v t ∧ period v t ≤ 1 := by
  unfold period
  split_ifs
  · exact hv _
  · exact ⟨le_refl _, zero_le_one⟩

lemma int_sub_01 {a b : ℤ} (h1 : a ≤ b) (h2 : b ≤ a + 1) : ((b - a : ℤ) : ℝ) = 0 ∨ ((b - a : ℤ) : ℝ) = 1 := by
  rcases (show b - a = 0 ∨ b - a = 1 by omega) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

lemma TB_step (w : Fin n → ℝ) (hw : UnitBox w) (θ : ℝ) (j : ℕ) :
    TB w θ j ≤ TB w θ (j + 1) ∧ TB w θ (j + 1) ≤ TB w θ j + 1 := by
  unfold TB
  have := rd_period_mem01 w hw (j + 1)
  have hs : switchOff w j = period w (j + 1) := rfl
  apply ceil_step <;> rw [Wc_succ, hs] <;> linarith

lemma TA_step (y0 : ℝ) (z : Fin n → ℝ) (hz : UnitBox z) (θ : ℝ) (j : ℕ) :
    TA y0 z θ j ≤ TA y0 z θ (j + 1) ∧ TA y0 z θ (j + 1) ≤ TA y0 z θ j + 1 := by
  unfold TA
  have := rd_period_mem01 z hz (j + 1)
  apply ceil_step <;> rw [Zc_succ] <;> linarith

lemma TB_mono (w : Fin n → ℝ) (hw : UnitBox w) (θ : ℝ) {a b : ℕ} (h : a ≤ b) :
    TB w θ a ≤ TB w θ b := by
  induction b, h using Nat.le_induction with
  | base => exact le_refl _
  | succ b _ ih => exact ih.trans (TB_step w hw θ b).1

lemma TA_mono (y0 : ℝ) (z : Fin n → ℝ) (hz : UnitBox z) (θ : ℝ) {a b : ℕ} (h : a ≤ b) :
    TA y0 z θ a ≤ TA y0 z θ b := by
  induction b, h using Nat.le_induction with
  | base => exact le_refl _
  | succ b _ ih => exact ih.trans (TA_step y0 z hz θ b).1

lemma stock_point (Bm Bu Cu : ℤ) (h1 : Bm ≤ Bu) (h2 : Cu ≤ Bu) (h3 : Bu ≤ Cu + 1)
    (P : Prop) [Decidable P] (hP : P → Cu ≤ Bm) (hnP : ¬P → Bm ≤ Cu) :
    ((Bu - Cu : ℤ) : ℝ) * (if Bu = Bm then 1 else 0) = if P then ((Bm : ℝ) - Cu) else 0 := by
  by_cases hp : P
  · have := hP hp
    rw [if_pos hp]
    by_cases hb : Bu = Bm
    · rw [if_pos hb, hb]; push_cast; ring
    · rw [if_neg hb]
      have : Bm = Cu := by omega
      rw [this]; ring
  · have := hnP hp
    rw [if_neg hp]
    by_cases hb : Bu = Bm
    · rw [if_pos hb]
      have : Bu - Cu = 0 := by omega
      rw [this]; simp
    · rw [if_neg hb]; ring

lemma backlog_point (Am Au Cu1 : ℤ) (h1 : Au ≤ Am) (h2 : Au ≤ Cu1) (h3 : Cu1 ≤ Au + 1)
    (P : Prop) [Decidable P] (hP : P → Am ≤ Cu1) (hnP : ¬P → Cu1 ≤ Am) :
    ((Cu1 - Au : ℤ) : ℝ) * (if Am = Au then 1 else 0) = if P then ((Cu1 : ℝ) - Am) else 0 := by
  by_cases hp : P
  · have := hP hp
    rw [if_pos hp]
    by_cases hb : Am = Au
    · rw [if_pos hb, hb]; push_cast; ring
    · rw [if_neg hb]
      have : Am = Cu1 := by omega
      rw [this]; ring
  · have := hnP hp
    rw [if_neg hp]
    by_cases hb : Am = Au
    · rw [if_pos hb]
      have : Cu1 - Au = 0 := by omega
      rw [this]; simp
    · rw [if_neg hb]; ring

end Theta

section LP
variable {n : ℕ}

lemma rd_tele (y0 : ℝ) (p : JointPoint n)
    (hsw : ∀ t ∈ Icc 1 n,
      period p.z t - switchOff p.w (t - 1) = period p.y t - setupState y0 p.y (t - 1)) :
    ∀ t, t ≤ n → setupState y0 p.y t = y0 + Zc p.z t - Wc p.w t := by
  intro t
  induction t with
  | zero => intro _; simp [setupState, Zc, Wc]
  | succ t ih =>
    intro ht
    have h := hsw (t + 1) (mem_Icc.2 ⟨by omega, ht⟩)
    simp only [Nat.add_sub_cancel] at h
    have e : setupState y0 p.y (t + 1) = period p.y (t + 1) := by simp [setupState]
    rw [e, Zc_succ, Wc_succ]
    have := ih (by omega)
    have hs : switchOff p.w t = switchOff p.w t := rfl
    linarith

lemma rd_period_y (y0 : ℝ) (p : JointPoint n)
    (hsw : ∀ t ∈ Icc 1 n,
      period p.z t - switchOff p.w (t - 1) = period p.y t - setupState y0 p.y (t - 1))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n) : period p.y t = y0 + Zc p.z t - Wc p.w t := by
  have := rd_tele y0 p hsw t h2
  have e : setupState y0 p.y t = period p.y t := by simp [setupState]; omega
  rw [← e, this]

structure LPFacts (y0 : ℝ) (d : Fin n → ℝ) (v : JointLift n) : Prop where
  sw : ∀ t ∈ Icc 1 n, period v.point.z t - switchOff v.point.w (t - 1) =
      period v.point.y t - setupState y0 v.point.y (t - 1)
  zy : ∀ t ∈ Icc 1 n, period v.point.z t ≤ period v.point.y t
  s0 : ∀ t, 0 ≤ v.point.s t
  r0 : ∀ t, 0 ≤ v.point.r t
  yb : UnitBox v.point.y
  zb : UnitBox v.point.z
  wb : UnitBox v.point.w
  al : ∀ t, 0 ≤ v.alpha t
  be : ∀ t, 0 ≤ v.beta t
  part : ∀ t ∈ Icc 1 n, 0 < period d t →
      period v.alpha t + period v.point.y t + period v.beta t = 1
  link : ∀ t ∈ Icc 1 (n - 1), period v.beta t ≤ period v.beta (t + 1) + period v.point.z (t + 1)
  stk : ∀ t ∈ Icc 1 n, ∀ k ∈ Icc t n,
      (∑ u ∈ Icc t k, period d u *
        (period v.alpha u - ∑ j ∈ Icc t (u - 1), switchOff v.point.w j)) ≤ stock v.point.s (t - 1)
  bkl : ∀ k ∈ Icc 1 n, ∀ t ∈ Icc k n,
      (∑ u ∈ Icc k t, period d u *
        (period v.beta u - ∑ j ∈ Icc (u + 1) t, period v.point.z j)) ≤ stock v.point.r t

lemma lpfacts_of (y0 : ℝ) (d : Fin n → ℝ) (v : JointLift n) (hv : v ∈ JointExtended y0 d) :
    LPFacts y0 d v := by
  obtain ⟨⟨_, hs, hr, _, hsw⟩, hyB, hzB, hwB, hα, hβ, hpart, hc, hdi, hei⟩ := hv
  exact ⟨fun t ht => (hsw t ht).1, fun t ht => (hsw t ht).2, hs, hr, hyB, hzB, hwB, hα, hβ,
    hpart, hc, hdi, hei⟩

lemma rd_period_nonneg (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℕ) : 0 ≤ period v t := by
  unfold period; split_ifs
  · exact hv _
  · exact le_refl _

lemma rd_period_d_nonneg (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) (h : ¬ 0 < period d t) :
    period d t = 0 := by
  have := rd_period_nonneg d hd t
  linarith [not_lt.1 h]

lemma rd_alpha_le (y0 : ℝ) (d : Fin n → ℝ) (v : JointLift n) (F : LPFacts y0 d v)
    (u : ℕ) (hu1 : 1 ≤ u) (hun : u ≤ n) (hdu : 0 < period d u) :
    0 ≤ period v.alpha u ∧ period v.alpha u + period v.point.y u ≤ 1 ∧
      period v.alpha u ≤ 1 := by
  have h1 := F.part u (mem_Icc.2 ⟨hu1, hun⟩) hdu
  have h2 := rd_period_nonneg v.alpha F.al u
  have h3 := rd_period_nonneg v.beta F.be u
  have h4 := (rd_period_mem01 v.point.y F.yb u).1
  exact ⟨h2, by linarith, by linarith⟩

lemma TA0 (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1) (z : Fin n → ℝ) (θ : ℝ) (hθ : θ ∈ Set.Ico (0:ℝ) 1) :
    ((TA y0 z θ 0 : ℤ) : ℝ) = y0 := by
  obtain ⟨h0, h1⟩ := hθ
  unfold TA
  simp only [Zc, range_zero, sum_empty, add_zero]
  rcases hy0 with rfl | rfl
  · have : ⌈(0:ℝ) - θ⌉ = 0 := by
      rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this]; simp
  · have : ⌈(1:ℝ) - θ⌉ = 1 := by
      rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this]; simp

lemma TB0 (w : Fin n → ℝ) (θ : ℝ) (hθ : θ ∈ Set.Ico (0:ℝ) 1) : TB w θ 0 = 0 := by
  obtain ⟨h0, h1⟩ := hθ
  unfold TB
  simp only [Wc, range_zero, sum_empty]
  rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith

theorem round_feasible (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (M : ℝ) (hM : demandSum d 1 n ≤ M) (v : JointLift n) (hv : v ∈ JointExtended y0 d)
    (θ : ℝ) (hθ : θ ∈ Set.Ico (0:ℝ) 1) :
    Binary (yT y0 v.point.z v.point.w θ) ∧ Binary (zT y0 v.point.z θ) ∧
    Binary (wT v.point.w θ) ∧ Binary (aT d v.point.w v.alpha θ) ∧
    mkPlan d (yT y0 v.point.z v.point.w θ) (zT y0 v.point.z θ) (wT v.point.w θ)
      (aT d v.point.w v.alpha θ) ∈ JointFeasible y0 d M := by
  have F := lpfacts_of y0 d v hv
  set p := v.point with hp
  
  have hyc : ∀ u, 1 ≤ u → u ≤ n → period p.y u = y0 + Zc p.z u - Wc p.w u :=
    fun u h1 h2 => rd_period_y y0 p F.sw u h1 h2
  have hyB : Binary (yT y0 p.z p.w θ) := by
    intro i
    have h := hyc (i.val + 1) (by omega) (by omega)
    have hm := rd_period_mem01 p.y F.yb (i.val + 1)
    unfold yT yN
    apply int_sub_01
    · unfold TB TA; exact Int.ceil_mono (by linarith)
    · unfold TB TA
      have := Int.ceil_mono (show y0 + Zc p.z (i.val + 1) - θ ≤ (Wc p.w (i.val + 1) - θ) + 1 by
        linarith)
      rwa [Int.ceil_add_one] at this
  have hzB : Binary (zT y0 p.z θ) := by
    intro i
    unfold zT zN
    simp only [Nat.add_sub_cancel]
    exact int_sub_01 (TA_step y0 p.z F.zb θ i).1 (TA_step y0 p.z F.zb θ i).2
  have hwB : Binary (wT p.w θ) := by
    intro i
    unfold wT wN
    simp only [Nat.add_sub_cancel]
    exact int_sub_01 (TB_step p.w F.wb θ i).1 (TB_step p.w F.wb θ i).2
  have haB : Binary (aT d p.w v.alpha θ) := by
    intro i
    unfold aT aN
    split_ifs with hdi
    · obtain ⟨ha0, -, ha1⟩ := rd_alpha_le y0 d v F (i.val + 1) (by omega) (by omega) hdi
      apply int_sub_01
      · unfold TC TB; exact Int.ceil_mono (by linarith)
      · unfold TC TB
        have := Int.ceil_mono (show Wc p.w (i.val + 1) - θ ≤
          (Wc p.w (i.val + 1) - period v.alpha (i.val + 1) - θ) + 1 by linarith)
        rwa [Int.ceil_add_one] at this
    · left; rfl
  refine ⟨hyB, hzB, hwB, haB, ?_⟩
  apply mkPlan_feasible y0 d hd M hM _ _ _ _ hyB hzB hwB haB
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    unfold yT zT wT
    rw [rd_period_mk _ t h1 h2, rd_period_mk _ t h1 h2,
      rd_switchOff_mk _ (t - 1) (by omega), Nat.sub_add_cancel h1]
    have hst : setupState y0 (fun i : Fin n => yN y0 p.z p.w θ (i.val + 1)) (t - 1) =
        yN y0 p.z p.w θ (t - 1) := by
      unfold setupState
      split_ifs with h0
      · rw [h0]; unfold yN; push_cast; rw [TA0 y0 hy0 p.z θ hθ, TB0 p.w θ hθ]; simp
      · exact rd_period_mk _ (t - 1) (by omega) (by omega)
    rw [hst]
    unfold zN wN yN
    push_cast; ring
  · intro i
    unfold zT yT zN yN
    simp only [Nat.add_sub_cancel]
    have hz : period p.z (i.val + 1) ≤ period p.y (i.val + 1) :=
      F.zy (i.val + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hyc (i.val + 1) (by omega) (by omega), Zc_succ] at hz
    have : TB p.w θ (i.val + 1) ≤ TA y0 p.z θ i := by
      unfold TB TA; exact Int.ceil_mono (by linarith)
    have : ((TB p.w θ (i.val + 1) : ℤ) : ℝ) ≤ ((TA y0 p.z θ i : ℤ) : ℝ) := by exact_mod_cast this
    push_cast; linarith
  · intro i
    unfold aT yT aN yN
    split_ifs with hdi
    · obtain ⟨-, hay, -⟩ := rd_alpha_le y0 d v F (i.val + 1) (by omega) (by omega) hdi
      rw [hyc (i.val + 1) (by omega) (by omega)] at hay
      have : TA y0 p.z θ (i.val + 1) ≤ TC p.w v.alpha θ (i.val + 1) + 1 := by
        unfold TA TC
        have := Int.ceil_mono (show y0 + Zc p.z (i.val + 1) - θ ≤
          (Wc p.w (i.val + 1) - period v.alpha (i.val + 1) - θ) + 1 by linarith)
        rwa [Int.ceil_add_one] at this
      have : ((TA y0 p.z θ (i.val + 1) : ℤ) : ℝ) ≤ ((TC p.w v.alpha θ (i.val + 1) : ℤ) : ℝ) + 1 := by
        exact_mod_cast this
      push_cast; linarith
    · have := hyB i
      unfold yT yN at this
      rcases this with h | h <;> rw [h] <;> norm_num

end LP

section Cost
variable {n : ℕ}

def SΘ (d w al : Fin n → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ Icc (m + 1) n, if (0 < period d u ∧ Wc w u - Wc w (m + 1) ≤ period al u) then
    period d u * (((TB w θ (m + 1) : ℤ) : ℝ) - ((TC w al θ u : ℤ) : ℝ)) else 0

def Sbar (d w al : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Icc (m + 1) n, if (0 < period d u ∧ Wc w u - Wc w (m + 1) ≤ period al u) then
    period d u * (Wc w (m + 1) - (Wc w u - period al u)) else 0

def RΘ (y0 : ℝ) (d z w al be : Fin n → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ Icc 1 m, if (0 < period d u ∧ Zc z m - Zc z u ≤ period be u) then
    period d u * (((TC w al θ u : ℤ) : ℝ) + 1 - ((TA y0 z θ m : ℤ) : ℝ)) else 0

def Rbar (y0 : ℝ) (d z w al be : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 m, if (0 < period d u ∧ Zc z m - Zc z u ≤ period be u) then
    period d u * ((Wc w u - period al u) + 1 - (y0 + Zc z m)) else 0

lemma CAff.ite0 (P : Prop) [Decidable P] {f : ℝ → ℝ} {m : ℝ} (h : P → CAff f m) :
    CAff (fun θ => if P then f θ else 0) (if P then m else 0) := by
  by_cases hP : P
  · simp only [hP, if_true]; exact h hP
  · simp only [hP, if_false]; exact CAff.const 0

lemma caff_S (d w al : Fin n → ℝ) (m : ℕ) : CAff (SΘ d w al m) (Sbar d w al m) := by
  unfold SΘ Sbar
  refine CAff.sum _ (fun u _ => ?_)
  refine CAff.ite0 _ (fun _ => ?_)
  exact CAff.mul_left _ (CAff.sub (CAff.ceil _) (CAff.ceil _))

lemma caff_R (y0 : ℝ) (d z w al be : Fin n → ℝ) (m : ℕ) :
    CAff (RΘ y0 d z w al be m) (Rbar y0 d z w al be m) := by
  unfold RΘ Rbar
  refine CAff.sum _ (fun u _ => ?_)
  refine CAff.ite0 _ (fun _ => ?_)
  exact CAff.mul_left _ (CAff.sub (CAff.add (CAff.ceil _) (CAff.const 1)) (CAff.ceil _))

lemma Wsum (w : Fin n → ℝ) (t u : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ u) :
    ∑ j ∈ Icc t (u - 1), switchOff w j = Wc w u - Wc w t := by
  have : Icc t (u - 1) = Ico t u := by ext j; simp only [mem_Icc, mem_Ico]; omega
  rw [this, sum_Ico_eq_sub _ h2]; rfl

lemma Zsum (z : Fin n → ℝ) (u m : ℕ) (h : u ≤ m) :
    ∑ j ∈ Icc (u + 1) m, period z j = Zc z m - Zc z u := by
  have e1 : Icc (u + 1) m = Ico (u + 1) (m + 1) := by ext j; simp only [mem_Icc, mem_Ico]; omega
  unfold Zc
  rw [← sum_Ico_eq_sub (fun i => period z (i + 1)) h, e1, sum_Ico_add']

end Cost

section Bounds
variable {n : ℕ}

lemma beta_chain (y0 : ℝ) (d : Fin n → ℝ) (v : JointLift n) (F : LPFacts y0 d v)
    (u : ℕ) (hu : 1 ≤ u) : ∀ u', u ≤ u' → u' ≤ n →
      period v.beta u ≤ period v.beta u' + (Zc v.point.z u' - Zc v.point.z u) := by
  intro u' h
  induction u', h using Nat.le_induction with
  | base => intro _; simp
  | succ u' hu' ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := F.link u' (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [Zc_succ]; linarith

lemma alpha_mono (y0 : ℝ) (d : Fin n → ℝ) (v : JointLift n) (F : LPFacts y0 d v)
    (u u' : ℕ) (hu : 1 ≤ u) (huu : u ≤ u') (hn : u' ≤ n)
    (hd1 : 0 < period d u) (hd2 : 0 < period d u') :
    Wc v.point.w u - period v.alpha u ≤ Wc v.point.w u' - period v.alpha u' := by
  have hb := beta_chain y0 d v F u hu u' huu hn
  have p1 := F.part u (mem_Icc.2 ⟨hu, by omega⟩) hd1
  have p2 := F.part u' (mem_Icc.2 ⟨by omega, hn⟩) hd2
  have y1 := rd_period_y y0 v.point F.sw u hu (by omega)
  have y2 := rd_period_y y0 v.point F.sw u' (by omega) hn
  linarith

lemma Sbar_le (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (v : JointLift n)
    (F : LPFacts y0 d v) (m : ℕ) (hm : m ≤ n) :
    Sbar d v.point.w v.alpha m ≤ stock v.point.s m := by
  have hs0 : 0 ≤ stock v.point.s m := by
    unfold stock; rw [dif_pos hm]; exact F.s0 _
  unfold Sbar
  rw [← sum_filter]
  set G := (Icc (m + 1) n).filter
    (fun u => 0 < period d u ∧ Wc v.point.w u - Wc v.point.w (m + 1) ≤ period v.alpha u) with hG
  rcases G.eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]; exact hs0
  set k := G.max' hne with hk
  have hkG : k ∈ G := G.max'_mem hne
  rw [hG, mem_filter, mem_Icc] at hkG
  obtain ⟨⟨hk1, hk2⟩, hkd, hkc⟩ := hkG
  have key := F.stk (m + 1) (mem_Icc.2 ⟨by omega, by omega⟩) k (mem_Icc.2 ⟨hk1, hk2⟩)
  simp only [Nat.add_sub_cancel] at key
  refine le_trans (le_of_eq ?_) key
  rw [sum_filter]
  have hIcc : Icc (m + 1) k = (Icc (m + 1) n).filter (fun u => u ≤ k) := by
    ext j; simp only [mem_Icc, mem_filter]; omega
  rw [hIcc, sum_filter]
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Icc] at hu
  by_cases huk : u ≤ k
  · rw [if_pos huk]
    by_cases hdu : 0 < period d u
    · have hm2 := alpha_mono y0 d v F u k (by omega) huk hk2 hdu hkd
      rw [if_pos ⟨hdu, by linarith⟩, Wsum _ (m + 1) u (by omega) hu.1]
      ring
    · have h0 := rd_period_d_nonneg d hd u hdu
      rw [h0]; simp
  · rw [if_neg huk, if_neg]
    intro hc
    have : u ∈ G := by rw [hG, mem_filter, mem_Icc]; exact ⟨hu, hc⟩
    have := G.le_max' u this
    omega

lemma Rbar_le (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (v : JointLift n)
    (F : LPFacts y0 d v) (m : ℕ) (hm : m ≤ n) :
    Rbar y0 d v.point.z v.point.w v.alpha v.beta m ≤ stock v.point.r m := by
  have hr0 : 0 ≤ stock v.point.r m := by
    unfold stock; rw [dif_pos hm]; exact F.r0 _
  unfold Rbar
  rw [← sum_filter]
  set G := (Icc 1 m).filter
    (fun u => 0 < period d u ∧ Zc v.point.z m - Zc v.point.z u ≤ period v.beta u) with hG
  rcases G.eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]; exact hr0
  set k := G.min' hne with hk
  have hkG : k ∈ G := G.min'_mem hne
  rw [hG, mem_filter, mem_Icc] at hkG
  obtain ⟨⟨hk1, hk2⟩, hkd, hkc⟩ := hkG
  have key := F.bkl k (mem_Icc.2 ⟨hk1, by omega⟩) m (mem_Icc.2 ⟨hk2, hm⟩)
  refine le_trans (le_of_eq ?_) key
  rw [sum_filter]
  have hIcc : Icc k m = (Icc 1 m).filter (fun u => k ≤ u) := by
    ext j; simp only [mem_Icc, mem_filter]; omega
  rw [hIcc, sum_filter]
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Icc] at hu
  by_cases huk : k ≤ u
  · rw [if_pos huk]
    by_cases hdu : 0 < period d u
    · have hb := beta_chain y0 d v F k hk1 u huk (by omega)
      have p1 := F.part u (mem_Icc.2 ⟨hu.1, by omega⟩) hdu
      have y1 := rd_period_y y0 v.point F.sw u hu.1 (by omega)
      rw [if_pos ⟨hdu, by linarith⟩, Zsum _ u m hu.2]
      have : Wc v.point.w u - period v.alpha u + 1 - (y0 + Zc v.point.z m) =
          period v.beta u - (Zc v.point.z m - Zc v.point.z u) := by linarith
      rw [this]
    · have h0 := rd_period_d_nonneg d hd u hdu
      rw [h0]; simp
  · rw [if_neg huk, if_neg]
    intro hc
    have : u ∈ G := by rw [hG, mem_filter, mem_Icc]; exact ⟨hu, hc⟩
    have := G.min'_le u this
    omega

end Bounds

section Ident
variable {n : ℕ}

lemma planS_theta (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (v : JointLift n)
    (F : LPFacts y0 d v) (θ : ℝ) (m : ℕ) :
    planS d (aT d v.point.w v.alpha θ) (wT v.point.w θ) m = SΘ d v.point.w v.alpha m θ := by
  unfold planS SΘ
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Icc] at hu
  have hprod : ∏ j ∈ Ico (m + 1) u, (1 - switchOff (wT v.point.w θ) j) =
      ∏ j ∈ Ico (m + 1) u, (1 - ((TB v.point.w θ (j + 1) - TB v.point.w θ j : ℤ) : ℝ)) := by
    refine prod_congr rfl (fun j hj => ?_)
    rw [mem_Ico] at hj
    unfold wT
    rw [rd_switchOff_mk _ j (by omega)]
    unfold wN; simp only [Nat.add_sub_cancel]
  rw [hprod, prod_steps_Ico (TB v.point.w θ) (m + 1) u (by omega)
    (fun j _ _ => TB_step v.point.w F.wb θ j)]
  unfold aT
  rw [rd_period_mk _ u (by omega) hu.2]
  unfold aN
  by_cases hdu : 0 < period d u
  · rw [if_pos hdu, mul_assoc]
    obtain ⟨ha0, -, ha1⟩ := rd_alpha_le y0 d v F u (by omega) hu.2 hdu
    have hmono := TB_mono v.point.w F.wb θ hu.1
    have hC1 : TC v.point.w v.alpha θ u ≤ TB v.point.w θ u := by
      unfold TC TB; exact Int.ceil_mono (by linarith)
    have hC2 : TB v.point.w θ u ≤ TC v.point.w v.alpha θ u + 1 := by
      unfold TC TB
      have := Int.ceil_mono (show Wc v.point.w u - θ ≤
        (Wc v.point.w u - period v.alpha u - θ) + 1 by linarith)
      rwa [Int.ceil_add_one] at this
    rw [stock_point (TB v.point.w θ (m + 1)) (TB v.point.w θ u) (TC v.point.w v.alpha θ u)
      hmono hC1 hC2 (Wc v.point.w u - Wc v.point.w (m + 1) ≤ period v.alpha u)
      (fun h => by unfold TC TB; exact Int.ceil_mono (by linarith))
      (fun h => by unfold TC TB; exact Int.ceil_mono (by push Not at h; linarith))]
    by_cases hc : Wc v.point.w u - Wc v.point.w (m + 1) ≤ period v.alpha u
    · rw [if_pos hc, if_pos ⟨hdu, hc⟩]
    · rw [if_neg hc, if_neg (fun h => hc h.2)]; ring
  · simp only [hdu, false_and, if_false]; ring

lemma planR_theta (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (v : JointLift n)
    (F : LPFacts y0 d v) (θ : ℝ) (m : ℕ) (hm : m ≤ n) :
    planR d (yT y0 v.point.z v.point.w θ) (aT d v.point.w v.alpha θ) (zT y0 v.point.z θ) m =
      RΘ y0 d v.point.z v.point.w v.alpha v.beta m θ := by
  unfold planR RΘ
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Icc] at hu
  have hprod : ∏ j ∈ Ioc u m, (1 - period (zT y0 v.point.z θ) j) =
      ∏ j ∈ Ioc u m, (1 - ((TA y0 v.point.z θ j - TA y0 v.point.z θ (j - 1) : ℤ) : ℝ)) := by
    refine prod_congr rfl (fun j hj => ?_)
    rw [mem_Ioc] at hj
    unfold zT
    rw [rd_period_mk _ j (by omega) (by omega)]
    rfl
  rw [hprod, prod_steps_Ioc (TA y0 v.point.z θ) u m hu.2
    (fun j h1 _ => by
      have := TA_step y0 v.point.z F.zb θ (j - 1)
      rwa [Nat.sub_add_cancel (by omega)] at this)]
  unfold yT aT
  rw [rd_period_mk _ u hu.1 (by omega), rd_period_mk _ u hu.1 (by omega)]
  unfold aN yN
  by_cases hdu : 0 < period d u
  · rw [if_pos hdu]
    obtain ⟨ha0, hay, ha1⟩ := rd_alpha_le y0 d v F u hu.1 (by omega) hdu
    have p1 := F.part u (mem_Icc.2 ⟨hu.1, by omega⟩) hdu
    have y1 := rd_period_y y0 v.point F.sw u hu.1 (by omega)
    have hy0' := (rd_period_mem01 v.point.y F.yb u).1
    have hbe := rd_period_nonneg v.beta F.be u
    have e1 : (1 - ((TA y0 v.point.z θ u - TB v.point.w θ u : ℤ) : ℝ) -
        ((TB v.point.w θ u - TC v.point.w v.alpha θ u : ℤ) : ℝ)) =
        ((TC v.point.w v.alpha θ u + 1 - TA y0 v.point.z θ u : ℤ) : ℝ) := by push_cast; ring
    rw [e1, mul_assoc]
    have hmono := TA_mono y0 v.point.z F.zb θ hu.2
    have hceil1 : TC v.point.w v.alpha θ u + 1 = ⌈Wc v.point.w u - period v.alpha u + 1 - θ⌉ := by
      unfold TC; rw [← Int.ceil_add_one]; ring_nf
    have hA1 : TA y0 v.point.z θ u ≤ TC v.point.w v.alpha θ u + 1 := by
      rw [hceil1]; unfold TA; exact Int.ceil_mono (by linarith)
    have hA2 : TC v.point.w v.alpha θ u + 1 ≤ TA y0 v.point.z θ u + 1 := by
      unfold TC TA; have := Int.ceil_mono (show Wc v.point.w u - period v.alpha u - θ ≤
        y0 + Zc v.point.z u - θ by linarith)
      omega
    rw [backlog_point (TA y0 v.point.z θ m) (TA y0 v.point.z θ u)
      (TC v.point.w v.alpha θ u + 1) hmono hA1 hA2
      (Zc v.point.z m - Zc v.point.z u ≤ period v.beta u)
      (fun h => by rw [hceil1]; unfold TA; exact Int.ceil_mono (by linarith))
      (fun h => by rw [hceil1]; unfold TA; exact Int.ceil_mono (by push Not at h; linarith))]
    by_cases hc : Zc v.point.z m - Zc v.point.z u ≤ period v.beta u
    · rw [if_pos hc, if_pos ⟨hdu, hc⟩]; push_cast; ring
    · rw [if_neg hc, if_neg (fun h => hc h.2)]; ring
  · simp only [hdu, false_and, if_false]
    rw [rd_period_d_nonneg d hd u hdu]; ring

def Φ (y0 : ℝ) (d : Fin n → ℝ) (c : JointCosts n) (v : JointLift n) (θ : ℝ) : ℝ :=
  (∑ t : Fin (n + 1), c.h t * SΘ d v.point.w v.alpha t.val θ) +
  ∑ t : Fin n, (c.b t * RΘ y0 d v.point.z v.point.w v.alpha v.beta (t.val + 1) θ +
    c.q t * (((TA y0 v.point.z θ (t.val + 1) : ℤ) : ℝ) - ((TB v.point.w θ (t.val + 1) : ℤ) : ℝ)) +
    c.g t * (((TA y0 v.point.z θ (t.val + 1) : ℤ) : ℝ) - ((TA y0 v.point.z θ t.val : ℤ) : ℝ)))

def Φbar (y0 : ℝ) (d : Fin n → ℝ) (c : JointCosts n) (v : JointLift n) : ℝ :=
  (∑ t : Fin (n + 1), c.h t * Sbar d v.point.w v.alpha t.val) +
  ∑ t : Fin n, (c.b t * Rbar y0 d v.point.z v.point.w v.alpha v.beta (t.val + 1) +
    c.q t * ((y0 + Zc v.point.z (t.val + 1)) - Wc v.point.w (t.val + 1)) +
    c.g t * ((y0 + Zc v.point.z (t.val + 1)) - (y0 + Zc v.point.z t.val)))

lemma caff_Φ (y0 : ℝ) (d : Fin n → ℝ) (c : JointCosts n) (v : JointLift n) :
    CAff (Φ y0 d c v) (Φbar y0 d c v) := by
  unfold Φ Φbar
  refine CAff.add (CAff.sum _ fun t _ => ?_) (CAff.sum _ fun t _ => ?_)
  · exact CAff.mul_left _ (caff_S _ _ _ _)
  · refine CAff.add (CAff.add (CAff.mul_left _ (caff_R _ _ _ _ _ _ _)) ?_) ?_
    · exact CAff.mul_left _ (CAff.sub (CAff.ceil _) (CAff.ceil _))
    · exact CAff.mul_left _ (CAff.sub (CAff.ceil _) (CAff.ceil _))

lemma cost_theta (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (c : JointCosts n)
    (v : JointLift n) (F : LPFacts y0 d v) (θ : ℝ) :
    jointCost c (mkPlan d (yT y0 v.point.z v.point.w θ) (zT y0 v.point.z θ) (wT v.point.w θ)
      (aT d v.point.w v.alpha θ)) = Φ y0 d c v θ := by
  unfold jointCost Φ
  congr 1
  · refine sum_congr rfl (fun t _ => ?_)
    show c.h t * planS d _ _ t.val = _
    rw [planS_theta y0 d hd v F θ]
  · refine sum_congr rfl (fun t _ => ?_)
    have hr : stock (mkPlan d (yT y0 v.point.z v.point.w θ) (zT y0 v.point.z θ) (wT v.point.w θ)
        (aT d v.point.w v.alpha θ)).r (t.val + 1) =
        planR d (yT y0 v.point.z v.point.w θ) (aT d v.point.w v.alpha θ) (zT y0 v.point.z θ)
          (t.val + 1) :=
      pf_stock (fun j => planR d (yT y0 v.point.z v.point.w θ) (aT d v.point.w v.alpha θ)
        (zT y0 v.point.z θ) j) (t.val + 1) t.isLt
    rw [hr, planR_theta y0 d hd v F θ _ (by omega)]
    show _ + c.q t * yN y0 v.point.z v.point.w θ (t.val + 1) + c.g t * zN y0 v.point.z θ (t.val + 1) = _
    unfold yN zN
    simp only [Nat.add_sub_cancel]
    push_cast; ring

lemma Φbar_le (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (c : JointCosts n)
    (hc : c.WagnerWhitin) (v : JointLift n) (F : LPFacts y0 d v) :
    Φbar y0 d c v ≤ jointCost c v.point := by
  unfold Φbar jointCost
  apply add_le_add
  · refine sum_le_sum (fun t _ => ?_)
    have := Sbar_le y0 d hd v F t.val (by omega)
    rw [rd_stock_fin] at this
    exact mul_le_mul_of_nonneg_left this (hc.1 t)
  · refine sum_le_sum (fun t _ => ?_)
    have h1 := Rbar_le y0 d hd v F (t.val + 1) (by omega)
    have h2 := rd_period_y y0 v.point F.sw (t.val + 1) (by omega) (by omega)
    rw [rd_period_fin] at h2
    have h3 : (y0 + Zc v.point.z (t.val + 1)) - (y0 + Zc v.point.z t.val) = v.point.z t := by
      rw [Zc_succ, rd_period_fin]; ring
    rw [← h2, h3]
    have := mul_le_mul_of_nonneg_left h1 (hc.2 t)
    linarith

theorem round_exists (y0 : ℝ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (c : JointCosts n)
    (hc : c.WagnerWhitin) (v : JointLift n) (hv : v ∈ JointExtended y0 d) :
    ∃ θ ∈ Set.Ico (0:ℝ) 1,
      jointCost c (mkPlan d (yT y0 v.point.z v.point.w θ) (zT y0 v.point.z θ) (wT v.point.w θ)
        (aT d v.point.w v.alpha θ)) ≤ jointCost c v.point := by
  have F := lpfacts_of y0 d v hv
  obtain ⟨θ, hθ, hle⟩ := (caff_Φ y0 d c v).exists_le
  refine ⟨θ, hθ, ?_⟩
  rw [cost_theta y0 d hd c v F θ]
  exact hle.trans (Φbar_le y0 d hd c hc v F)

end Ident

end

end PochetWolsey.BacklogStartup

open PochetWolsey.BacklogStartup

theorem solution {n : ℕ} (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1)
    (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) (M : ℝ) (hM : demandSum d 1 n ≤ M) :
    ∃ F : Set (JointPoint n), F.Finite ∧ F.Nonempty ∧ F ⊆ JointFeasible y0 d M ∧
      ∀ c : JointCosts n, c.WagnerWhitin → ∀ v ∈ JointExtended y0 d,
        ∃ p ∈ F, jointCost c p ≤ jointCost c v.point := by
  set B : Set (Fin n → ℝ) := {v | Binary v} with hBdef
  have hB : B.Finite := by
    have : B = Set.univ.pi (fun _ => ({0, 1} : Set ℝ)) := by
      ext v; simp [hBdef, Binary, Set.mem_pi]
    rw [this]
    exact Set.Finite.pi (fun _ => Set.toFinite _)
  refine ⟨{p | p ∈ JointFeasible y0 d M ∧ ∃ y z w a : Fin n → ℝ, Binary y ∧ Binary z ∧
      Binary w ∧ Binary a ∧ p = mkPlan d y z w a}, ?_, ?_, fun p hp => hp.1, ?_⟩
  · refine Set.Finite.subset ((hB.prod (hB.prod (hB.prod hB))).image
      (fun q => mkPlan d q.1 q.2.1 q.2.2.1 q.2.2.2)) ?_
    rintro p ⟨_, y, z, w, a, hy, hz, hw, ha, rfl⟩
    exact ⟨(y, z, w, a), ⟨hy, hz, hw, ha⟩, rfl⟩
  · have hy1 : Binary (fun _ : Fin n => (1 : ℝ)) := fun _ => Or.inr rfl
    have hz1 : Binary (fun i : Fin n => if i.val = 0 then 1 - y0 else 0) := by
      intro i; dsimp only; split_ifs
      · rcases hy0 with h | h <;> rw [h] <;> norm_num
      · left; rfl
    have hw1 : Binary (fun _ : Fin n => (0 : ℝ)) := fun _ => Or.inl rfl
    refine ⟨_, mkPlan_feasible y0 d hd M hM _ _ _ _ hy1 hz1 hw1 hw1 ?_ ?_ ?_,
      _, _, _, _, hy1, hz1, hw1, hw1, rfl⟩
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
      have e1 : period (fun _ : Fin n => (1 : ℝ)) t = 1 := by
        unfold period; rw [dif_pos ⟨h1, h2⟩]
      have e2 : switchOff (fun _ : Fin n => (0 : ℝ)) (t - 1) = 0 := by
        unfold switchOff period; split_ifs <;> rfl
      have e3 : period (fun i : Fin n => if i.val = 0 then 1 - y0 else 0) t =
          if t = 1 then 1 - y0 else 0 := by
        unfold period; rw [dif_pos ⟨h1, h2⟩]; simp only
        split_ifs <;> first | rfl | omega
      rw [e1, e2, e3]
      unfold setupState
      by_cases ht1 : t = 1
      · subst ht1; simp
      · rw [if_neg ht1, if_neg (by omega)]
        unfold period; rw [dif_pos ⟨by omega, by omega⟩]; ring
    · intro i; show (if i.val = 0 then 1 - y0 else 0) ≤ 1
      split_ifs
      · rcases hy0 with h | h <;> rw [h] <;> norm_num
      · norm_num
    · intro i; norm_num
  · intro c hc v hv
    obtain ⟨θ, hθ, hle⟩ := round_exists y0 d hd c hc v hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := round_feasible y0 hy0 d hd M hM v hv θ hθ
    exact ⟨_, ⟨h5, _, _, _, _, h1, h2, h3, h4, rfl⟩, hle⟩
