-- Prove2me | solution 1 for Avram2004.EX.S_gap_BV
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:12.156738+00:00
-- url     : https://prove2.me/submissions/3f6d0a1f-a93d-44eb-ac9f-3f58c9a90992

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_b5.hex_f6.Thm_Avram2004_EX_S_Tminus_isStoppingTime
import Theorems.hex_cf.hex_a2.Thm_Avram2004_EX_S_Tminus_le
import Theorems.hex_27.hex_13.Thm_Avram2004_EX_S_W_logconcave
import Theorems.hex_df.hex_b8.Thm_Avram2004_EX_S_W_mono
import Theorems.hex_5d.hex_5d.Thm_Avram2004_EX_S_W_pos
import Theorems.hex_90.hex_1c.Thm_Avram2004_EX_S_one_sided
import Theorems.hex_b4.hex_bd.Thm_Avram2004_EX_S_one_sided_big
import Theorems.hex_24.hex_67.Thm_Avram2004_EX_S_two_sided_down
import Theorems.hex_e4.hex_ac.Thm_Avram2004_EX_S_up_laplace

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

noncomputable def W0 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q : ℝ) : ℝ :=
  sInf (WW P X q '' Ioi 0)

noncomputable def JJ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q v y : ℝ) :
    ℝ :=
  ∫ t in Ioi y, Real.exp (-(v * (t - y))) * WW P X q t

section

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma WW_nonneg (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 ≤ WW P X q x := by
  show 0 ≤ Shared.W P X 0 q x
  rw [W_eq_Wq 𝓕 P X hX hq]; exact Wq_nonneg 𝓕 P X hX hq x

lemma W0_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    W0 P X q ≤ WW P X q x :=
  csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact WW_nonneg 𝓕 P X hX hq y⟩ ⟨x, hx, rfl⟩

lemma le_W0 {q c : ℝ} (hc : ∀ x > 0, c ≤ WW P X q x) : c ≤ W0 P X q :=
  le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

lemma tendsto_W0 (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) :
    Tendsto (WW P X q) (𝓝[>] 0) (𝓝 (W0 P X q)) :=
  (S_W_mono 𝓕 P X hX hq).tendsto_nhdsGT 0

lemma laplace_WW (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) :
    IntegrableOn (fun x => Real.exp (-(v * x)) * WW P X q x) (Ioi 0) ∧
      ∫ x in Ioi 0, Real.exp (-(v * x)) * WW P X q x = (Shared.psi P X v - q)⁻¹ := by
  have h := laplace_Wq 𝓕 P X hX hq hv
  have hW : WW P X q = Wq P X q := W_eq_Wq 𝓕 P X hX hq
  simp only [← neg_mul]
  rw [hW]; exact h

lemma integrableOn_J (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => Real.exp (-(v * (t - y))) * WW P X q t) (Ioi y) := by
  have h : IntegrableOn (fun t => Real.exp (v * y) * (Real.exp (-(v * t)) * WW P X q t))
      (Ioi y) := ((laplace_WW 𝓕 P X hX hq hv).1.mono_set (Ioi_subset_Ioi hy)).const_mul
    (Real.exp (v * y))
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

lemma JJ_eq (q v y : ℝ) :
    JJ P X q v y = Real.exp (v * y) * ∫ t in Ioi y, Real.exp (-(v * t)) * WW P X q t := by
  unfold JJ
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

lemma psi_gt (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) : q < Shared.psi P X v := psi_gt_of_kap_lt 𝓕 P X hX hq hv

lemma ZZ_eq_J (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) {y : ℝ} (hy : 0 ≤ y) :
    ZZ P X q v y = (Shared.psi P X v - q) * JJ P X q v y := by
  obtain ⟨hint, hL⟩ := laplace_WW 𝓕 P X hX hq hv
  have hψ := psi_gt 𝓕 P X hX hq hv
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi hint hy
  rw [JJ_eq, ZZ]
  rw [← hsub, hL]
  have hne : Shared.psi P X v - q ≠ 0 := by linarith
  field_simp
  ring

lemma W_incr (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {a b d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) :
    WW P X q a * WW P X q (b + d) ≤ WW P X q (a + d) * WW P X q b := by
  have hc := S_W_logconcave 𝓕 P X hX hq
  set φ := fun x => Real.log (WW P X q x) with hφ
  have hpos : ∀ x, 0 < x → 0 < WW P X q x := fun x hx => S_W_pos 𝓕 P X hX hq hx

  have key : φ a + φ (b + d) ≤ φ (a + d) + φ b := by
    rcases eq_or_lt_of_le hd with hd0 | hd0
    · subst hd0; simp only [add_zero]; linarith
    rcases eq_or_lt_of_le hab with hab0 | hab0
    · subst hab0; linarith
    set L := b + d - a with hL
    have hLpos : 0 < L := by linarith
    set t := d / L with ht
    have ht0 : 0 ≤ t := div_nonneg hd hLpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hLpos]; linarith
    have hamem : a ∈ Ioi (0 : ℝ) := ha
    have hbdmem : b + d ∈ Ioi (0 : ℝ) := show (0 : ℝ) < b + d by linarith

    have h1 := hc.2 hamem hbdmem ht0 (by linarith : 0 ≤ 1 - t) (by ring)
    have h2 := hc.2 hamem hbdmem (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    have eb : t • a + (1 - t) • (b + d) = b := by
      simp only [smul_eq_mul]; rw [ht]; field_simp; ring
    have ead : (1 - t) • a + t • (b + d) = a + d := by
      simp only [smul_eq_mul]; rw [ht]; field_simp; ring
    rw [eb] at h1; rw [ead] at h2
    simp only [smul_eq_mul] at h1 h2
    change t * φ a + (1 - t) * φ (b + d) ≤ φ b at h1
    change (1 - t) * φ a + t * φ (b + d) ≤ φ (a + d) at h2
    linarith
  have h1 := hpos a ha
  have h2 := hpos (b + d) (by linarith)
  have h3 := hpos (a + d) (by linarith)
  have h4 := hpos b (by linarith)
  have := Real.exp_le_exp.2 key
  simp only [hφ, Real.exp_add, Real.exp_log h1, Real.exp_log h2, Real.exp_log h3,
    Real.exp_log h4] at this
  exact this

lemma J_shift (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) {x' y : ℝ} (hx' : 0 < x') (hxy : x' ≤ y) :
    WW P X q x' * JJ P X q v y ≤ WW P X q y * JJ P X q v x' := by
  set d := y - x' with hd
  have hd0 : 0 ≤ d := by linarith
  have hcov : ∫ t in Ioi y, Real.exp (-(v * (t - y))) * WW P X q t =
      ∫ s in Ioi x', Real.exp (-(v * (s - x'))) * WW P X q (s + d) := by
    have hpre : (fun s : ℝ => s + d) ⁻¹' Ioi y = Ioi x' := by
      ext s; simp only [mem_preimage, mem_Ioi, hd]; constructor <;> intro h <;> linarith
    have := (measurePreserving_add_right volume d).setIntegral_preimage_emb
      (measurableEmbedding_addRight d) (fun t => Real.exp (-(v * (t - y))) * WW P X q t) (Ioi y)
    rw [hpre] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hd]; ring_nf
  unfold JJ
  rw [hcov, ← integral_const_mul, ← integral_const_mul]
  have hint := (integrableOn_J 𝓕 P X hX hq hv hx'.le).const_mul (WW P X q y)
  refine integral_mono_of_nonneg ?_ hint ?_
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s _ => ?_
    exact mul_nonneg (WW_nonneg 𝓕 P X hX hq _)
      (mul_nonneg (Real.exp_pos _).le (WW_nonneg 𝓕 P X hX hq _))
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs' : x' < s := hs
    have hi := W_incr 𝓕 P X hX hq hx' hs'.le hd0
    have he := (Real.exp_pos (-(v * (s - x')))).le
    have hy' : x' + d = y := by rw [hd]; ring
    rw [hy'] at hi
    calc WW P X q x' * (Real.exp (-(v * (s - x'))) * WW P X q (s + d))
        = Real.exp (-(v * (s - x'))) * (WW P X q x' * WW P X q (s + d)) := by ring
      _ ≤ Real.exp (-(v * (s - x'))) * (WW P X q y * WW P X q s) :=
          mul_le_mul_of_nonneg_left hi he
      _ = WW P X q y * (Real.exp (-(v * (s - x'))) * WW P X q s) := by ring

lemma J_le_exp (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) {x : ℝ} (hx : 0 ≤ x) :
    JJ P X q v x ≤ Real.exp (v * x) * (Shared.psi P X v - q)⁻¹ := by
  obtain ⟨hint, hL⟩ := laplace_WW 𝓕 P X hX hq hv
  rw [JJ_eq, ← hL]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine setIntegral_mono_set hint ?_ (Eventually.of_forall (Ioi_subset_Ioi hx))
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t _ =>
    mul_nonneg (Real.exp_pos _).le (WW_nonneg 𝓕 P X hX hq _)

lemma W0_mul_J_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) {y : ℝ} (hy : 0 < y) :
    W0 P X q * JJ P X q v y ≤ WW P X q y * (Shared.psi P X v - q)⁻¹ := by
  have hlim1 : Tendsto (fun x' => WW P X q x' * JJ P X q v y) (𝓝[>] 0)
      (𝓝 (W0 P X q * JJ P X q v y)) := (tendsto_W0 𝓕 P X hX hq).mul_const _
  have hlim2 : Tendsto (fun x' => WW P X q y * (Real.exp (v * x') * (Shared.psi P X v - q)⁻¹))
      (𝓝[>] 0) (𝓝 (WW P X q y * (Real.exp (v * 0) * (Shared.psi P X v - q)⁻¹))) := by
    refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, Real.exp_zero, one_mul] at hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [Ioo_mem_nhdsGT hy] with x' hx'
  calc WW P X q x' * JJ P X q v y ≤ WW P X q y * JJ P X q v x' :=
        J_shift 𝓕 P X hX hq hv hx'.1 hx'.2.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (J_le_exp 𝓕 P X hX hq hv hx'.1.le)
        (WW_nonneg 𝓕 P X hX hq _)

lemma integral_exp_Ioi_zero {v : ℝ} (hv : 0 < v) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(v * t)) = 1 / v := by
  have := integral_exp_mul_Ioi (a := -v) (by linarith) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at this
  rw [this]; field_simp

lemma integrableOn_exp_Ioi_zero {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => Real.exp (-(v * t))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -v) (by linarith) 0
  simpa only [neg_mul] using this

lemma W0_div_le_L (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) (hv0 : 0 < v) :
    W0 P X q / v ≤ (Shared.psi P X v - q)⁻¹ := by
  obtain ⟨hint, hL⟩ := laplace_WW 𝓕 P X hX hq hv
  rw [← hL, div_eq_mul_one_div, ← integral_exp_Ioi_zero hv0, ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_exp_Ioi_zero hv0).const_mul _) hint measurableSet_Ioi
    (fun t ht => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (W0_le 𝓕 P X hX hq ht) (Real.exp_pos _).le

lemma vL_bound (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) (hv0 : 0 < v) {δ : ℝ} (hδ : 0 < δ) :
    v * (Shared.psi P X v - q)⁻¹ * (W0 P X q - Real.exp (-(v * δ)) * WW P X q δ) ≤
      WW P X q δ * W0 P X q := by
  obtain ⟨hint, hL⟩ := laplace_WW 𝓕 P X hX hq hv

  have hhead : ∫ x in Ioc 0 δ, Real.exp (-(v * x)) * WW P X q x ≤ WW P X q δ / v := by
    have h1 : ∫ x in Ioc 0 δ, Real.exp (-(v * x)) * WW P X q x ≤ ∫ x in Ioc 0 δ, WW P X q δ * Real.exp (-(v * x)) := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
        (((integrableOn_exp_Ioi_zero hv0).mono_set Ioc_subset_Ioi_self).const_mul _)
        measurableSet_Ioc (fun x hx => ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (S_W_mono 𝓕 P X hX hq hx.2) (Real.exp_pos _).le
    have h2 : ∫ x in Ioc 0 δ, WW P X q δ * Real.exp (-(v * x)) ≤
        ∫ x in Ioi 0, WW P X q δ * Real.exp (-(v * x)) := by
      refine setIntegral_mono_set ((integrableOn_exp_Ioi_zero hv0).const_mul _) ?_
        (Eventually.of_forall Ioc_subset_Ioi_self)
      exact (ae_restrict_mem measurableSet_Ioi).mono fun x _ =>
        mul_nonneg (WW_nonneg 𝓕 P X hX hq _) (Real.exp_pos _).le
    have h2' : ∫ x in Ioi 0, WW P X q δ * Real.exp (-(v * x)) = WW P X q δ / v := by
      rw [integral_const_mul, integral_exp_Ioi_zero hv0]; ring
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = WW P X q δ / v := h2'

  have htail : ∫ x in Ioi δ, Real.exp (-(v * x)) * WW P X q x =
      Real.exp (-(v * δ)) * JJ P X q v δ := by
    rw [JJ_eq, ← mul_assoc, ← Real.exp_add]; simp
  have hJ := W0_mul_J_le 𝓕 P X hX hq hv hδ
  have hLeq : (Shared.psi P X v - q)⁻¹ = (∫ x in Ioc 0 δ, Real.exp (-(v * x)) * WW P X q x) +
      Real.exp (-(v * δ)) * JJ P X q v δ := by
    have hs1 : ∫ x in Ioi 0, Real.exp (-(v * x)) * WW P X q x =
        (∫ x in Ioc 0 δ, Real.exp (-(v * x)) * WW P X q x) +
          ∫ x in Ioi δ, Real.exp (-(v * x)) * WW P X q x := by
      have := setIntegral_union (Ioc_disjoint_Ioi (le_refl δ)) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ.le))
      rw [Ioc_union_Ioi_eq_Ioi hδ.le] at this
      exact this
    rw [← hL, hs1, htail]
  have hW0 : 0 ≤ W0 P X q := le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact WW_nonneg 𝓕 P X hX hq y)
  have hE := (Real.exp_pos (-(v * δ))).le

  have hA : v * (Shared.psi P X v - q)⁻¹ * W0 P X q ≤ WW P X q δ * W0 P X q +
      v * Real.exp (-(v * δ)) * (W0 P X q * JJ P X q v δ) := by
    rw [hLeq]
    have : v * (∫ x in Ioc 0 δ, Real.exp (-(v * x)) * WW P X q x) ≤ WW P X q δ := by
      have := mul_le_mul_of_nonneg_left hhead hv0.le
      rwa [mul_div_cancel₀ _ hv0.ne'] at this
    have h3 := mul_le_mul_of_nonneg_right this hW0
    have h4 : v * (Real.exp (-(v * δ)) * JJ P X q v δ) * W0 P X q =
        v * Real.exp (-(v * δ)) * (W0 P X q * JJ P X q v δ) := by ring
    nlinarith
  have hB : v * Real.exp (-(v * δ)) * (W0 P X q * JJ P X q v δ) ≤
      v * Real.exp (-(v * δ)) * (WW P X q δ * (Shared.psi P X v - q)⁻¹) :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg hv0.le hE)
  nlinarith

lemma inv_vL_bound (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) (hv0 : 0 < v) {δ : ℝ} (hδ : 0 < δ) (hW0 : 0 < W0 P X q) :
    1 / WW P X q δ - Real.exp (-(v * δ)) / W0 P X q ≤ 1 / (v * (Shared.psi P X v - q)⁻¹) := by
  have hψ := psi_gt 𝓕 P X hX hq hv
  have hL : 0 < (Shared.psi P X v - q)⁻¹ := inv_pos.2 (by linarith)
  have hvL : 0 < v * (Shared.psi P X v - q)⁻¹ := mul_pos hv0 hL
  have hWd : 0 < WW P X q δ := S_W_pos 𝓕 P X hX hq hδ
  have h := vL_bound 𝓕 P X hX hq hv hv0 hδ
  rw [div_sub_div _ _ hWd.ne' hW0.ne', div_le_div_iff₀ (mul_pos hWd hW0) hvL]
  nlinarith

lemma post_factor_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v : ℝ}
    (hv : kap P X q < v) (hv0 : 0 < v) {δ : ℝ} (hδ : 0 < δ) (hW0 : 0 < W0 P X q)
    {y : ℝ} (hy : 0 < y) :
    ZZ P X q v y - (Shared.psi P X v - q) / (v - kap P X q) * WW P X q y ≤
      WW P X q y * (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q) := by
  have hψ := psi_gt 𝓕 P X hX hq hv
  have hκ := kap_pos 𝓕 P X hX hq
  have hpq : 0 < Shared.psi P X v - q := by linarith
  have hWy := WW_nonneg 𝓕 P X hX hq y
  rw [ZZ_eq_J 𝓕 P X hX hq hv hy.le]
  have hJ := W0_mul_J_le 𝓕 P X hX hq hv hy

  have h1 : (Shared.psi P X v - q) * JJ P X q v y ≤ WW P X q y / W0 P X q := by
    rw [le_div_iff₀ hW0]
    have := mul_le_mul_of_nonneg_left hJ hpq.le
    have e : (Shared.psi P X v - q) * (WW P X q y * (Shared.psi P X v - q)⁻¹) = WW P X q y := by
      field_simp
    rw [e] at this
    linarith

  have h2 : 1 / (v * (Shared.psi P X v - q)⁻¹) ≤ (Shared.psi P X v - q) / (v - kap P X q) := by
    rw [one_div, mul_inv, inv_inv, mul_comm]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hpq.le
    exact inv_anti₀ (by linarith) (by linarith)
  have h3 := inv_vL_bound 𝓕 P X hX hq hv hv0 hδ hW0
  have h4 : 1 / WW P X q δ - Real.exp (-(v * δ)) / W0 P X q ≤
      (Shared.psi P X v - q) / (v - kap P X q) := h3.trans h2
  have h5 := mul_le_mul_of_nonneg_left h4 hWy
  rw [div_eq_mul_one_div (WW P X q y)] at h1
  nlinarith

lemma one_sub_ratio_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {b : ℝ}
    (hb : 0 < b) {ε : ℝ} (hε : 0 ≤ ε) (hεb : ε ≤ b / 2) :
    1 - WW P X q (b - ε) / WW P X q b ≤
      4 * (Real.log (WW P X q b) - Real.log (WW P X q (b / 4))) / b * ε := by
  have hc := S_W_logconcave 𝓕 P X hX hq
  have hmono := S_W_mono 𝓕 P X hX hq
  set φ := fun x => Real.log (WW P X q x) with hφ
  have hpos : ∀ x, 0 < x → 0 < WW P X q x := fun x hx => S_W_pos 𝓕 P X hX hq hx
  have hφmono : ∀ x y, 0 < x → x ≤ y → φ x ≤ φ y := fun x y hx hxy =>
    Real.log_le_log (hpos x hx) (hmono hxy)

  have hstep : φ b - φ (b - ε) ≤ 4 * (φ b - φ (b / 4)) / b * ε := by
    rcases eq_or_lt_of_le hε with h0 | h0
    · subst h0; simp
    have hs := hc.slope_anti_adjacent (x := b / 4) (y := b - ε) (z := b)
      (show (0 : ℝ) < b / 4 by positivity) hb (by linarith) (by linarith)
    have e1 : b - (b - ε) = ε := by ring
    rw [e1] at hs
    have hnum : φ (b - ε) - φ (b / 4) ≤ φ b - φ (b / 4) := by
      have := hφmono (b - ε) b (by linarith) (by linarith); linarith
    have hnum0 : 0 ≤ φ (b - ε) - φ (b / 4) := by
      have := hφmono (b / 4) (b - ε) (by positivity) (by linarith); linarith
    have hden : b / 4 ≤ b - ε - b / 4 := by linarith
    have h2 : (φ (b - ε) - φ (b / 4)) / (b - ε - b / 4) ≤ (φ b - φ (b / 4)) / (b / 4) := by
      calc (φ (b - ε) - φ (b / 4)) / (b - ε - b / 4) ≤ (φ (b - ε) - φ (b / 4)) / (b / 4) :=
            div_le_div_of_nonneg_left hnum0 (by positivity) hden
        _ ≤ (φ b - φ (b / 4)) / (b / 4) := div_le_div_of_nonneg_right hnum (by positivity)
    have h3 := hs.trans h2
    rw [div_le_iff₀ h0] at h3
    have : (φ b - φ (b / 4)) / (b / 4) * ε = 4 * (φ b - φ (b / 4)) / b * ε := by
      field_simp
    change φ b - φ (b - ε) ≤ _
    linarith

  have hb' := hpos b hb
  have hbe := hpos (b - ε) (by linarith)
  have hratio : WW P X q (b - ε) / WW P X q b = Real.exp (-(φ b - φ (b - ε))) := by
    simp only [hφ, neg_sub, Real.exp_sub, Real.exp_log hb', Real.exp_log hbe]
  rw [hratio]
  have := Real.add_one_le_exp (-(φ b - φ (b - ε)))
  change 1 - Real.exp (-(φ b - φ (b - ε))) ≤ 4 * (φ b - φ (b / 4)) / b * ε
  linarith

end

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

lemma evar_add_le (f g : ℝ≥0 → ℝ)
    (s : Set ℝ≥0) : eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, us⟩ := p
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

lemma evar_neg (f : ℝ≥0 → ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  unfold eVariationOn
  congr 1; ext p
  refine Finset.sum_congr rfl fun i _ => ?_
  exact edist_neg_neg _ _

lemma antitone_of_rat (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t) {w : ℝ}
    (hw : 0 < w)
    (h : ∀ r1 r2 : ℚ, 0 ≤ r1 → r1 ≤ r2 →
      f (Real.toNNReal r2) - f (Real.toNNReal r1) ≤ ((r2 : ℝ) - r1) / w) :
    Antitone (fun t : ℝ≥0 => f t - (t : ℝ) / w) := by
  intro s t hst
  simp only
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  refine le_of_forall_pos_lt_add fun e he => ?_
  set e' := min (e / 4) (e * w / 4) with he'
  have he'0 : 0 < e' := lt_min (by positivity) (by positivity)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.1 (hrc s) e' he'0
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.1 (hrc t) e' he'0
  have hst' : (s : ℝ) < t := hlt

  obtain ⟨ρ1, hρ1a, hρ1b⟩ := exists_rat_btwn (show (s : ℝ) < min ((s : ℝ) + δ1) t from
    lt_min (by linarith) hst')
  obtain ⟨ρ2, hρ2a, hρ2b⟩ := exists_rat_btwn (show (t : ℝ) < t + min δ2 e' from by
    have := lt_min hδ2 he'0; linarith)
  have hρ10 : (0 : ℝ) ≤ ρ1 := le_trans s.coe_nonneg hρ1a.le
  have hρ20 : (0 : ℝ) ≤ ρ2 := by have := t.coe_nonneg; linarith
  have hr1 : ((Real.toNNReal (ρ1 : ℝ)) : ℝ) = ρ1 := by
    rw [Real.coe_toNNReal _ hρ10]
  have hr2 : ((Real.toNNReal (ρ2 : ℝ)) : ℝ) = ρ2 := by
    rw [Real.coe_toNNReal _ hρ20]
  have hmain := h ρ1 ρ2 (by exact_mod_cast hρ10)
    (by have : (ρ1 : ℝ) ≤ ρ2 := by
          have := min_le_right ((s : ℝ) + δ1) t; linarith
        exact_mod_cast this)

  have c1 : |f ((Real.toNNReal (ρ1 : ℝ))) - f s| < e' := by
    have hm : (Real.toNNReal (ρ1 : ℝ)) ∈ Ici s := by
      show s ≤ (Real.toNNReal (ρ1 : ℝ)); rw [← NNReal.coe_le_coe, hr1]; exact hρ1a.le
    have hd : dist (Real.toNNReal (ρ1 : ℝ)) s < δ1 := by
      rw [NNReal.dist_eq, hr1, abs_of_nonneg (by linarith)]
      have := min_le_left ((s : ℝ) + δ1) t; linarith
    have := h1 hm hd
    rwa [Real.dist_eq] at this
  have c2 : |f ((Real.toNNReal (ρ2 : ℝ))) - f t| < e' := by
    have hm : (Real.toNNReal (ρ2 : ℝ)) ∈ Ici t := by
      show t ≤ (Real.toNNReal (ρ2 : ℝ)); rw [← NNReal.coe_le_coe, hr2]; exact hρ2a.le
    have hd : dist (Real.toNNReal (ρ2 : ℝ)) t < δ2 := by
      rw [NNReal.dist_eq, hr2, abs_of_nonneg (by linarith)]
      have := min_le_left δ2 e'; linarith
    have := h2 hm hd
    rwa [Real.dist_eq] at this
  rw [abs_lt] at c1 c2
  have hρ2e : (ρ2 : ℝ) - t < e' := by have := min_le_right δ2 e'; linarith
  have hdiv : ((ρ2 : ℝ) - ρ1) / w ≤ ((t : ℝ) - s) / w + e' / w := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hw.le
  have hew : e' / w ≤ e / 4 := by
    rw [div_le_iff₀ hw]; have := min_le_right (e / 4) (e * w / 4); linarith
  have he4 : e' ≤ e / 4 := min_le_left _ _
  have hsub : ((t : ℝ) - s) / w = (t : ℝ) / w - (s : ℝ) / w := sub_div _ _ _
  push_cast at hmain
  linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma psi_le_of_W0 (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (hW0 : 0 < W0 P X q)
    {θ : ℝ} (hθ : kap P X q < θ) (hθ0 : 0 < θ) :
    Shared.psi P X θ ≤ q + θ / W0 P X q := by
  have hψ := psi_gt 𝓕 P X hX hq hθ
  have h := W0_div_le_L 𝓕 P X hX hq hθ hθ0
  have hpos : 0 < Shared.psi P X θ - q := by linarith
  rw [div_le_iff₀ hθ0] at h
  have : W0 P X q * (Shared.psi P X θ - q) ≤ θ := by
    have h2 := mul_le_mul_of_nonneg_right h hpos.le
    have e : (Shared.psi P X θ - q)⁻¹ * θ * (Shared.psi P X θ - q) = θ := by field_simp
    linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hW0]
  linarith

lemma tail_zero (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (hW0 : 0 < W0 P X q)
    (t : ℝ≥0) : P {ω | (t : ℝ) / W0 P X q < X t ω} = 0 := by
  have hXL := hX.isSNLevy
  have hκ := kap_pos 𝓕 P X hX hq
  set w := W0 P X q

  have ha : ∀ a : ℝ, 0 < a → P {ω | (t : ℝ) / w + a ≤ X t ω} = 0 := by
    intro a ha
    have hbound : ∀ θ : ℝ, kap P X q < θ →
        P {ω | (t : ℝ) / w + a ≤ X t ω} ≤ ENNReal.ofReal (Real.exp (t * q - θ * a)) := by
      intro θ hθ
      have hθ0 : 0 < θ := hκ.trans hθ
      have hmgf := mgf_exp 𝓕 P X hX hθ0.le t
      have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (θ * X t ω))) P :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((hXL.measurable t).const_mul θ))).aemeasurable
      have hM := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))))
      rw [hmgf] at hM
      have hsub : {ω | (t : ℝ) / w + a ≤ X t ω} ⊆
          {ω | ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))) ≤
            ENNReal.ofReal (Real.exp (θ * X t ω))} := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hθ0.le))
      have hpos : ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have hfin : ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc P {ω | (t : ℝ) / w + a ≤ X t ω}
          ≤ P {ω | ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))) ≤
              ENNReal.ofReal (Real.exp (θ * X t ω))} := measure_mono hsub
        _ ≤ ENNReal.ofReal (Real.exp (t * Shared.psi P X θ)) /
              ENNReal.ofReal (Real.exp (θ * ((t : ℝ) / w + a))) := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin), mul_comm]; exact hM
        _ = ENNReal.ofReal (Real.exp (t * Shared.psi P X θ - θ * ((t : ℝ) / w + a))) := by
            rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        _ ≤ ENNReal.ofReal (Real.exp (t * q - θ * a)) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hψ := psi_le_of_W0 𝓕 P X hX hq hW0 hθ hθ0
            have ht := t.coe_nonneg
            have : (t : ℝ) * Shared.psi P X θ ≤ t * (q + θ / w) := mul_le_mul_of_nonneg_left hψ ht
            have e : (t : ℝ) * (q + θ / w) - θ * ((t : ℝ) / w + a) = t * q - θ * a := by
              field_simp; ring
            linarith
    have hlim : Tendsto (fun θ : ℝ => ENNReal.ofReal (Real.exp (t * q - θ * a))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_atBot_add_const_left _ _ ?_
      exact (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ha)).congr
        (fun θ => by simp)
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_gt_atTop (kap P X q)] with θ hθ using hbound θ hθ
  have hU : {ω | (t : ℝ) / w < X t ω} = ⋃ n : ℕ, {ω | (t : ℝ) / w + 1 / ((n : ℝ) + 1) ≤ X t ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hU]
  exact measure_iUnion_null fun n => ha _ (by positivity)

lemma incr_zero (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (hW0 : 0 < W0 P X q)
    (s u : ℝ≥0) : P {ω | (u : ℝ) / W0 P X q < X (s + u) ω - X s ω} = 0 := by
  have h := (hX.isSNLevy.stationary_increments s u).measure_mem_eq
    (measurableSet_Ioi (a := (u : ℝ) / W0 P X q))
  have e1 : {ω | (u : ℝ) / W0 P X q < X (s + u) ω - X s ω} =
      (fun ω => X (s + u) ω - X s ω) ⁻¹' Ioi ((u : ℝ) / W0 P X q) := rfl
  rw [e1, h]
  exact tail_zero 𝓕 P X hX hq hW0 u

lemma ae_antitone (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (hW0 : 0 < W0 P X q) :
    ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 => X t ω - (t : ℝ) / W0 P X q) := by
  have hall : ∀ᵐ ω ∂P, ∀ r1 r2 : ℚ, 0 ≤ r1 → r1 ≤ r2 →
      X (Real.toNNReal r2) ω - X (Real.toNNReal r1) ω ≤ ((r2 : ℝ) - r1) / W0 P X q := by
    rw [ae_all_iff]; intro r1; rw [ae_all_iff]; intro r2
    by_cases h : 0 ≤ r1 ∧ r1 ≤ r2
    · have h1' : (0 : ℝ) ≤ r1 := by exact_mod_cast h.1
      have h12 : (r1 : ℝ) ≤ r2 := by exact_mod_cast h.2
      have h2' : (0 : ℝ) ≤ (r2 : ℝ) - r1 := by linarith
      have hz := incr_zero 𝓕 P X hX hq hW0 (Real.toNNReal r1) (Real.toNNReal ((r2 : ℝ) - r1))
      have he : Real.toNNReal r1 + Real.toNNReal ((r2 : ℝ) - r1) = Real.toNNReal r2 := by
        rw [← Real.toNNReal_add h1' h2']; congr 1; ring
      rw [he] at hz
      refine (measure_eq_zero_iff_ae_notMem.1 hz).mono fun ω hω _ _ => ?_
      simp only [mem_ofPred_eq, not_lt] at hω
      have : ((Real.toNNReal ((r2 : ℝ) - r1) : ℝ≥0) : ℝ) = ((r2 : ℝ) - r1) :=
        Real.coe_toNNReal _ h2'
      rw [this] at hω
      exact hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hall] with ω hω
  exact antitone_of_rat (fun r => X r ω) (hX.isSNLevy.right_continuous ω) hW0 hω

lemma boundedVar_of_W0 (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q)
    (hW0 : 0 < W0 P X q) : Shared.BoundedVar P X := by
  filter_upwards [ae_antitone 𝓕 P X hX hq hW0] with ω hω t
  set w := W0 P X q
  have hsplit : (fun r => X r ω) = fun r : ℝ≥0 => (r : ℝ) / w + -(-(X r ω - (r : ℝ) / w)) := by
    funext r; ring
  rw [hsplit]
  refine ne_top_of_le_ne_top ?_ (evar_add_le _ _ _)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have hm : MonotoneOn (fun r : ℝ≥0 => (r : ℝ) / w) (Icc 0 t) := fun a _ b _ hab =>
      div_le_div_of_nonneg_right (by exact_mod_cast hab) hW0.le
    have := hm.locallyBoundedVariationOn 0 t ⟨le_rfl, zero_le⟩ ⟨zero_le, le_rfl⟩
    rwa [inter_self] at this
  · rw [evar_neg]
    have hm : MonotoneOn (fun r : ℝ≥0 => -(X r ω - (r : ℝ) / w)) (Icc 0 t) :=
      fun a _ b _ hab => neg_le_neg (hω hab)
    have := hm.locallyBoundedVariationOn 0 t ⟨le_rfl, zero_le⟩ ⟨zero_le, le_rfl⟩
    rwa [inter_self] at this

lemma levyAC_of_W0 (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) {q : ℝ}
    (hq : 0 < q) (hW0 : 0 < W0 P X q) : Shared.LevyAC P X :=
  hS (boundedVar_of_W0 𝓕 P X hX hq hW0)

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

def DD (α β : ℝ≥0) : Set ℝ≥0 := insert β {r | α ≤ r ∧ r ≤ β ∧ ∃ q : ℚ, (r : ℝ) = q}

lemma DD_countable (α β : ℝ≥0) : (DD α β).Countable := by
  refine Set.Countable.insert β ?_
  refine (Set.countable_range (fun q : ℚ => Real.toNNReal q)).mono ?_
  rintro r ⟨-, -, q, hq⟩
  exact ⟨q, by show Real.toNNReal (q : ℝ) = r; rw [← hq, Real.toNNReal_coe]⟩

lemma DD_sub {α β : ℝ≥0} (h : α ≤ β) : DD α β ⊆ Icc α β := by
  rintro r (rfl | ⟨h1, h2, -⟩)
  exacts [⟨h, le_rfl⟩, ⟨h1, h2⟩]

lemma exists_DD_near (α β s : ℝ≥0) (hαs : α ≤ s) (hsβ : s < β) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r ∈ DD α β, s < r ∧ (r : ℝ) < s + δ := by
  have hlt : (s : ℝ) < min ((s : ℝ) + δ) β := lt_min (by linarith) (by exact_mod_cast hsβ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) ≤ q := le_trans s.coe_nonneg hq1.le
  have hsr : s < Real.toNNReal q := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
  have hrβ : Real.toNNReal q ≤ β := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
    exact (hq2.trans_le (min_le_right _ _)).le
  refine ⟨Real.toNNReal q, Or.inr ⟨hαs.trans hsr.le, hrβ, q, Real.coe_toNNReal _ hq0⟩, hsr, ?_⟩
  rw [Real.coe_toNNReal _ hq0]
  exact hq2.trans_le (min_le_left _ _)

lemma discount_coe (q : ℝ) (t : ℝ≥0) :
    Exit.discount q (t : WithTop ℝ≥0) = Real.exp (-q * (t : ℝ)) := rfl

def GoodPath (f : ℝ≥0 → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
    (∀ t : ℝ≥0, 0 < t → f t ≤ Function.leftLim f t)

lemma goodPath_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (ω : Ω) : GoodPath (fun t => X t ω) :=
  ⟨hX.right_continuous ω, hX.left_limits ω, hX.no_positive_jumps ω⟩

lemma tendsto_add_nhdsLT (d u : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => d + r) (𝓝[<] u) (𝓝[<] (d + u)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun r hr => show d + r < d + u from (add_lt_add_iff_left d).2 hr

lemma tendsto_add_nhdsGE (d u : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => d + r) (𝓝[≥] u) (𝓝[≥] (d + u)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun r hr => show d + u ≤ d + r from (add_le_add_iff_left d).2 hr

lemma goodPath_post {f : ℝ≥0 → ℝ} (hf : GoodPath f) (d : ℝ≥0) :
    GoodPath (fun u => f (d + u) - f d) := by
  obtain ⟨hrc, hll, hnj⟩ := hf
  refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact ((hrc (d + u)).tendsto.comp (tendsto_add_nhdsGE d u)).sub tendsto_const_nhds
  · obtain ⟨l, hl⟩ := hll (d + u) (lt_of_lt_of_le hu le_add_self)
    exact ⟨l - f d, (hl.comp (tendsto_add_nhdsLT d u)).sub tendsto_const_nhds⟩
  · obtain ⟨l, hl⟩ := hll (d + u) (lt_of_lt_of_le hu le_add_self)
    have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
    have hne' : (𝓝[<] (d + u)).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, lt_of_lt_of_le hu le_add_self⟩
    have h1 : Function.leftLim (fun u => f (d + u) - f d) u = l - f d :=
      leftLim_eq_of_tendsto ((hl.comp (tendsto_add_nhdsLT d u)).sub tendsto_const_nhds)
    have h2 : Function.leftLim f (d + u) = l := leftLim_eq_of_tendsto hl
    have := hnj (d + u) (lt_of_lt_of_le hu le_add_self)
    rw [h1]; rw [h2] at this
    simp only; linarith

lemma cell_limit (f : ℝ≥0 → ℝ) (hf : GoodPath f) {a : ℝ} (ha : a ≠ 0) (r1 r2 : ℕ → ℝ≥0)
    (h12 : ∀ m, r1 m < r2 m) (h2le : ∀ m, r2 m ≤ 1)
    (hgap : Tendsto (fun m => (r2 m : ℝ) - r1 m) atTop (𝓝 0))
    (hinc : Tendsto (fun m => f (r2 m) - f (r1 m)) atTop (𝓝 a)) :
    ∃ s ∈ Ioc (0 : ℝ≥0) 1, f s - Function.leftLim f s = a := by
  obtain ⟨hrc, hll, -⟩ := hf
  obtain ⟨s, hs, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).tendsto_subseq
    (x := r1) (fun m => ⟨zero_le, ((h12 m).le.trans (h2le m))⟩)
  set g1 := r1 ∘ φ
  set g2 := r2 ∘ φ
  have hgap' : Tendsto (fun m => (g2 m : ℝ) - g1 m) atTop (𝓝 0) := hgap.comp hφ.tendsto_atTop
  have hD : Tendsto (fun m => f (g2 m) - f (g1 m)) atTop (𝓝 a) := hinc.comp hφ.tendsto_atTop
  have hg1 : Tendsto g1 atTop (𝓝 s) := hlim
  have hg2 : Tendsto g2 atTop (𝓝 s) := by
    have h1 : Tendsto (fun m => (g1 m : ℝ)) atTop (𝓝 (s : ℝ)) :=
      (NNReal.continuous_coe.tendsto s).comp hg1
    have h2 : Tendsto (fun m => (g2 m : ℝ)) atTop (𝓝 (s : ℝ)) := by
      have := h1.add hgap'
      simp only [add_zero, add_sub_cancel] at this
      exact this
    exact (NNReal.tendsto_coe.1 h2)
  have h12' : ∀ m, g1 m < g2 m := fun m => h12 (φ m)

  have c1 : ¬ ∃ᶠ m in atTop, s ≤ g1 m := by
    intro hfr
    set G := atTop ⊓ 𝓟 {m | s ≤ g1 m}
    haveI : G.NeBot := frequently_iff_neBot.1 hfr
    have hG1 : Tendsto g1 G (𝓝[≥] s) := tendsto_nhdsWithin_iff.2
      ⟨hg1.mono_left inf_le_left, mem_inf_of_right (fun m hm => hm)⟩
    have hG2 : Tendsto g2 G (𝓝[≥] s) := tendsto_nhdsWithin_iff.2
      ⟨hg2.mono_left inf_le_left, mem_inf_of_right (fun m (hm : s ≤ g1 m) => hm.trans (h12' m).le)⟩
    have h0 : Tendsto (fun m => f (g2 m) - f (g1 m)) G (𝓝 (f s - f s)) :=
      ((hrc s).tendsto.comp hG2).sub ((hrc s).tendsto.comp hG1)
    rw [sub_self] at h0
    exact ha (tendsto_nhds_unique (hD.mono_left inf_le_left) h0)

  have c2 : ¬ ∃ᶠ m in atTop, g2 m < s := by
    intro hfr
    obtain ⟨m0, hm0⟩ := hfr.exists
    have hs0 : 0 < s := lt_of_le_of_lt zero_le hm0
    obtain ⟨l, hl⟩ := hll s hs0
    set G := atTop ⊓ 𝓟 {m | g2 m < s}
    haveI : G.NeBot := frequently_iff_neBot.1 hfr
    have hG1 : Tendsto g1 G (𝓝[<] s) := tendsto_nhdsWithin_iff.2
      ⟨hg1.mono_left inf_le_left, mem_inf_of_right (fun m (hm : g2 m < s) => (h12' m).trans hm)⟩
    have hG2 : Tendsto g2 G (𝓝[<] s) := tendsto_nhdsWithin_iff.2
      ⟨hg2.mono_left inf_le_left, mem_inf_of_right (fun m hm => hm)⟩
    have h0 : Tendsto (fun m => f (g2 m) - f (g1 m)) G (𝓝 (l - l)) :=
      (hl.comp hG2).sub (hl.comp hG1)
    rw [sub_self] at h0
    exact ha (tendsto_nhds_unique (hD.mono_left inf_le_left) h0)
  rw [not_frequently] at c1 c2
  have hev : ∀ᶠ m in atTop, g1 m < s ∧ s ≤ g2 m :=
    (c1.and c2).mono fun m hm => ⟨not_le.1 hm.1, not_lt.1 hm.2⟩
  obtain ⟨m0, hm0⟩ := hev.exists
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hm0.1
  obtain ⟨l, hl⟩ := hll s hs0
  haveI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hG1 : Tendsto g1 atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hg1, hev.mono fun m hm => hm.1⟩
  have hG2 : Tendsto g2 atTop (𝓝[≥] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hg2, hev.mono fun m hm => hm.2⟩
  have h0 : Tendsto (fun m => f (g2 m) - f (g1 m)) atTop (𝓝 (f s - l)) :=
    ((hrc s).tendsto.comp hG2).sub (hl.comp hG1)
  refine ⟨s, ⟨hs0, hs.2⟩, ?_⟩
  rw [leftLim_eq_of_tendsto hl]
  exact tendsto_nhds_unique h0 hD

noncomputable def pT (y a : ℝ) (f : ℝ≥0 → ℝ) : WithTop ℝ≥0 :=
  ⨅ t ∈ {t : ℝ≥0 | 0 < t ∧ y + f t ≤ a}, (t : WithTop ℝ≥0)

lemma Tminus_eq_pT {Ω : Type*} (x : ℝ) (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    Exit.Tminus x X a ω = pT x a (fun t => X t ω) := rfl

lemma Icc_hit_iff_path {f : ℝ≥0 → ℝ} (hf : GoodPath f) (y a : ℝ) {α β : ℝ≥0} (hαβ : α ≤ β) :
    (∃ s ∈ Icc α β, y + f s ≤ a) ↔
      ∀ j : ℕ, ∃ r ∈ DD α β, y + f r < a + 1 / ((j : ℝ) + 1) := by
  obtain ⟨hrc, hll, hnj⟩ := hf
  constructor
  · rintro ⟨s, hs, hsa⟩ j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact ⟨β, Or.inl rfl, by rw [← h]; linarith⟩
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hrc s) _ hj
      obtain ⟨r, hrD, hsr, hrδ⟩ := exists_DD_near α β s hs.1 h δ hδ
      refine ⟨r, hrD, ?_⟩
      have hd : dist r s < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsr.le))]
        linarith
      have := hδ' (show r ∈ Set.Ici s from hsr.le) hd
      rw [Real.dist_eq, abs_lt] at this
      linarith
  · intro h
    by_contra hne
    have hall : ∀ s ∈ Icc α β, -(y + f s) < -a := by
      intro s hs
      by_contra hc
      exact hne ⟨s, hs, by linarith [not_lt.mp hc]⟩
    have hl : ∀ s : ℝ≥0, 0 < s → ∀ c, (fun u => -(y + f u)) s < c →
        ∀ᶠ u in 𝓝[<] s, (fun u => -(y + f u)) u < c := by
      intro s hs c hc
      have hc' : -(y + f s) < c := hc
      obtain ⟨l, hl⟩ := hll s hs
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
      have hjump : f s ≤ l := by
        have := hnj s hs
        rwa [leftLim_eq_of_tendsto hl] at this
      have hlim : Tendsto (fun u => -(y + f u)) (𝓝[<] s) (𝓝 (-(y + l))) := (hl.const_add y).neg
      exact hlim.eventually_lt_const (by linarith)
    obtain ⟨ε, hε, hgap⟩ := Avram2004.Canadized.AV1.uniform_gap (fun u => -(y + f u))
      (fun s => (continuousWithinAt_const.add (hrc s)).neg) hl (-a)
      isCompact_Icc hall
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨r, hr, hra⟩ := h j
    have := hgap r (DD_sub hαβ hr)
    linarith

def MM (a t : ℝ) : Set (ℝ × (ℝ≥0 → ℝ)) :=
  ⋃ (p : ℚ) (q : ℚ), {z | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
    ∀ j : ℕ, ∃ r ∈ DD (Real.toNNReal p) (Real.toNNReal q), z.1 + z.2 r < a + 1 / ((j : ℝ) + 1)}

lemma measurableSet_MM (a t : ℝ) : MeasurableSet (MM a t) := by
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
  by_cases h : 0 < p ∧ p ≤ q ∧ (q : ℝ) < t
  · have heq : {z : ℝ × (ℝ≥0 → ℝ) | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
        ∀ j : ℕ, ∃ r ∈ DD (Real.toNNReal p) (Real.toNNReal q),
          z.1 + z.2 r < a + 1 / ((j : ℝ) + 1)} =
        ⋂ j : ℕ, ⋃ r ∈ DD (Real.toNNReal p) (Real.toNNReal q),
          {z : ℝ × (ℝ≥0 → ℝ) | z.1 + z.2 r < a + 1 / ((j : ℝ) + 1)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
      exact ⟨fun h' => h'.2.2.2, fun h' => ⟨h.1, h.2.1, h.2.2, h'⟩⟩
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.biUnion (DD_countable _ _) fun r _ => ?_
    exact measurableSet_lt (measurable_fst.add ((measurable_pi_apply r).comp measurable_snd))
      measurable_const
  · have : {z : ℝ × (ℝ≥0 → ℝ) | 0 < p ∧ p ≤ q ∧ (q : ℝ) < t ∧
        ∀ j : ℕ, ∃ r ∈ DD (Real.toNNReal p) (Real.toNNReal q),
          z.1 + z.2 r < a + 1 / ((j : ℝ) + 1)} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h'
      exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [this]
    exact MeasurableSet.empty

lemma mem_MM_iff {f : ℝ≥0 → ℝ} (hf : GoodPath f) (y a t : ℝ) :
    (y, f) ∈ MM a t ↔ pT y a f < ((Real.toNNReal t : ℝ≥0) : WithTop ℝ≥0) ∧ 0 < t := by
  unfold MM pT
  simp only [mem_iUnion, mem_ofPred_eq, iInf_lt_iff]
  constructor
  · rintro ⟨p, q, hp, hpq, hqt, h⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have hq0 : (0 : ℝ) ≤ q := by linarith
    have hαβ : Real.toNNReal p ≤ Real.toNNReal q := Real.toNNReal_le_toNNReal hpq'
    obtain ⟨s, ⟨hs1, hs2⟩, hsa⟩ := (Icc_hit_iff_path hf y a hαβ).2 h
    refine ⟨⟨s, ⟨lt_of_lt_of_le (Real.toNNReal_pos.mpr hp') hs1, hsa⟩, ?_⟩, by linarith⟩
    refine WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hs2 ?_)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, Real.coe_toNNReal _ (by linarith)]
    exact hqt
  · rintro ⟨⟨s, ⟨hs0, hsa⟩, hst⟩, ht0⟩
    have hst' : (s : ℝ) < t := by
      have := WithTop.coe_lt_coe.mp hst
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0.le] at this
      exact this
    have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hs0'
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hst'
    have hq0 : (0 : ℝ) ≤ q := by linarith
    have hpq : (p : ℝ) ≤ q := by linarith
    have hαβ : Real.toNNReal p ≤ Real.toNNReal q := Real.toNNReal_le_toNNReal hpq
    refine ⟨p, q, by exact_mod_cast hp1, by exact_mod_cast hpq, hq2, ?_⟩
    refine (Icc_hit_iff_path hf y a hαβ).1 ⟨s, ⟨?_, ?_⟩, hsa⟩
    · exact Real.toNNReal_le_iff_le_coe.mpr hp2.le
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le

noncomputable def DQ (q a : ℝ) (z : ℝ × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
  ⨆ r : ℚ, (MM a r).indicator (fun _ => ENNReal.ofReal (Real.exp (-q * r))) z

lemma measurable_DQ (q a : ℝ) : Measurable (DQ q a) :=
  Measurable.iSup fun r => measurable_const.indicator (measurableSet_MM a r)

def EE (a b : ℝ) : Set (ℝ × (ℝ≥0 → ℝ)) := ⋃ r : ℚ, MM a r \ MM b r

lemma measurableSet_EE (a b : ℝ) : MeasurableSet (EE a b) :=
  MeasurableSet.iUnion fun r => (measurableSet_MM a r).diff (measurableSet_MM b r)

lemma coe_lt_iff_rat {T : WithTop ℝ≥0} {t : ℝ≥0} :
    (t : WithTop ℝ≥0) < T ↔ ∃ r : ℚ, (t : ℝ) < r ∧ ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) < T := by
  constructor
  · intro h
    induction T using WithTop.recTopCoe with
    | top =>
      obtain ⟨r, hr, -⟩ := exists_rat_btwn (show (t : ℝ) < t + 1 by linarith)
      exact ⟨r, hr, WithTop.coe_lt_top _⟩
    | coe T =>
      have h' : (t : ℝ) < T := by exact_mod_cast WithTop.coe_lt_coe.1 h
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h'
      refine ⟨r, hr1, WithTop.coe_lt_coe.2 ?_⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [t.coe_nonneg])]
      exact hr2
  · rintro ⟨r, hr, hrT⟩
    refine lt_of_le_of_lt (WithTop.coe_le_coe.2 ?_) hrT
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [t.coe_nonneg])]
    exact hr.le

lemma DQ_eq {f : ℝ≥0 → ℝ} (hf : GoodPath f) {q : ℝ} (hq : 0 ≤ q) (y a : ℝ) :
    DQ q a (y, f) = ENNReal.ofReal (Exit.discount q (pT y a f)) := by
  unfold DQ
  generalize hT : pT y a f = T
  have hmem : ∀ r : ℚ, (y, f) ∈ MM a r ↔ T < ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) ∧ 0 < (r : ℝ) :=
    fun r => by rw [mem_MM_iff hf, hT]
  induction T using WithTop.recTopCoe with
  | top =>
    have h0 : Exit.discount q (⊤ : WithTop ℝ≥0) = 0 := rfl
    rw [h0, ENNReal.ofReal_zero]
    refine le_antisymm (iSup_le fun r => ?_) zero_le
    rw [indicator_of_notMem (fun h => absurd ((hmem r).1 h).1 (not_lt.2 le_top))]
  | coe t =>
    rw [discount_coe]
    refine le_antisymm (iSup_le fun r => ?_) ?_
    · by_cases h : (y, f) ∈ MM a r
      · rw [indicator_of_mem h]
        obtain ⟨h1, h2⟩ := (hmem r).1 h
        have : (t : ℝ) < r := by
          have := WithTop.coe_lt_coe.1 h1
          rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h2.le] at this
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        nlinarith
      · rw [indicator_of_notMem h]; exact zero_le
    ·
      have hseq : ∀ n : ℕ, ∃ r : ℚ, (t : ℝ) < r ∧ (r : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n =>
        exists_rat_btwn (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                            linarith)
      choose r hr1 hr2 using hseq
      have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-q * (r n)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-q * t)))) := by
        refine ENNReal.tendsto_ofReal (Real.continuous_exp.tendsto _ |>.comp ?_)
        refine Tendsto.const_mul _ ?_
        have h0 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun n => (hr1 n).le) (fun n => (hr2 n).le)
      refine le_of_tendsto' hlim fun n => ?_
      refine le_iSup_of_le (r n) ?_
      have hmn : (y, f) ∈ MM a (r n) := by
        refine (hmem (r n)).2 ⟨WithTop.coe_lt_coe.2 ?_, by linarith [t.coe_nonneg, hr1 n]⟩
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [t.coe_nonneg, hr1 n])]
        exact hr1 n
      rw [indicator_of_mem hmn]

lemma mem_EE_iff {f : ℝ≥0 → ℝ} (hf : GoodPath f) (y a b : ℝ) :
    (y, f) ∈ EE a b ↔ pT y a f < pT y b f := by
  unfold EE
  simp only [mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨r, h1, h2⟩
    rw [mem_MM_iff hf] at h1 h2
    have h3 : ¬ pT y b f < ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) := fun h => h2 ⟨h, h1.2⟩
    exact lt_of_lt_of_le h1.1 (not_lt.1 h3)
  · intro h
    generalize hA : pT y a f = A at h
    induction A using WithTop.recTopCoe with
    | top => exact absurd h (not_lt.2 le_top)
    | coe t =>
      obtain ⟨r, hr, hrT⟩ := coe_lt_iff_rat.1 h
      have hr0 : (0 : ℝ) < r := by
        have := (show (0 : ℝ) ≤ t from t.coe_nonneg)

        linarith [hr]
      refine ⟨r, ?_, ?_⟩
      · rw [mem_MM_iff hf, hA]
        refine ⟨WithTop.coe_lt_coe.2 ?_, hr0⟩
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0.le]; exact hr
      · rw [mem_MM_iff hf]
        exact fun h' => absurd h'.1 (not_lt.2 hrT.le)

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

noncomputable def xi {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  X ((j : ℝ≥0) / n + 1 / n) ω - X ((j : ℝ≥0) / n) ω

lemma grid_le {n j N : ℕ} (h : j < N) : (j : ℝ≥0) / n + 1 / n ≤ (N : ℝ≥0) / n := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact_mod_cast h

lemma np_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (h : 1 - (1 - p) ^ n ≤ 1 / 2) :
    n * p ≤ 2 * (1 - (1 - p) ^ n) := by
  set r := 1 - (1 - p) ^ n with hr
  have h1 : (1 - p) ^ n ≤ Real.exp (-(n * p)) := by
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
      _ = Real.exp (-(n * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpos : 0 < 1 - r := by rw [hr]; linarith
  have h2 : Real.log (1 - r) ≤ -(n * p) := by
    rw [Real.log_le_iff_le_exp hpos]; rw [hr]; linarith
  have h3 := Real.one_sub_inv_le_log_of_pos hpos
  have h4 : 1 - (1 - r)⁻¹ ≥ -(2 * r) := by
    have : (1 - r)⁻¹ ≤ 1 + 2 * r := by
      have hr0 : 0 ≤ r := by rw [hr]; linarith [pow_le_one₀ (n := n) (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)]
      rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
    linarith
  linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma measurable_xi_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {n j N : ℕ} (h : j < N) :
    Measurable[𝓕 ((N : ℝ≥0) / n)] (xi X n j) := by
  have h1 : (j : ℝ≥0) / n ≤ (N : ℝ≥0) / n :=
    le_trans le_self_add (grid_le h)
  exact (((hX.adapted _).mono (𝓕.mono (grid_le h)) le_rfl).sub
    ((hX.adapted _).mono (𝓕.mono h1) le_rfl))

lemma nohit_eq (hX : Shared.IsSNLevyWrt 𝓕 P X) (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (N : ℕ) :
    P {ω | ∀ j < N, xi X n j ω ∉ I} = (P {ω | X (1 / (n : ℝ≥0)) ω ∉ I}) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    set s : ℝ≥0 := (N : ℝ≥0) / n
    set A := {ω | ∀ j < N, xi X n j ω ∉ I}
    set B := (fun ω => X (s + 1 / n) ω - X s ω) ⁻¹' Iᶜ
    have hsplit : {ω | ∀ j < N + 1, xi X n j ω ∉ I} = B ∩ A := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, A, B, s]
      constructor
      · intro h; exact ⟨h N (Nat.lt_succ_self N), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact h2 j h
        · exact h1
    have hA : MeasurableSet[𝓕 s] A := by
      have : A = ⋂ j ∈ Finset.range N, (xi X n j) ⁻¹' Iᶜ := by
        ext ω; simp [A]
      rw [this]
      refine Finset.measurableSet_biInter _ fun j hj => ?_
      exact measurable_xi_le 𝓕 P X hX (Finset.mem_range.1 hj) hI.compl
    have hB : MeasurableSet[MeasurableSpace.comap (fun ω => X (s + 1 / n) ω - X s ω)
        (inferInstance : MeasurableSpace ℝ)] B := ⟨Iᶜ, hI.compl, rfl⟩
    have hind := (Indep_iff _ _ P).1 (hX.indep_past s (1 / n)) B A hB hA
    have hPB : P B = P {ω | X (1 / (n : ℝ≥0)) ω ∉ I} :=
      (hX.isSNLevy.stationary_increments s (1 / n)).measure_mem_eq hI.compl
    rw [hsplit, hind, hPB, ih, pow_succ, mul_comm]

lemma hit_prob (hX : Shared.IsSNLevyWrt 𝓕 P X) (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    P.real {ω | ∃ j < n, xi X n j ω ∈ I} = 1 - (1 - P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ I}) ^ n := by
  have hXm := hX.isSNLevy.measurable
  have hmeasI : MeasurableSet {ω | X (1 / (n : ℝ≥0)) ω ∈ I} := hXm _ hI
  have hcompl : {ω | ∃ j < n, xi X n j ω ∈ I} = {ω | ∀ j < n, xi X n j ω ∉ I}ᶜ := by
    ext ω; simp
  have hm2 : MeasurableSet {ω | ∀ j < n, xi X n j ω ∉ I} := by
    have : {ω | ∀ j < n, xi X n j ω ∉ I} = ⋂ j ∈ Finset.range n, (xi X n j) ⁻¹' Iᶜ := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      (((hXm _).sub (hXm _)) : Measurable (xi X n j)) hI.compl
  rw [hcompl, probReal_compl_eq_one_sub hm2, measureReal_def, nohit_eq 𝓕 P X hX n hI n,
    ENNReal.toReal_pow]
  have : {ω | X (1 / (n : ℝ≥0)) ω ∉ I} = {ω | X (1 / (n : ℝ≥0)) ω ∈ I}ᶜ := rfl
  rw [this, ← measureReal_def, probReal_compl_eq_one_sub hmeasI]

lemma n_prob_le (hX : Shared.IsSNLevyWrt 𝓕 P X) (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (h : P.real {ω | ∃ j < n, xi X n j ω ∈ I} ≤ 1 / 2) :
    n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ I} ≤ 2 * P.real {ω | ∃ j < n, xi X n j ω ∈ I} := by
  rw [hit_prob 𝓕 P X hX n hI] at h ⊢
  exact np_le measureReal_nonneg (by exact measureReal_le_one) n h

def win (a : ℝ) (k : ℕ) : Set ℝ := Icc (a - 1 / ((k : ℝ) + 1)) (a + 1 / ((k : ℝ) + 1))

lemma limsup_null (hX : Shared.IsSNLevyWrt 𝓕 P X) (hAC : Shared.LevyAC P X) {a : ℝ}
    (ha : a ≠ 0) :
    P (⋂ k : ℕ, ⋂ N : ℕ, ⋃ n ≥ N, {ω | ∃ j < n, xi X n j ω ∈ win a k}) = 0 := by
  have hXL := hX.isSNLevy
  have hnull := hAC {a} (measurableSet_singleton a) Real.volume_singleton
  set S := {ω | ∃ t ∈ Ioc (0 : ℝ≥0) 1,
    X t ω - Function.leftLim (fun r => X r ω) t ∈ ({a} : Set ℝ) \ {0}}
  have hS : P S = 0 := measure_eq_zero_iff_ae_notMem.2 (hnull.mono fun ω hω hmem => by
    obtain ⟨t, ht, h⟩ := hmem
    exact hω t ht h)
  refine measure_mono_null ?_ hS
  intro ω hω
  simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop] at hω

  have hc : ∀ k : ℕ, ∃ n, k + 1 ≤ n ∧ ∃ j < n, xi X n j ω ∈ win a k := fun k => by
    obtain ⟨n, hn, h⟩ := hω k (k + 1); exact ⟨n, hn, h⟩
  choose nn hnn jj hjj hwin using hc
  have hnpos : ∀ k, (0 : ℝ) < nn k := fun k => by
    have := hnn k; exact_mod_cast (show 0 < nn k by omega)
  set r1 : ℕ → ℝ≥0 := fun k => (jj k : ℝ≥0) / nn k
  set r2 : ℕ → ℝ≥0 := fun k => (jj k : ℝ≥0) / nn k + 1 / nn k
  have hr12 : ∀ k, r1 k < r2 k := fun k => by
    simp only [r1, r2]
    have : (0 : ℝ≥0) < 1 / (nn k : ℝ≥0) := by
      have h0 : (0 : ℝ≥0) < (nn k : ℝ≥0) := by
        exact_mod_cast (show 0 < nn k by have := hnn k; omega)
      exact one_div_pos.2 h0
    exact lt_add_of_pos_right _ this
  have hr2 : ∀ k, r2 k ≤ 1 := fun k => by
    simp only [r2]
    have h1 := grid_le (n := nn k) (hjj k)
    refine h1.trans ?_
    rw [div_self]; exact_mod_cast (hnpos k).ne'
  have hgap : Tendsto (fun k => (r2 k : ℝ) - r1 k) atTop (𝓝 0) := by
    have he : ∀ k, (r2 k : ℝ) - r1 k = 1 / (nn k : ℝ) := fun k => by
      simp only [r1, r2]; push_cast; ring
    simp_rw [he]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => by have := hnpos k; positivity)
      (fun k => ?_)
    have : (k : ℝ) + 1 ≤ nn k := by exact_mod_cast hnn k
    exact one_div_le_one_div_of_le (by positivity) this
  have hinc : Tendsto (fun k => X (r2 k) ω - X (r1 k) ω) atTop (𝓝 a) := by
    have hb : ∀ k, |X (r2 k) ω - X (r1 k) ω - a| ≤ 1 / ((k : ℝ) + 1) := fun k => by
      have := hwin k
      simp only [win, mem_Icc] at this
      rw [abs_le]; constructor <;> simp only [xi] at this <;> linarith [this.1, this.2]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hb k)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, hs, hjump⟩ := cell_limit (fun r => X r ω) (goodPath_X hXL ω) ha r1 r2 hr12 hr2
    hgap hinc
  exact ⟨s, hs, by simp [hjump, ha]⟩

lemma window_small (hX : Shared.IsSNLevyWrt 𝓕 P X) (hAC : Shared.LevyAC P X) {a : ℝ}
    (ha : a ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ∃ k N : ℕ, ∀ n ≥ N, P.real {ω | ∃ j < n, xi X n j ω ∈ win a k} ≤ β := by
  have hXm := hX.isSNLevy.measurable
  have hmeasA : ∀ k n, MeasurableSet {ω | ∃ j < n, xi X n j ω ∈ win a k} := fun k n => by
    have : {ω | ∃ j < n, xi X n j ω ∈ win a k} = ⋃ j ∈ Finset.range n, (xi X n j) ⁻¹' win a k := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      (((hXm _).sub (hXm _)) : Measurable (xi X n j)) measurableSet_Icc
  set B : ℕ → Set Ω := fun k => ⋂ N : ℕ, ⋃ n ≥ N, {ω | ∃ j < n, xi X n j ω ∈ win a k}
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      hmeasA k n
  have hwin_anti : ∀ k k', k ≤ k' → win a k' ⊆ win a k := fun k k' hk x hx => by
    simp only [win, mem_Icc] at hx ⊢
    have : 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    constructor <;> linarith [hx.1, hx.2]
  have hBanti : Antitone B := fun k k' hk ω hω => by
    simp only [B, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop] at hω ⊢
    intro N
    obtain ⟨n, hn, j, hj, hx⟩ := hω N
    exact ⟨n, hn, j, hj, hwin_anti k k' hk hx⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun k => (hBm k).nullMeasurableSet) hBanti
    ⟨0, measure_ne_top _ _⟩
  rw [limsup_null 𝓕 P X hX hAC ha] at hlim
  have hβ' : (0 : ℝ≥0∞) < ENNReal.ofReal (β / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hβ')).exists

  set C : ℕ → Set Ω := fun N => ⋃ n ≥ N, {ω | ∃ j < n, xi X n j ω ∈ win a k}
  have hCm : ∀ N, MeasurableSet (C N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hmeasA k n
  have hCanti : Antitone C := fun N N' hN ω hω => by
    simp only [C, mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨n, hn, h⟩ := hω
    exact ⟨n, hN.trans hn, h⟩
  have hlim2 := tendsto_measure_iInter_atTop (μ := P) (fun N => (hCm N).nullMeasurableSet) hCanti
    ⟨0, measure_ne_top _ _⟩
  have hβ'' : ENNReal.ofReal (β / 2) < ENNReal.ofReal β :=
    (ENNReal.ofReal_lt_ofReal_iff hβ).2 (by linarith)
  have hk' : P (⋂ N, C N) < ENNReal.ofReal β := lt_trans hk hβ''
  obtain ⟨N, hN⟩ := (hlim2.eventually (gt_mem_nhds hk')).exists
  refine ⟨k, N, fun n hn => ?_⟩
  have hsub : {ω | ∃ j < n, xi X n j ω ∈ win a k} ⊆ C N := fun ω hω => by
    simp only [C, mem_iUnion, exists_prop]; exact ⟨n, hn, hω⟩
  have := (measure_mono hsub).trans hN.le
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal hβ.le this)

lemma uniform_small (hX : Shared.IsSNLevyWrt 𝓕 P X) (hAC : Shared.LevyAC P X) {a1 a2 : ℝ}
    (ha2 : a2 < 0) {β : ℝ} (hβ : 0 < β) :
    ∃ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ Icc a1 a2,
      n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} ≤ β := by
  have hXm := hX.isSNLevy.measurable
  have hβ2 : 0 < min (β / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hch : ∀ a : ℝ, ∃ k N : ℕ, a < 0 → ∀ n ≥ N,
      P.real {ω | ∃ j < n, xi X n j ω ∈ win a k} ≤ min (β / 2) (1 / 2) := by
    intro a
    by_cases h : a < 0
    · obtain ⟨k, N, hkN⟩ := window_small 𝓕 P X hX hAC h.ne hβ2
      exact ⟨k, N, fun _ => hkN⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose kk NN hkN using hch
  set rad : ℝ → ℝ := fun a => 1 / (2 * ((kk a : ℝ) + 1))
  have hrad : ∀ a, 0 < rad a := fun a => by simp only [rad]; positivity
  obtain ⟨t, htK, hcover⟩ := (isCompact_Icc (a := a1) (b := a2)).elim_nhds_subcover
    (fun a => Ioo (a - rad a) (a + rad a)) (fun a _ => Ioo_mem_nhds (by linarith [hrad a])
      (by linarith [hrad a]))
  by_cases hne : t.Nonempty
  swap
  ·
    refine ⟨1, one_pos, 0, fun n _ a ha => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hcover ha
    simp [hne] at this
  obtain ⟨a0, ha0t, ha0min⟩ := t.exists_min_image rad hne
  refine ⟨rad a0, hrad a0, t.sup NN, fun n hn a ha => ?_⟩
  have := hcover ha
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨ai, hit, hai⟩ := this
  have hai0 : ai < 0 := lt_of_le_of_lt (htK ai hit).2 ha2
  have hn' : NN ai ≤ n := le_trans (Finset.le_sup hit) hn
  have hP := hkN ai hai0 n hn'
  have hsub : Icc a (a + rad a0) ⊆ win ai (kk ai) := by
    intro x hx
    simp only [win, mem_Icc] at hx ⊢
    have h1 : rad a0 ≤ rad ai := ha0min ai hit
    have h2 : rad ai = 1 / ((kk ai : ℝ) + 1) / 2 := by simp only [rad]; field_simp
    constructor <;> linarith [hai.1, hai.2, hx.1, hx.2]
  have hmono : P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + rad a0)} ≤
      P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ win ai (kk ai)} :=
    measureReal_mono (fun ω hω => hsub hω)
  have h12 : P.real {ω | ∃ j < n, xi X n j ω ∈ win ai (kk ai)} ≤ 1 / 2 :=
    hP.trans (min_le_right _ _)
  have hnp := n_prob_le 𝓕 P X hX n measurableSet_Icc h12
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + rad a0)}
      ≤ n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ win ai (kk ai)} :=
        mul_le_mul_of_nonneg_left hmono hn0
    _ ≤ 2 * P.real {ω | ∃ j < n, xi X n j ω ∈ win ai (kk ai)} := hnp
    _ ≤ 2 * (β / 2) := by linarith [hP.trans (min_le_left _ _)]
    _ = β := by ring

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

noncomputable def tg (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / n

def PA (k ε : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ≤ ε ∧ -k - ε ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 2 * ε - k ∧ z.2 ≤ -(k / 4)}

lemma measurableSet_PA (k ε : ℝ) : MeasurableSet (PA k ε) := by
  have h1 : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
  have h2 : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le measurable_const (h1.add h2)).inter
      ((measurableSet_le (h1.add h2) measurable_const).inter
        (measurableSet_le h2 measurable_const)))

noncomputable def FA (q k ε : ℝ) (n j : ℕ) (z : ℝ × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ))) * (PA k ε).indicator 1 (z.1, z.2 (1 / (n : ℝ≥0)))

lemma measurable_FA (q k ε : ℝ) (n j : ℕ) : Measurable (FA q k ε n j) := by
  refine measurable_const.mul (Measurable.indicator measurable_const (measurableSet_PA k ε) |>.comp ?_)
  exact measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)

noncomputable def termA {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Tp : Ω → WithTop ℝ≥0) (q k ε : ℝ)
    (n j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω}.indicator
    (fun ω => FA q k ε n j (X (tg n j) ω, postPath X (tg n j) ω)) ω

noncomputable def SA {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Tp : Ω → WithTop ℝ≥0) (q k ε : ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, termA X Tp q k ε n j ω

lemma coe_tg (n j : ℕ) : (tg n j : ℝ) = (j : ℝ) / n := by
  simp [tg, NNReal.coe_div]

lemma A_pointwise {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Tp : Ω → WithTop ℝ≥0) (ω : Ω)
    (hf : GoodPath (fun t => X t ω)) {q k ε : ℝ} (hq : 0 ≤ q) (hk : 0 < k) (hε : 0 < ε)
    (τ : ℝ≥0) (hτ : 0 < τ) (hTp : (τ : WithTop ℝ≥0) < Tp ω) (h1 : -k < X τ ω)
    (h2 : X τ ω ≤ ε - k) (h3 : ∀ t : ℝ≥0, 0 < t → t < τ → ε - k / 2 < X t ω)
    (h4 : ∀ t : ℝ≥0, t < τ → X t ω < ε) :
    ENNReal.ofReal (Real.exp (-q * τ)) ≤ liminf (fun n => SA X Tp q k ε n ω) atTop := by
  obtain ⟨hrc, hll, -⟩ := hf
  obtain ⟨l, hl⟩ := hll τ hτ
  haveI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  have hlge : ε - k / 2 ≤ l := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsLT hτ] with t ht using (h3 t ht.1 ht.2).le
  set jn : ℕ → ℕ := fun n => ⌈(n : ℝ) * τ⌉₊ - 1 with hjn
  have hτr : (0 : ℝ) < τ := hτ

  have hceil_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌈(n : ℝ) * τ⌉₊ := fun n hn => by
    rw [Nat.one_le_ceil_iff]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hj1 : ∀ n : ℕ, 1 ≤ n → ((jn n : ℕ) : ℝ) + 1 = ⌈(n : ℝ) * τ⌉₊ := fun n hn => by
    simp only [hjn]; rw [Nat.cast_sub (hceil_pos n hn)]; push_cast; ring
  have hA : ∀ n : ℕ, 1 ≤ n → ((jn n : ℕ) : ℝ) < n * τ := fun n hn => by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ n * τ by positivity)
    have h := hj1 n hn; linarith
  have hB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * τ ≤ ((jn n : ℕ) : ℝ) + 1 := fun n hn => by
    rw [hj1 n hn]; exact Nat.le_ceil _

  set g1 : ℕ → ℝ≥0 := fun n => tg n (jn n)
  set g2 : ℕ → ℝ≥0 := fun n => tg n (jn n) + 1 / n
  have hg1r : ∀ n : ℕ, 1 ≤ n → (g1 n : ℝ) < τ ∧ (τ : ℝ) - 1 / n ≤ g1 n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [g1, coe_tg]
    constructor
    · rw [div_lt_iff₀ hn0]; linarith [hA n hn]
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]; linarith [hB n hn]
  have hg2r : ∀ n : ℕ, 1 ≤ n → (τ : ℝ) ≤ g2 n ∧ (g2 n : ℝ) ≤ τ + 1 / n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (g2 n : ℝ) = ((jn n : ℝ) + 1) / n := by
      simp only [g2, NNReal.coe_add, coe_tg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
      ring
    rw [e]
    constructor
    · rw [le_div_iff₀ hn0]; linarith [hB n hn]
    · rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']; linarith [hA n hn]
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hT1 : Tendsto g1 atTop (𝓝[<] τ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev1.mono fun n hn => ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hlow : Tendsto (fun n : ℕ => (τ : ℝ) - 1 / n) atTop (𝓝 τ) := by
        simpa using (tendsto_const_nhds (x := (τ : ℝ))).sub hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
        (hev1.mono fun n hn => (hg1r n hn).2) (hev1.mono fun n hn => (hg1r n hn).1.le)
    · show g1 n < τ
      exact_mod_cast (hg1r n hn).1
  have hT2 : Tendsto g2 atTop (𝓝[≥] τ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev1.mono fun n hn => ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hup : Tendsto (fun n : ℕ => (τ : ℝ) + 1 / n) atTop (𝓝 τ) := by
        simpa using (tendsto_const_nhds (x := (τ : ℝ))).add hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (hev1.mono fun n hn => (hg2r n hn).1) (hev1.mono fun n hn => (hg2r n hn).2)
    · show τ ≤ g2 n
      exact_mod_cast (hg2r n hn).1
  have hX1 : Tendsto (fun n => X (g1 n) ω) atTop (𝓝 l) := hl.comp hT1
  have hX2 : Tendsto (fun n => X (g2 n) ω) atTop (𝓝 (X τ ω)) := (hrc τ).tendsto.comp hT2
  have hev2 : ∀ᶠ n in atTop, -k - ε < X (g2 n) ω := hX2.eventually_const_lt (by linarith)
  have hev3 : ∀ᶠ n in atTop, X (g2 n) ω < 2 * ε - k := hX2.eventually_lt_const (by linarith)
  have hev4 : ∀ᶠ n in atTop, X (g2 n) ω - X (g1 n) ω < -(k / 4) :=
    (hX2.sub hX1).eventually_lt_const (by linarith)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev1, hev2, hev3, hev4] with n hn e2 e3 e4
  have hg1τ : g1 n < τ := by exact_mod_cast (hg1r n hn).1
  calc ENNReal.ofReal (Real.exp (-q * τ)) ≤ termA X Tp q k ε n (jn n) ω := by
        have hmem : ω ∈ {ω | ((tg n (jn n) : ℝ≥0) : WithTop ℝ≥0) < Tp ω} :=
          lt_trans (WithTop.coe_lt_coe.2 hg1τ) hTp
        rw [termA, indicator_of_mem hmem, FA]
        have hPA : (X (tg n (jn n)) ω, postPath X (tg n (jn n)) ω (1 / (n : ℝ≥0))) ∈ PA k ε := by
          simp only [PA, mem_ofPred_eq, postPath]
          change X (g1 n) ω ≤ ε ∧ -k - ε ≤ X (g1 n) ω + (X (g2 n) ω - X (g1 n) ω) ∧
            X (g1 n) ω + (X (g2 n) ω - X (g1 n) ω) ≤ 2 * ε - k ∧ X (g2 n) ω - X (g1 n) ω ≤ -(k / 4)
          refine ⟨(h4 _ hg1τ).le, by linarith, by linarith, e4.le⟩
        rw [indicator_of_mem hPA, Pi.one_apply, mul_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : (tg n (jn n) : ℝ) ≤ τ := (hg1r n hn).1.le
        nlinarith
    _ ≤ SA X Tp q k ε n ω := ENNReal.le_tsum (jn n)

lemma inv_one_sub_exp_le {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-x))⁻¹ ≤ 1 / x + 1 := by
  have h1 : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h2 : 0 < 1 - Real.exp (-x) := by linarith
  rw [inv_le_iff_one_le_mul₀ h2]
  have h3 : (1 + x) * Real.exp (-x) ≤ 1 := by
    have := Real.add_one_le_exp x
    calc (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e : (1 / x + 1) * (1 - Real.exp (-x)) = (1 + x) * (1 - Real.exp (-x)) / x := by
    field_simp
  rw [e, le_div_iff₀ hx]
  nlinarith

lemma geom_bound {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) (T : WithTop ℝ≥0) :
    ∑' j, {_x : Unit | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < T}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) () ≤
      ENNReal.ofReal (1 + (n / q + 1) * (1 - Exit.discount q T)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r := Real.exp (-(q / n)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; have : 0 < q / n := by positivity
                         linarith
  have hpow : ∀ j : ℕ, Real.exp (-q * (tg n j : ℝ)) = r ^ j := fun j => by
    rw [hr, ← Real.exp_nat_mul, coe_tg]; congr 1; field_simp
  have hinvr : (1 - r)⁻¹ ≤ n / q + 1 := by
    have := inv_one_sub_exp_le (show 0 < q / n by positivity)
    rw [← hr] at this; convert this using 2; field_simp
  set g : ℕ → ℝ := fun j => if ((tg n j : ℝ≥0) : WithTop ℝ≥0) < T then r ^ j else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; split_ifs <;> positivity
  have hgle : ∀ j, g j ≤ r ^ j := fun j => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · positivity
  have hsum : Summable g :=
    Summable.of_nonneg_of_le hg0 hgle (summable_geometric_of_lt_one hr0 hr1)
  have hterm : ∀ j, {_x : Unit | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < T}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) () = ENNReal.ofReal (g j) := by
    intro j
    simp only [hg, indicator, mem_ofPred_eq, hpow]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  induction T using WithTop.recTopCoe with
  | top =>
    have : g = fun j => r ^ j := funext fun j => by
      simp only [hg]; rw [if_pos (WithTop.coe_lt_top _)]
    rw [this, tsum_geometric_of_lt_one hr0 hr1]
    have : Exit.discount q (⊤ : WithTop ℝ≥0) = 0 := rfl
    rw [this]; linarith
  | coe t =>
    set J := ⌈(n : ℝ) * t⌉₊ with hJ
    have hmemJ : ∀ j : ℕ, ((tg n j : ℝ≥0) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ↔ j < J := by
      intro j
      rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, coe_tg, div_lt_iff₀ hn0, hJ, Nat.lt_ceil,
        mul_comm]
    have htsum : ∑' j, g j = ∑ j ∈ Finset.range J, r ^ j := by
      rw [tsum_eq_sum (s := Finset.range J)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hg]; rw [if_pos ((hmemJ j).2 (Finset.mem_range.1 hj))]
      · intro j hj
        simp only [hg]
        rw [if_neg (fun h => hj (Finset.mem_range.2 ((hmemJ j).1 h)))]
    rw [htsum, geom_sum_eq hr1.ne]
    have hdisc : Exit.discount q (t : WithTop ℝ≥0) = Real.exp (-q * t) := rfl
    rw [hdisc]

    have hJlt : (J : ℝ) < n * t + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrJ : r * Real.exp (-q * t) ≤ r ^ J := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (J : ℝ) * (q / n) ≤ q / n + q * t := by
        have h := mul_le_mul_of_nonneg_right hJlt.le (show 0 ≤ q / n by positivity)
        have e : ((n : ℝ) * t + 1) * (q / n) = q / n + q * t := by field_simp; ring
        linarith
      linarith
    have h1r : 0 < 1 - r := by linarith
    have hfrac : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
      rw [← neg_sub, ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
    rw [hfrac, div_le_iff₀ h1r]
    have hE : Real.exp (-q * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := t.coe_nonneg; nlinarith
    have hrE : 0 ≤ 1 - Real.exp (-q * t) := by linarith

    have key : r * (1 - Real.exp (-q * t)) ≤ (1 - r) * ((n / q + 1) * (1 - Real.exp (-q * t))) := by
      have h3 : 1 ≤ (1 - r) * (n / q + 1) := by
        have := mul_le_mul_of_nonneg_left hinvr h1r.le
        rwa [mul_inv_cancel₀ h1r.ne'] at this
      nlinarith
    nlinarith

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

open Classical in

noncomputable def Sup' {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ t, c < X t ω then ((Markov92562e40.pass X c ω : ℝ≥0) : WithTop ℝ≥0) else ⊤

lemma Sup'_lt_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (t : ℝ≥0) :
    Sup' X c ω < t ↔ ∃ s, s < t ∧ c < X s ω := by
  unfold Sup'
  split_ifs with h
  · rw [WithTop.coe_lt_coe]; unfold Markov92562e40.pass
    constructor
    · intro hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt h hlt
      exact ⟨s, hst, hs⟩
    · rintro ⟨s, hst, hs⟩
      exact csInf_lt_of_lt (OrderBot.bddBelow _) hs hst
  · simp only [not_top_lt, false_iff]
    rintro ⟨s, -, hs⟩; exact h ⟨s, hs⟩

lemma Sup'_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (c : ℝ) :
    IsStoppingTime 𝓕 (Sup' X c) := by
  have := hX.right_continuous_filtration
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  have heq : {ω | Sup' X c ω < t} =
      ⋃ q : ℚ, {ω | Real.toNNReal q < t ∧ c < X (Real.toNNReal q) ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, Sup'_lt_iff]
    constructor
    · intro h; exact exists_rat_hit _ (hX.isSNLevy.right_continuous ω) h
    · rintro ⟨q, hq, hq'⟩; exact ⟨_, hq, hq'⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases h : Real.toNNReal q < t
  · have hm : MeasurableSet[𝓕 (Real.toNNReal q)] (X (Real.toNNReal q) ⁻¹' Ioi c) :=
      (hX.adapted _) measurableSet_Ioi
    convert 𝓕.mono h.le _ hm using 1
    ext ω; simp [h]
  · simp [h]

lemma Sup'_le_of {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (t : ℝ≥0)
    (h : c < X t ω) : Sup' X c ω ≤ t := by
  unfold Sup'
  rw [if_pos ⟨t, h⟩]
  exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)

lemma disc_inj (T T' : WithTop ℝ≥0) (h : Exit.discount 1 T = Exit.discount 1 T') : T = T' := by
  induction T using WithTop.recTopCoe with
  | top =>
    induction T' using WithTop.recTopCoe with
    | top => rfl
    | coe t' =>
      exfalso; change (0 : ℝ) = Real.exp (-1 * (t' : ℝ)) at h
      exact (Real.exp_pos _).ne' h.symm
  | coe t =>
    induction T' using WithTop.recTopCoe with
    | top =>
      exfalso; change Real.exp (-1 * (t : ℝ)) = 0 at h
      exact (Real.exp_pos _).ne' h
    | coe t' =>
      change Real.exp (-1 * (t : ℝ)) = Real.exp (-1 * (t' : ℝ)) at h
      have := Real.exp_injective h
      congr 1; exact NNReal.coe_injective (by linarith)

lemma disc_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe t => exact (Real.exp_pos _).le

lemma disc_anti {q : ℝ} (hq : 0 ≤ q) {T T' : WithTop ℝ≥0} (h : T ≤ T') :
    Exit.discount q T' ≤ Exit.discount q T := by
  induction T' using WithTop.recTopCoe with
  | top => exact disc_nonneg q T
  | coe t' =>
    induction T using WithTop.recTopCoe with
    | top => exact absurd h (not_le.2 (WithTop.coe_lt_top t'))
    | coe t =>
      have ht : (t : ℝ) ≤ t' := by exact_mod_cast WithTop.coe_le_coe.1 h
      change Real.exp (-q * (t' : ℝ)) ≤ Real.exp (-q * (t : ℝ))
      exact Real.exp_le_exp.2 (by nlinarith)

lemma iInf_coe_of_nonempty (S : Set ℝ≥0) (hS : S.Nonempty) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← sInf_image, WithTop.coe_sInf' hS (OrderBot.bddBelow S)]

lemma Tplus_le_Sup' {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) {y b : ℝ}
    (hyb : y < b) (ω : Ω) : Exit.Tplus y X b ω ≤ Sup' X (b - y) ω := by
  unfold Sup'
  split_ifs with hex
  · unfold Exit.Tplus Markov92562e40.pass
    have hne : {t | b - y < X t ω}.Nonempty := hex
    rw [← iInf_coe_of_nonempty _ hne]
    refine biInf_mono fun t (ht : b - y < X t ω) => ?_
    refine ⟨?_, by linarith⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
    · rw [← h, hX0] at ht; linarith
    · exact h
  · exact le_top

lemma disc_Sup'_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) :
    ENNReal.ofReal (Exit.discount q (Sup' X c ω)) =
      {ω | ∃ t, c < X t ω}.indicator (expPass X q c) ω := by
  unfold Sup'
  split_ifs with hex
  · rw [indicator_of_mem (show ω ∈ {ω | ∃ t, c < X t ω} from hex)]
    unfold expPass
    change ENNReal.ofReal (Real.exp (-q * _)) = _
    congr 2; ring
  · rw [indicator_of_notMem (show ω ∉ {ω | ∃ t, c < X t ω} from hex)]
    exact ENNReal.ofReal_zero

theorem Tplus_ae {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {y b : ℝ} (hyb : y < b) : ∀ᵐ ω ∂P, Exit.Tplus y X b ω = Sup' X (b - y) ω := by
  have hXL := hX.isSNLevy
  have hc : 0 < b - y := by linarith
  have hup := S_up_laplace 𝓕 P X hX one_pos hyb
  have hI : Integrable (fun ω => Exit.discount 1 (Exit.Tplus y X b ω)) P := by
    by_contra h
    rw [integral_undef h] at hup
    exact (Real.exp_pos _).ne' hup.symm
  have hlow : ∀ ω, ENNReal.ofReal (Exit.discount 1 (Sup' X (b - y) ω)) ≤
      ENNReal.ofReal (Exit.discount 1 (Exit.Tplus y X b ω)) := fun ω =>
    ENNReal.ofReal_le_ofReal (disc_anti zero_le_one (Tplus_le_Sup' hXL.start_zero hyb ω))
  have hlS : ∫⁻ ω, ENNReal.ofReal (Exit.discount 1 (Sup' X (b - y) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(kap P X 1 * (b - y)))) := by
    rw [lintegral_congr fun ω => disc_Sup'_eq X 1 (b - y) ω,
      lintegral_indicator (measurableSet_exceeds hXL (b - y)),
      laplace_rpow 𝓕 P X hX zero_le_one hc, laplace_eq_kap 𝓕 P X hX zero_le_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le, ← Real.exp_mul]
    congr 2; ring
  have hlT : ∫⁻ ω, ENNReal.ofReal (Exit.discount 1 (Exit.Tplus y X b ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(kap P X 1 * (b - y)))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ω => disc_nonneg _ _), hup]
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hlow)
    (by rw [hlS]; exact ENNReal.ofReal_ne_top) hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (by rw [hlS, hlT])
  filter_upwards [hae] with ω hω
  have := (ENNReal.ofReal_eq_ofReal_iff (disc_nonneg _ _) (disc_nonneg _ _)).1 hω
  exact (disc_inj _ _ this).symm

lemma Tplus_le_Sup0 {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) {ε : ℝ} (hε : 0 < ε)
    (ω : Ω) : Exit.Tplus 0 X ε ω ≤ Sup' X ε ω := by
  have := Tplus_le_Sup' hX0 hε ω
  rwa [sub_zero] at this

lemma Tplus_ae0 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, Exit.Tplus 0 X ε ω = Sup' X ε ω := by
  filter_upwards [Tplus_ae 𝓕 P X hX hε] with ω hω
  rwa [sub_zero] at hω

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma discount_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => exact le_of_eq (rfl : Exit.discount q (⊤ : WithTop ℝ≥0) = 0).symm
  | coe t => rw [discount_coe]; exact (Real.exp_pos _).le

lemma discount_le_one {q : ℝ} (hq : 0 ≤ q) (T : WithTop ℝ≥0) : Exit.discount q T ≤ 1 := by
  induction T using WithTop.recTopCoe with
  | top => exact (show Exit.discount q (⊤ : WithTop ℝ≥0) = 0 from rfl).le.trans zero_le_one
  | coe t =>
    rw [discount_coe, Real.exp_le_one_iff]
    have := t.coe_nonneg; nlinarith

lemma measurable_termA (hX : Shared.IsSNLevyWrt 𝓕 P X) {Tp : Ω → WithTop ℝ≥0}
    (hTp : IsStoppingTime 𝓕 Tp) (q k ε : ℝ) (n j : ℕ) :
    Measurable (termA X Tp q k ε n j) := by
  have hXm := hX.isSNLevy.measurable
  have hA : MeasurableSet {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω} := by
    have : {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω} = {ω | Tp ω ≤ (tg n j : ℝ≥0)}ᶜ := by
      ext ω; exact (not_le (α := WithTop ℝ≥0)).symm
    rw [this]; exact (𝓕.le _ _ (hTp.measurableSet_le _)).compl
  exact (measurable_FA q k ε n j |>.comp ((hXm _).prodMk (measurable_postPath X hXm _))).indicator hA

lemma inner_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {k ε η β : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hη : 3 * ε ≤ η) {n : ℕ} (hn : 1 ≤ n)
    (hU : ∀ a ∈ Icc (-k - 1) (-(k / 4)),
      n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} ≤ β) (x : ℝ) :
    P {ω | (x, X (1 / (n : ℝ≥0)) ω) ∈ PA k ε} ≤ ENNReal.ofReal (β / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : x ≤ ε
  · set a := -k - ε - x
    by_cases ha : a ≤ -(k / 4)
    · have haI : a ∈ Icc (-k - 1) (-(k / 4)) := ⟨by simp only [a]; linarith, ha⟩
      have hsub : {ω | (x, X (1 / (n : ℝ≥0)) ω) ∈ PA k ε} ⊆
          {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} := by
        intro ω hω
        simp only [PA, mem_ofPred_eq] at hω
        simp only [mem_ofPred_eq, mem_Icc, a]
        constructor <;> linarith [hω.2.1, hω.2.2.1]
      calc P {ω | (x, X (1 / (n : ℝ≥0)) ω) ∈ PA k ε}
          ≤ P {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (β / n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [le_div_iff₀ hn0, mul_comm]; exact hU a haI
    · have : {ω | (x, X (1 / (n : ℝ≥0)) ω) ∈ PA k ε} = ∅ := by
        ext ω
        simp only [PA, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        simp only [a, not_le] at ha
        linarith [h.2.1, h.2.2.2]
      rw [this, measure_empty]; exact bot_le
  · have : {ω | (x, X (1 / (n : ℝ≥0)) ω) ∈ PA k ε} = ∅ := by
      ext ω
      simp only [PA, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hx h.1
    rw [this, measure_empty]; exact bot_le

lemma termA_lintegral_le (hX : Shared.IsSNLevyWrt 𝓕 P X) {Tp : Ω → WithTop ℝ≥0}
    (hTp : IsStoppingTime 𝓕 Tp) {q k ε η β : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hη : 3 * ε ≤ η) {n : ℕ} (hn : 1 ≤ n)
    (hU : ∀ a ∈ Icc (-k - 1) (-(k / 4)),
      n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} ≤ β) (j : ℕ) :
    ∫⁻ ω, termA X Tp q k ε n j ω ∂P ≤ ENNReal.ofReal (β / n) *
      ∫⁻ ω, {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) ω ∂P := by
  have hXm := hX.isSNLevy.measurable
  set A := {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω} with hAdef
  have hAF : MeasurableSet[𝓕 (tg n j)] A := by
    have : A = {ω | Tp ω ≤ (tg n j : ℝ≥0)}ᶜ := by ext ω; exact (not_le (α := WithTop ℝ≥0)).symm
    rw [this]; exact (hTp.measurableSet_le _).compl
  have hA : MeasurableSet A := 𝓕.le _ _ hAF
  have hAV : ∀ S : Set ℝ, MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] (A ∩ (X (tg n j)) ⁻¹' S ∩ {ω | (fun _ => tg n j) ω ≤ t}) := by
    intro S hS t
    by_cases ht : tg n j ≤ t
    · have : {ω : Ω | (fun _ => tg n j) ω ≤ t} = univ := by ext ω; simp [ht]
      rw [this, inter_univ]
      exact 𝓕.mono ht _ (hAF.inter ((hX.adapted (tg n j)) hS))
    · have : {ω : Ω | (fun _ => tg n j) ω ≤ t} = ∅ := by ext ω; simp [ht]
      rw [this, inter_empty]; exact @MeasurableSet.empty _ (𝓕 t)
  have hsm := sm_freeze 𝓕 P X hX (fun _ => tg n j) measurable_const hA (hXm (tg n j)) hAV
    (measurable_FA q k ε n j)
  change ∫⁻ ω, A.indicator (fun ω => FA q k ε n j (X (tg n j) ω, postPath X (tg n j) ω)) ω ∂P ≤ _
  rw [lintegral_indicator hA, hsm, lintegral_indicator_const hA]
  calc ∫⁻ ω in A, ∫⁻ ω', FA q k ε n j (X (tg n j) ω, fun u => X u ω') ∂P ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ))) * ENNReal.ofReal (β / n) ∂P := by
        refine lintegral_mono fun ω => ?_
        simp only [FA]
        have hmeas : Measurable (fun ω' => (PA k ε).indicator (1 : ℝ × ℝ → ℝ≥0∞)
            (X (tg n j) ω, X (1 / (n : ℝ≥0)) ω')) :=
          (Measurable.indicator measurable_const (measurableSet_PA k ε)).comp
            (measurable_const.prodMk (hXm _))
        rw [lintegral_const_mul _ hmeas]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have : (fun ω' => (PA k ε).indicator (1 : ℝ × ℝ → ℝ≥0∞) (X (tg n j) ω, X (1 / (n : ℝ≥0)) ω'))
            = {ω' | (X (tg n j) ω, X (1 / (n : ℝ≥0)) ω') ∈ PA k ε}.indicator 1 := by
          ext ω'; simp [indicator]
        rw [this, lintegral_indicator_one]
        · exact inner_le 𝓕 P X hX hk hε hε1 hη hn hU _
        · exact measurableSet_PA k ε |>.preimage (measurable_const.prodMk (hXm _))
    _ = ENNReal.ofReal (β / n) * (ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ))) * P A) := by
        rw [setLIntegral_const]; ring

lemma caseA_bound (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k ε η β : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη : 3 * ε ≤ η) (hβ : 0 ≤ β) {N : ℕ}
    (hU : ∀ n ≥ N, ∀ a ∈ Icc (-k - 1) (-(k / 4)),
      n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} ≤ β) :
    ∫⁻ ω, liminf (fun n => SA X (Sup' X ε) q k ε n ω) atTop ∂P ≤
      ENNReal.ofReal (β * kap P X q * ε / q) := by
  set Tp := Sup' X ε with hTpdef
  have hTp : IsStoppingTime 𝓕 Tp := Sup'_isStoppingTime 𝓕 P X hX ε
  have hD := S_up_laplace 𝓕 P X hX hq (y := 0) (b := ε) hε
  rw [sub_zero] at hD
  rw [integral_congr_ae ((Tplus_ae0 𝓕 P X hX hε).mono fun ω hω => by
    show Exit.discount q (Exit.Tplus 0 X ε ω) = Exit.discount q (Tp ω); rw [hω])] at hD
  have hDi : Integrable (fun ω => Exit.discount q (Tp ω)) P := by
    by_contra h
    rw [integral_undef h] at hD
    exact (Real.exp_pos _).ne' hD.symm
  set κ := kap P X q
  have hSAm : ∀ n, Measurable (SA X Tp q k ε n) := fun n =>
    Measurable.ennreal_tsum fun j => measurable_termA 𝓕 P X hX hTp q k ε n j
  set b : ℕ → ℝ := fun n => β / n * (1 + (n / q + 1) * (κ * ε)) with hb
  have hstep : ∀ n : ℕ, N ≤ n → 1 ≤ n → ∫⁻ ω, SA X Tp q k ε n ω ∂P ≤ ENNReal.ofReal (b n) := by
    intro n hnN hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hindm : ∀ j : ℕ, Measurable (fun ω => {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) ω) := by
      intro j
      refine measurable_const.indicator ?_
      have : {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω} = {ω | Tp ω ≤ (tg n j : ℝ≥0)}ᶜ := by
        ext ω; exact (not_le (α := WithTop ℝ≥0)).symm
      rw [this]; exact (𝓕.le _ _ (hTp.measurableSet_le _)).compl
    have hc : 0 ≤ (n : ℝ) / q + 1 := by positivity
    have hf_nn : ∀ ω, 0 ≤ 1 + ((n : ℝ) / q + 1) * (1 - Exit.discount q (Tp ω)) := fun ω => by
      have := discount_le_one hq.le (Tp ω); nlinarith
    have h1d : Integrable (fun ω => 1 - Exit.discount q (Tp ω)) P := (integrable_const _).sub hDi
    have h2d : Integrable (fun ω => ((n : ℝ) / q + 1) * (1 - Exit.discount q (Tp ω))) P :=
      h1d.const_mul _
    have hfi : Integrable (fun ω => 1 + ((n : ℝ) / q + 1) * (1 - Exit.discount q (Tp ω))) P :=
      (integrable_const _).add h2d
    have hint : ∫ ω, (1 + ((n : ℝ) / q + 1) * (1 - Exit.discount q (Tp ω))) ∂P =
        1 + ((n : ℝ) / q + 1) * (1 - Real.exp (-(κ * ε))) := by
      rw [integral_add (integrable_const _) h2d,
        integral_const_mul, integral_sub (integrable_const _) hDi, hD]
      simp
    have hexp : 1 - Real.exp (-(κ * ε)) ≤ κ * ε := by
      have := Real.add_one_le_exp (-(κ * ε)); linarith
    calc ∫⁻ ω, SA X Tp q k ε n ω ∂P
        = ∑' j, ∫⁻ ω, termA X Tp q k ε n j ω ∂P :=
          lintegral_tsum fun j => (measurable_termA 𝓕 P X hX hTp q k ε n j).aemeasurable
      _ ≤ ∑' j, ENNReal.ofReal (β / n) * ∫⁻ ω, {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω}.indicator
            (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) ω ∂P :=
          ENNReal.tsum_le_tsum fun j =>
            termA_lintegral_le 𝓕 P X hX hTp hk hε hε1 hη hn (hU n hnN) j
      _ = ENNReal.ofReal (β / n) * ∫⁻ ω, ∑' j, {ω | ((tg n j : ℝ≥0) : WithTop ℝ≥0) < Tp ω}.indicator
            (fun _ => ENNReal.ofReal (Real.exp (-q * (tg n j : ℝ)))) ω ∂P := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum fun j => (hindm j).aemeasurable]
      _ ≤ ENNReal.ofReal (β / n) *
            ∫⁻ ω, ENNReal.ofReal (1 + ((n : ℝ) / q + 1) * (1 - Exit.discount q (Tp ω))) ∂P := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun ω => ?_) bot_le
          exact geom_bound hq hn (Tp ω)
      _ = ENNReal.ofReal (β / n) * ENNReal.ofReal (1 + ((n : ℝ) / q + 1) * (1 - Real.exp (-(κ * ε)))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf_nn), hint]
      _ ≤ ENNReal.ofReal (b n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hb]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  have hlim : Tendsto b atTop (𝓝 (β * κ * ε / q)) := by
    have h1 : Tendsto (fun n : ℕ => β * (1 / (n : ℝ)) + β * κ * ε / q + β * κ * ε * (1 / (n : ℝ)))
        atTop (𝓝 (β * 0 + β * κ * ε / q + β * κ * ε * 0)) :=
      ((tendsto_one_div_atTop_nhds_zero_nat.const_mul β).add tendsto_const_nhds).add
        (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
    simp only [mul_zero, zero_add, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [hb]; field_simp; ring
  calc ∫⁻ ω, liminf (fun n => SA X Tp q k ε n ω) atTop ∂P
      ≤ liminf (fun n => ∫⁻ ω, SA X Tp q k ε n ω ∂P) atTop := lintegral_liminf_le hSAm
    _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [eventually_ge_atTop (max N 1)] with n hn
        exact hstep n (le_of_max_le_left hn) (le_of_max_le_right hn)
    _ = ENNReal.ofReal (β * κ * ε / q) := (ENNReal.tendsto_ofReal hlim).liminf_eq

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

lemma pT_lt_iff (y a : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0) :
    pT y a f < (s : WithTop ℝ≥0) ↔ ∃ t : ℝ≥0, 0 < t ∧ y + f t ≤ a ∧ t < s := by
  unfold pT
  simp only [iInf_lt_iff, WithTop.coe_lt_coe, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩

lemma pT_le_coe {y a : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t) (h : y + f t ≤ a) :
    pT y a f ≤ (t : WithTop ℝ≥0) :=
  iInf₂_le t ⟨ht, h⟩

lemma le_of_forall_coe_lt {x y : WithTop ℝ≥0}
    (h : ∀ s : ℝ≥0, y < (s : WithTop ℝ≥0) → x < (s : WithTop ℝ≥0)) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  induction y using WithTop.recTopCoe with
  | top => exact absurd hxy (not_lt.2 le_top)
  | coe y' =>
    induction x using WithTop.recTopCoe with
    | top =>
      have := h (y' + 1) (WithTop.coe_lt_coe.2 (lt_add_one y'))
      exact absurd this (not_lt.2 le_top)
    | coe x' =>
      obtain ⟨s, hs1, hs2⟩ := exists_between (WithTop.coe_lt_coe.1 hxy)
      have := h s (WithTop.coe_lt_coe.2 hs1)
      exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 hs2.le)

lemma shift_ge (f : ℝ≥0 → ℝ) (τ : ℝ≥0) (a : ℝ) :
    pT 0 a f ≤ (τ : WithTop ℝ≥0) + pT (f τ) a (fun u => f (τ + u) - f τ) := by
  refine le_of_forall_coe_lt fun s hs => ?_
  induction hw : pT (f τ) a (fun u => f (τ + u) - f τ) using WithTop.recTopCoe with
  | top => rw [hw] at hs; exact absurd hs (not_lt.2 le_top)
  | coe w =>
    rw [hw, ← WithTop.coe_add, WithTop.coe_lt_coe] at hs
    obtain ⟨r, hr1, hr2⟩ := exists_between hs
    have hwr : w < r - τ := lt_tsub_iff_left.2 hr1
    have : pT (f τ) a (fun u => f (τ + u) - f τ) < ((r - τ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hw]; exact WithTop.coe_lt_coe.2 hwr
    obtain ⟨u, hu0, hu1, hu2⟩ := (pT_lt_iff _ _ _ _).1 this
    refine (pT_lt_iff _ _ _ _).2 ⟨τ + u, add_pos_of_nonneg_of_pos zero_le hu0, ?_, ?_⟩
    · linarith
    · exact lt_trans (lt_tsub_iff_left.1 hu2) hr2

lemma shift_le (f : ℝ≥0 → ℝ) (τ : ℝ≥0) (a : ℝ) (ha : ∀ t : ℝ≥0, 0 < t → t ≤ τ → a < f t) :
    (τ : WithTop ℝ≥0) + pT (f τ) a (fun u => f (τ + u) - f τ) ≤ pT 0 a f := by
  unfold pT
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨ht0, hta⟩ := ht
  have hτt : τ < t := by
    by_contra h; push Not at h
    have := ha t ht0 h; simp only [zero_add] at hta; linarith
  have hu : t = τ + (t - τ) := (add_tsub_cancel_of_le hτt.le).symm
  have hu0 : 0 < t - τ := tsub_pos_of_lt hτt
  calc (τ : WithTop ℝ≥0) + pT (f τ) a (fun u => f (τ + u) - f τ)
      ≤ (τ : WithTop ℝ≥0) + ((t - τ : ℝ≥0) : WithTop ℝ≥0) := by
        refine add_le_add le_rfl (pT_le_coe hu0 ?_)
        simp only [zero_add] at hta
        rw [← hu]; linarith
    _ = (t : WithTop ℝ≥0) := by rw [← WithTop.coe_add, ← hu]

lemma discount_anti {q : ℝ} (hq : 0 ≤ q) {a b : WithTop ℝ≥0} (h : a ≤ b) :
    Exit.discount q b ≤ Exit.discount q a := by
  induction b using WithTop.recTopCoe with
  | top =>
    rw [(rfl : Exit.discount q (⊤ : WithTop ℝ≥0) = 0)]; exact discount_nonneg q a
  | coe b' =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (not_le.2 (WithTop.coe_lt_top _))
    | coe a' =>
      rw [discount_coe, discount_coe]
      refine Real.exp_le_exp.2 ?_
      have : (a' : ℝ) ≤ b' := by exact_mod_cast WithTop.coe_le_coe.1 h
      nlinarith

lemma discount_add (q : ℝ) (τ : ℝ≥0) (w : WithTop ℝ≥0) :
    Exit.discount q ((τ : WithTop ℝ≥0) + w) = Real.exp (-q * τ) * Exit.discount q w := by
  induction w using WithTop.recTopCoe with
  | top =>
    rw [WithTop.add_top]; show (0 : ℝ) = Real.exp (-q * τ) * 0; ring
  | coe w' =>
    rw [← WithTop.coe_add, discount_coe, discount_coe, ← Real.exp_add, NNReal.coe_add]; ring_nf

lemma wexp_coe {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (t : ℝ≥0) (ω : Ω) :
    wexp X q v x (t : WithTop ℝ≥0) ω = Real.exp (-q * (t : ℝ) + v * (x + X t ω)) := rfl

lemma wexp_top {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (ω : Ω) :
    wexp X q v x (⊤ : WithTop ℝ≥0) ω = 0 := rfl

lemma Tminus_shift_level {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (y a : ℝ) (ω : Ω) :
    Exit.Tminus (y - a) X 0 ω = Exit.Tminus y X a ω := by
  have : {t : ℝ≥0 | 0 < t ∧ (y - a) + X t ω ≤ 0} = {t | 0 < t ∧ y + X t ω ≤ a} := by
    ext t; simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  simp only [Exit.Tminus]; rw [this]

lemma Tminus_pos {f : ℝ≥0 → ℝ} (hf : GoodPath f) (hf0 : f 0 = 0) {a : ℝ} (ha : a < 0) :
    0 < pT 0 a f := by
  have hrc := hf.1 0
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ≥0), a < f t := by
    have := hrc.tendsto.eventually_const_lt (show a < f 0 by rw [hf0]; exact ha)
    exact this
  have hN : 𝓝[≥] (0 : ℝ≥0) = 𝓝 0 := by
    rw [show Ici (0 : ℝ≥0) = univ from eq_univ_of_forall fun x => mem_Ici.2 zero_le,
      nhdsWithin_univ]
  rw [hN] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hε' : (0 : ℝ≥0) < ⟨ε / 2, by positivity⟩ := by
    show (0 : ℝ) < ε / 2; positivity
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hε') ?_
  unfold pT
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨ht0, hta⟩ := ht
  refine WithTop.coe_le_coe.2 ?_
  show (ε / 2 : ℝ) ≤ (t : ℝ)
  by_contra hlt; rw [not_le] at hlt
  have hd : dist t 0 < ε := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    have : (t : ℝ) < ε / 2 := hlt
    linarith
  have := hball hd
  simp only [zero_add] at hta; linarith

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma meas_X_stopAt (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => X (Shared.stopAt t (τ ω)) ω) := by
  have hXL := hX.isSNLevy
  set σ : Ω → ℝ≥0 := fun ω => Shared.stopAt t (τ ω) with hσdef
  have hσ : Measurable[𝓕 t] σ := sm_measurable_stopAt 𝓕 τ hτ t
  have hσt : ∀ ω, σ ω ≤ t := fun ω => Canadized.AV2.stopAt_le t (τ ω)
  let g : ℕ → ℝ≥0 → ℝ≥0 := fun n s => min (Canadized.AV2.grid n ⌈s * 2 ^ n⌉₊) t
  have hmeas : ∀ n, Measurable[𝓕 t] (fun ω => X (g n (σ ω)) ω) := by
    intro n
    have hk : Measurable[𝓕 t] (fun ω => ⌈σ ω * 2 ^ n⌉₊) :=
      Nat.measurable_ceil.comp (hσ.mul_const _)
    have hH : ∀ j : ℕ, Measurable[𝓕 t] (fun ω => X (min (Canadized.AV2.grid n j) t) ω) :=
      fun j => (hX.adapted _).mono (𝓕.mono (min_le_right _ _)) le_rfl
    intro S hS
    have : (fun ω => X (g n (σ ω)) ω) ⁻¹' S =
        ⋃ j : ℕ, (fun ω => ⌈σ ω * 2 ^ n⌉₊) ⁻¹' {j} ∩
          (fun ω => X (min (Canadized.AV2.grid n j) t) ω) ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, g]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨j, hj, h⟩; rw [hj]; exact h
    rw [this]
    exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter (hH j hS)
  have hlim : ∀ ω, Tendsto (fun n => X (g n (σ ω)) ω) atTop (𝓝 (X (σ ω) ω)) := by
    intro ω
    have h1 := Canadized.AV2.grid_tendsto (σ ω)
    have h2 : Tendsto (fun n => g n (σ ω)) atTop (𝓝[≥] (σ ω)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h3 : Tendsto (fun n => min (Canadized.AV2.grid n ⌈σ ω * 2 ^ n⌉₊) t) atTop
            (𝓝 (min (σ ω) t)) :=
          (tendsto_nhds_of_tendsto_nhdsWithin h1).min tendsto_const_nhds
        rw [min_eq_left (hσt ω)] at h3
        exact h3
      · exact le_min (Canadized.AV2.grid_ceil_ge n (σ ω)) (hσt ω)
    exact (hXL.right_continuous ω (σ ω)).tendsto.comp h2
  let _ : MeasurableSpace Ω := 𝓕 t
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim)

lemma hAV_B (hX : Shared.IsSNLevyWrt 𝓕 P X) (τ π : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime 𝓕 τ) (hπ : IsStoppingTime 𝓕 π) :
    ∀ S : Set (ℝ≥0 × ℝ), MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] ({ω | τ ω < π ω} ∩
        (fun ω => (finT τ ω, X (finT τ ω) ω)) ⁻¹' S ∩ {ω | finT τ ω ≤ t}) := by
  intro S hS t
  have heq : {ω | τ ω < π ω} ∩
      (fun ω => (finT τ ω, X (finT τ ω) ω)) ⁻¹' S ∩ {ω | finT τ ω ≤ t} =
      ({ω | π ω ≤ τ ω}ᶜ ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) ∩
        (fun ω => (Shared.stopAt t (τ ω), X (Shared.stopAt t (τ ω)) ω)) ⁻¹' S := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, not_le,
      finT]
    cases hτω : τ ω with
    | top =>
      simp only [not_top_lt, false_and, false_iff, not_and]
    | coe r =>
      rw [show WithTop.untopD 0 (r : WithTop ℝ≥0) = r from rfl,
        show Shared.stopAt t (r : WithTop ℝ≥0) = min t r from rfl, WithTop.coe_le_coe]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; rw [min_eq_right h3]; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; rw [min_eq_right h3] at h2; exact ⟨⟨h1, h2⟩, h3⟩
  rw [heq]
  have h1 : MeasurableSet[𝓕 t] ({ω | π ω ≤ τ ω}ᶜ ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) :=
    ((hτ.measurableSet _).1 (IsStoppingTime.measurableSet_stopping_time_le hπ hτ).compl).2 t
  exact h1.inter (((sm_measurable_stopAt 𝓕 τ hτ t).prodMk (meas_X_stopAt 𝓕 P X hX τ hτ t)) hS)

lemma wexp_integrable (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {v x : ℝ}
    (hv : 0 ≤ v) (hx : 0 < x) :
    Integrable (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) P := by
  have hκ := kap_pos 𝓕 P X hX hq
  set v1 := kap P X q / 2 with hv1
  have hv1p : 0 < v1 := by positivity
  have h0 := (S_one_sided 𝓕 P X hX hq le_rfl hκ hx).1
  have h1 := (S_one_sided 𝓕 P X hX hq hv1p.le (by linarith) hx).1
  have heq : (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) = fun ω =>
      wexp X q 0 x (Exit.Tminus x X 0 ω) ω * Real.exp (v * Real.log
        (wexp X q v1 x (Exit.Tminus x X 0 ω) ω / wexp X q 0 x (Exit.Tminus x X 0 ω) ω) / v1) := by
    ext ω
    induction Exit.Tminus x X 0 ω using WithTop.recTopCoe with
    | top => simp only [wexp_top, zero_mul]
    | coe t =>
      simp only [wexp_coe]
      rw [← Real.exp_sub, Real.log_exp, ← Real.exp_add]
      congr 1
      field_simp
      ring
  have hm : AEStronglyMeasurable (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) P := by
    rw [heq]
    exact (h0.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
      (((Real.measurable_log.comp_aemeasurable (h1.aemeasurable.div h0.aemeasurable)).const_mul
        v).div_const v1))).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm (Eventually.of_forall fun ω => ?_)
  cases hT : Exit.Tminus x X 0 ω with
  | top => simp [wexp_top]
  | coe t =>
    rw [wexp_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hle := S_Tminus_le hX.isSNLevy x 0 ω t hT
    have := t.coe_nonneg
    nlinarith

lemma inner_B (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {k ε v y : ℝ} (hv : 0 ≤ v)
    (hy : ε - k < y) :
    ∫⁻ ω', DQ q (ε - k) (y, fun u => X u ω') *
        (EE (ε - k) (-k)).indicator 1 (y, fun u => X u ω') ∂P ≤
      ENNReal.ofReal (Real.exp (v * ε) *
        ∫ ω', wexp X q v (y - (ε - k)) (Exit.Tminus (y - (ε - k)) X 0 ω') ω' ∂P) := by
  have hXL := hX.isSNLevy
  have hint := wexp_integrable 𝓕 P X hX hq hv (show 0 < y - (ε - k) by linarith)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Eventually.of_forall fun ω => mul_nonneg (Real.exp_pos _).le
      (by cases Exit.Tminus (y - (ε - k)) X 0 ω with
          | top => exact le_rfl
          | coe t => exact (Real.exp_pos _).le))]
  refine lintegral_mono fun ω' => ?_
  have hf := goodPath_X hXL ω'
  rw [DQ_eq hf hq.le]
  by_cases hE : (y, fun u => X u ω') ∈ EE (ε - k) (-k)
  · rw [indicator_of_mem hE, Pi.one_apply, mul_one]
    rw [mem_EE_iff hf] at hE
    rw [Tminus_shift_level, Tminus_eq_pT]
    cases hσ : pT y (ε - k) (fun u => X u ω') with
    | top =>
      show ENNReal.ofReal 0 ≤ _
      rw [ENNReal.ofReal_zero]; exact bot_le
    | coe t =>
      rw [discount_coe, wexp_coe]
      have hle : y + X t ω' ≤ ε - k := S_Tminus_le hXL y (ε - k) ω' t hσ
      have ht0 : 0 < t := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
        · rw [← h, hXL.start_zero] at hle; linarith
        · exact h
      have hk : -k < y + X t ω' := by
        by_contra hc; push Not at hc
        have := pT_le_coe (f := fun u => X u ω') ht0 hc
        rw [hσ] at hE; exact absurd hE (not_lt.2 this)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
  · rw [indicator_of_notMem hE, mul_zero]; exact bot_le

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma measurable_X_at (hX : Shared.IsSNLevyWrt 𝓕 P X) (τ : Ω → ℝ≥0) (hτ : Measurable τ) :
    Measurable (fun ω => X (τ ω) ω) := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  let g : ℕ → ℝ≥0 → ℝ≥0 := fun n s => Canadized.AV2.grid n ⌈s * 2 ^ n⌉₊
  have hmeas : ∀ n, Measurable (fun ω => X (g n (τ ω)) ω) := by
    intro n
    have hk : Measurable (fun ω => ⌈τ ω * 2 ^ n⌉₊) := Nat.measurable_ceil.comp (hτ.mul_const _)
    intro S hS
    have : (fun ω => X (g n (τ ω)) ω) ⁻¹' S =
        ⋃ j : ℕ, (fun ω => ⌈τ ω * 2 ^ n⌉₊) ⁻¹' {j} ∩
          (fun ω => X (Canadized.AV2.grid n j) ω) ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, g]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨j, hj, h⟩; rw [hj]; exact h
    rw [this]
    exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter (hXm _ hS)
  have hlim : ∀ ω, Tendsto (fun n => X (g n (τ ω)) ω) atTop (𝓝 (X (τ ω) ω)) := fun ω =>
    (hXL.right_continuous ω (τ ω)).tendsto.comp (Canadized.AV2.grid_tendsto (τ ω))
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim)

noncomputable def FBf (q k ε : ℝ) (z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-q * (z.1.1 : ℝ))) * ((Ioc (ε - k) (ε - k / 2)).indicator 1 z.1.2 *
    (DQ q (ε - k) (z.1.2, z.2) * (EE (ε - k) (-k)).indicator 1 (z.1.2, z.2)))

lemma measurable_FBf (q k ε : ℝ) : Measurable (FBf q k ε) := by
  have h1 : Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) =>
      ENNReal.ofReal (Real.exp (-q * (z.1.1 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst))))
  have hy : Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) => z.1.2) := measurable_snd.comp measurable_fst
  have hyz : Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) => (z.1.2, z.2)) := hy.prodMk measurable_snd
  exact h1.mul (((measurable_const.indicator measurableSet_Ioc).comp hy).mul
    (((measurable_DQ q (ε - k)).comp hyz).mul
      ((measurable_const.indicator (measurableSet_EE (ε - k) (-k))).comp hyz)))

noncomputable def FB (q k ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  {ω | Exit.Tminus 0 X (ε - k / 2) ω < Sup' X ε ω}.indicator
    (fun ω => FBf q k ε ((finT (Exit.Tminus 0 X (ε - k / 2)) ω,
      X (finT (Exit.Tminus 0 X (ε - k / 2)) ω) ω),
      postPath X (finT (Exit.Tminus 0 X (ε - k / 2)) ω) ω)) ω

lemma measurableSet_A (hX : Shared.IsSNLevyWrt 𝓕 P X) (τ π : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime 𝓕 τ) (hπ : IsStoppingTime 𝓕 π) :
    MeasurableSet {ω | τ ω < π ω} := by
  have h := hAV_B 𝓕 P X hX τ π hτ hπ univ MeasurableSet.univ
  have : {ω | τ ω < π ω} = ⋃ n : ℕ, ({ω | τ ω < π ω} ∩
      (fun ω => (finT τ ω, X (finT τ ω) ω)) ⁻¹' univ ∩ {ω | finT τ ω ≤ (n : ℝ≥0)}) := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_univ, and_true, mem_ofPred_eq]
    constructor
    · intro h'; obtain ⟨n, hn⟩ := exists_nat_ge (finT τ ω); exact ⟨n, h', hn⟩
    · rintro ⟨n, h', -⟩; exact h'
  rw [this]
  exact MeasurableSet.iUnion fun n => 𝓕.le _ _ (h n)

lemma inner_FB (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k)
    {v δ : ℝ} (hv : kap P X q < v) (hv0 : 0 < v) (hδ : 0 < δ) (hW0 : 0 < W0 P X q)
    (s : ℝ≥0) (y : ℝ) :
    ∫⁻ ω', FBf q k ε ((s, y), fun u => X u ω') ∂P ≤
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))) * ENNReal.ofReal (Real.exp (v * ε) *
        (WW P X q (k / 2) * (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q))) := by
  have hXm := hX.isSNLevy.measurable
  have hpath : Measurable (fun ω' (u : ℝ≥0) => X u ω') := measurable_pi_lambda _ fun u => hXm u
  have hg : Measurable (fun ω' => (Ioc (ε - k) (ε - k / 2)).indicator (1 : ℝ → ℝ≥0∞) y *
      (DQ q (ε - k) (y, fun u => X u ω') *
        (EE (ε - k) (-k)).indicator 1 (y, fun u => X u ω'))) :=
    measurable_const.mul (((measurable_DQ q (ε - k)).comp (measurable_const.prodMk hpath)).mul
      ((measurable_const.indicator (measurableSet_EE (ε - k) (-k))).comp
        (measurable_const.prodMk hpath)))
  simp only [FBf]
  rw [lintegral_const_mul _ hg]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  by_cases hy : y ∈ Ioc (ε - k) (ε - k / 2)
  · simp_rw [indicator_of_mem hy, Pi.one_apply, one_mul]
    have hB0 : 0 ≤ 1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q := by
      have h1 : 1 / WW P X q δ ≤ 1 / W0 P X q :=
        one_div_le_one_div_of_le hW0 (W0_le 𝓕 P X hX hq hδ)
      have h2 : 0 ≤ Real.exp (-(v * δ)) / W0 P X q := div_nonneg (Real.exp_pos _).le hW0.le
      linarith
    refine (inner_B 𝓕 P X hX hq hv0.le hy.1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hx : 0 < y - (ε - k) := by linarith [hy.1]
    rw [S_one_sided_big 𝓕 P X hX hq hv hx]
    refine (post_factor_le 𝓕 P X hX hq hv hv0 hδ hW0 hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hB0
    exact S_W_mono 𝓕 P X hX hq (by linarith [hy.2])
  · simp_rw [indicator_of_notMem hy, zero_mul, lintegral_zero]; exact bot_le

lemma caseB_lint (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k)
    {v δ : ℝ} (hv : kap P X q < v) (hv0 : 0 < v) (hδ : 0 < δ) (hW0 : 0 < W0 P X q) :
    ∫⁻ ω, FB X q k ε ω ∂P ≤ ENNReal.ofReal (Real.exp (v * ε) *
        (WW P X q (k / 2) * (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q))) *
      ∫⁻ ω in {ω | Exit.Tminus 0 X (ε - k / 2) ω < Sup' X ε ω},
        ENNReal.ofReal (Real.exp (-q * (finT (Exit.Tminus 0 X (ε - k / 2)) ω : ℝ))) ∂P := by
  set T' := Exit.Tminus 0 X (ε - k / 2)
  set Tp := Sup' X ε
  have hT' : IsStoppingTime 𝓕 T' := S_Tminus_isStoppingTime 𝓕 P X hX 0 _
  have hTp : IsStoppingTime 𝓕 Tp := Sup'_isStoppingTime 𝓕 P X hX ε
  have hA := measurableSet_A 𝓕 P X hX T' Tp hT' hTp
  have hτ := measurable_finT 𝓕 T' hT'
  have hV : Measurable (fun ω => (finT T' ω, X (finT T' ω) ω)) :=
    hτ.prodMk (measurable_X_at 𝓕 P X hX _ hτ)
  have hsm := sm_freeze 𝓕 P X hX (finT T') hτ hA hV (hAV_B 𝓕 P X hX T' Tp hT' hTp)
    (measurable_FBf q k ε)
  set K := ENNReal.ofReal (Real.exp (v * ε) *
        (WW P X q (k / 2) * (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q)))
  change ∫⁻ ω, {ω | T' ω < Tp ω}.indicator (fun ω => FBf q k ε ((finT T' ω, X (finT T' ω) ω),
      postPath X (finT T' ω) ω)) ω ∂P ≤ _
  rw [lintegral_indicator hA, hsm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [mul_comm K]
  exact inner_FB 𝓕 P X hX hq hk hv hv0 hδ hW0 _ _

lemma psi_zero : Shared.psi P X 0 = 0 := by
  simp [Shared.psi, cgf_zero']

lemma ZZ0_eq (q y : ℝ) : ZZ P X q 0 y = 1 + q * ∫ t in (0 : ℝ)..y, WW P X q t := by
  simp [ZZ, psi_zero]

lemma ZZ0_mono (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {y1 y2 : ℝ} (h0 : 0 ≤ y1)
    (h12 : y1 ≤ y2) : ZZ P X q 0 y1 ≤ ZZ P X q 0 y2 := by
  rw [ZZ0_eq, ZZ0_eq]
  have := intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) h0 h12
    (Eventually.of_forall fun t => WW_nonneg 𝓕 P X hX hq t)
    ((S_W_mono 𝓕 P X hX hq).intervalIntegrable (μ := volume) (a := 0) (b := y2))
  nlinarith

lemma ZZ0_nonneg (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) {y : ℝ} (h0 : 0 ≤ y) :
    0 ≤ ZZ P X q 0 y := by
  have := ZZ0_mono 𝓕 P X hX hq le_rfl h0
  rw [ZZ0_eq] at this
  simp at this
  linarith

lemma Tprime_bound (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hε : 0 < ε) (hεk : ε ≤ k / 4) :
    ∫⁻ ω in {ω | Exit.Tminus 0 X (ε - k / 2) ω < Sup' X ε ω},
        ENNReal.ofReal (Real.exp (-q * (finT (Exit.Tminus 0 X (ε - k / 2)) ω : ℝ))) ∂P ≤
      ENNReal.ofReal (ZZ P X q 0 (k / 2) *
        (4 * (Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4))) / (k / 2) * ε)) := by
  set T' := Exit.Tminus 0 X (ε - k / 2)
  set Tp := Exit.Tplus 0 X ε
  set σ := Sup' X ε
  have hT' : IsStoppingTime 𝓕 T' := S_Tminus_isStoppingTime 𝓕 P X hX 0 _
  have hσ : IsStoppingTime 𝓕 σ := Sup'_isStoppingTime 𝓕 P X hX ε
  have hA := measurableSet_A 𝓕 P X hX T' σ hT' hσ
  obtain ⟨hI, hE⟩ := S_two_sided_down 𝓕 P X hX hq (v := 0) (a := ε - k / 2) (b := ε) (x := 0)
    le_rfl (kap_pos 𝓕 P X hX hq) (by linarith) hε
  have e1 : (0 : ℝ) - (ε - k / 2) = k / 2 - ε := by ring
  have e2 : ε - (ε - k / 2) = k / 2 := by ring
  rw [e1, e2, zero_mul, Real.exp_zero, one_mul] at hE
  set g : Ω → ℝ := fun ω => if T' ω < Tp ω then wexp X q 0 0 (T' ω) ω else 0
  have hgnn : ∀ ω, 0 ≤ g ω := fun ω => by
    simp only [g]
    split_ifs
    · cases T' ω with
      | top => exact le_rfl
      | coe t => exact (Real.exp_pos _).le
    · exact le_rfl
  have hpt : ∀ ω, {ω | T' ω < Tp ω}.indicator
      (fun ω => ENNReal.ofReal (Real.exp (-q * (finT T' ω : ℝ)))) ω = ENNReal.ofReal (g ω) := by
    intro ω
    simp only [g, indicator, mem_ofPred_eq]
    split_ifs with h
    · cases hT : T' ω with
      | top => rw [hT] at h; exact absurd h (not_lt.2 le_top)
      | coe t =>
        rw [wexp_coe]
        simp only [finT, hT]
        congr 2
        simp only [zero_add, zero_mul, add_zero]
        exact congrArg _ (congrArg _ (congrArg _ rfl))
    · simp
  rw [← lintegral_indicator hA]
  have hae : (fun ω => {ω | T' ω < σ ω}.indicator
      (fun ω => ENNReal.ofReal (Real.exp (-q * (finT T' ω : ℝ)))) ω) =ᵐ[P]
      (fun ω => {ω | T' ω < Tp ω}.indicator
      (fun ω => ENNReal.ofReal (Real.exp (-q * (finT T' ω : ℝ)))) ω) := by
    filter_upwards [Tplus_ae0 𝓕 P X hX hε] with ω hω
    simp only [indicator, mem_ofPred_eq]
    rw [show Tp ω = σ ω from hω]
  rw [lintegral_congr_ae hae]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hgnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  change ∫ ω, g ω ∂P ≤ _
  rw [hE]
  have hb := one_sub_ratio_le 𝓕 P X hX hq (b := k / 2) (by positivity) hε.le (by linarith)
  have hZ1 := ZZ0_mono 𝓕 P X hX hq (y1 := k / 2 - ε) (y2 := k / 2) (by linarith) (by linarith)
  have hZ0 := ZZ0_nonneg 𝓕 P X hX hq (y := k / 2) (by positivity)
  have hW : 0 < WW P X q (k / 2) := S_W_pos 𝓕 P X hX hq (by positivity)
  have hWn : 0 ≤ WW P X q (k / 2 - ε) := WW_nonneg 𝓕 P X hX hq _
  have : WW P X q (k / 2 - ε) * ZZ P X q 0 (k / 2) / WW P X q (k / 2) =
      ZZ P X q 0 (k / 2) * (WW P X q (k / 2 - ε) / WW P X q (k / 2)) := by ring
  rw [this]
  have hmul := mul_le_mul_of_nonneg_left hb hZ0
  nlinarith

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

lemma Tplus_le_coe {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {b : ℝ} {ω : Ω} {t : ℝ≥0} (ht : 0 < t)
    (h : b ≤ X t ω) : Exit.Tplus 0 X b ω ≤ (t : WithTop ℝ≥0) :=
  iInf₂_le t ⟨ht, by simpa using h⟩

lemma Tminus_mono_level {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    Exit.Tminus 0 X b ω ≤ Exit.Tminus 0 X a ω :=
  le_iInf₂ fun t ht => iInf₂_le t ⟨ht.1, ht.2.trans hab⟩

lemma gap_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hXL : Shared.IsSNLevy P X) {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k) (hε : 0 < ε)
    (hεk : ε < k / 2) (ω : Ω) :
    ENNReal.ofReal (gapD X q k ε ω) ≤
      liminf (fun n => SA X (Sup' X ε) q k ε n ω) atTop + FB X q k ε ω := by
  unfold gapD
  split_ifs with hG
  swap
  · rw [ENNReal.ofReal_zero]; exact bot_le
  obtain ⟨hTTp, hTpk⟩ := hG
  set f : ℝ≥0 → ℝ := fun t => X t ω with hfdef
  have hf : GoodPath f := goodPath_X hXL ω
  have hf0 : f 0 = 0 := hXL.start_zero ω
  set T := Exit.Tminus 0 X (ε - k) ω with hTdef
  set T' := Exit.Tminus 0 X (ε - k / 2) ω with hT'def
  set Tp := Exit.Tplus 0 X ε ω with hTpdef
  set Tk := Exit.Tminus 0 X (-k) ω with hTkdef
  have hT'T : T' ≤ T := Tminus_mono_level X (by linarith) ω
  have hT'Tp : T' < Tp := lt_of_le_of_lt hT'T hTTp

  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, T' = (τ : WithTop ℝ≥0) := by
    cases h : T' with
    | top => rw [h] at hT'Tp; exact absurd hT'Tp (not_lt.2 le_top)
    | coe r => exact ⟨r, rfl⟩
  have hτpos : 0 < τ := by
    have := Tminus_pos hf hf0 (a := ε - k / 2) (by linarith)
    rw [← Tminus_eq_pT, ← hT'def, hτ] at this
    exact WithTop.coe_lt_coe.1 this
  have hXτ : X τ ω ≤ ε - k / 2 := by
    have := S_Tminus_le hXL 0 (ε - k / 2) ω τ hτ; linarith
  have hbelow : ∀ t : ℝ≥0, 0 < t → t < τ → ε - k / 2 < X t ω := by
    intro t ht htτ
    by_contra hc; push Not at hc
    have : T' ≤ (t : WithTop ℝ≥0) := pT_le_coe (f := f) ht (by simp [f]; exact hc)
    rw [hτ] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 htτ)
  have hτTp : (τ : WithTop ℝ≥0) < Tp := hτ ▸ hT'Tp
  have hdisc1 : Exit.discount q Tp ≤ Exit.discount q T := discount_anti hq.le hTTp.le
  by_cases hcase : X τ ω ≤ ε - k
  ·
    have hTτ : T ≤ (τ : WithTop ℝ≥0) := pT_le_coe (f := f) hτpos (by simp [f]; exact hcase)
    have hTeq : T = (τ : WithTop ℝ≥0) := le_antisymm hTτ (hτ ▸ hT'T)
    have h1 : -k < X τ ω := by
      by_contra hc; push Not at hc
      have : Tk ≤ (τ : WithTop ℝ≥0) := pT_le_coe (f := f) hτpos (by simp [f]; exact hc)
      rw [← hTeq] at this
      exact absurd (lt_trans hTTp hTpk) (not_lt.2 this)
    have h4 : ∀ t : ℝ≥0, t < τ → X t ω < ε := by
      intro t htτ
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | h0
      · rw [← h0, hXL.start_zero]; exact hε
      · by_contra hc; push Not at hc
        have : Tp ≤ (t : WithTop ℝ≥0) := Tplus_le_coe h0 hc
        exact absurd (lt_of_le_of_lt this (WithTop.coe_lt_coe.2 htτ)) (not_lt.2 hτTp.le)
    have hA := A_pointwise X (Sup' X ε) ω hf hq.le hk hε τ hτpos
      (lt_of_lt_of_le hτTp (Tplus_le_Sup0 hXL.start_zero hε ω)) h1 hcase hbelow h4
    calc ENNReal.ofReal (Exit.discount q Tp) ≤ ENNReal.ofReal (Real.exp (-q * τ)) := by
          refine ENNReal.ofReal_le_ofReal (hdisc1.trans ?_)
          rw [hTeq, discount_coe]
      _ ≤ _ := hA
      _ ≤ _ := le_self_add
  ·
    push Not at hcase
    refine le_add_left ?_
    have hmem : ω ∈ {ω | Exit.Tminus 0 X (ε - k / 2) ω < Sup' X ε ω} :=
      lt_of_lt_of_le hT'Tp (Tplus_le_Sup0 hXL.start_zero hε ω)
    have hfin : finT (Exit.Tminus 0 X (ε - k / 2)) ω = τ := by
      simp only [finT]; rw [← hT'def, hτ]; rfl
    rw [FB, indicator_of_mem hmem, hfin, FBf]
    simp only
    have hband : X τ ω ∈ Ioc (ε - k) (ε - k / 2) := ⟨hcase, hXτ⟩
    rw [indicator_of_mem hband, Pi.one_apply, one_mul]
    have hpost : postPath X τ ω = fun u => f (τ + u) - f τ := rfl
    have hgp : GoodPath (postPath X τ ω) := hpost ▸ goodPath_post hf τ
    rw [DQ_eq hgp hq.le]

    have hle : (τ : WithTop ℝ≥0) + pT (f τ) (ε - k) (fun u => f (τ + u) - f τ) ≤ T := by
      refine shift_le f τ (ε - k) fun t ht htτ => ?_
      rcases eq_or_lt_of_le htτ with h | h
      · rw [h]; exact hcase
      · have := hbelow t ht h; simp only [f]; linarith
    have hge : Tk ≤ (τ : WithTop ℝ≥0) + pT (f τ) (-k) (fun u => f (τ + u) - f τ) :=
      shift_ge f τ (-k)
    have hlt : pT (f τ) (ε - k) (fun u => f (τ + u) - f τ) <
        pT (f τ) (-k) (fun u => f (τ + u) - f τ) := by
      by_contra hc; push Not at hc
      have := add_le_add (le_refl (τ : WithTop ℝ≥0)) hc
      exact absurd (lt_of_le_of_lt hle (lt_trans hTTp hTpk))
        (not_lt.2 (hge.trans this))
    have hEE : (X τ ω, postPath X τ ω) ∈ EE (ε - k) (-k) := by
      rw [mem_EE_iff hgp, hpost]; exact hlt
    rw [indicator_of_mem hEE, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (hdisc1.trans ?_)
    rw [hpost]
    calc Exit.discount q T ≤ Exit.discount q ((τ : WithTop ℝ≥0) +
          pT (f τ) (ε - k) (fun u => f (τ + u) - f τ)) := discount_anti hq.le hle
      _ = _ := discount_add q τ _

end Avram2004.EX.BV



set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.BV

open Avram2004.Markov92562e40

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

lemma gapD_nonneg {q k ε : ℝ} (ω : Ω) : 0 ≤ gapD X q k ε ω := by
  unfold gapD; split_ifs
  · exact discount_nonneg q _
  · exact le_rfl

lemma B_nonneg (hX : Shared.IsSNLevyWrt 𝓕 P X) {q : ℝ} (hq : 0 < q) (hW0 : 0 < W0 P X q)
    {v δ : ℝ} (hδ : 0 < δ) :
    0 ≤ 1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(v * δ)) / W0 P X q := by
  have h1 : 1 / WW P X q δ ≤ 1 / W0 P X q := one_div_le_one_div_of_le hW0 (W0_le 𝓕 P X hX hq hδ)
  have h2 : 0 ≤ Real.exp (-(v * δ)) / W0 P X q := div_nonneg (Real.exp_pos _).le hW0.le
  linarith

lemma Mterm_nonneg (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    0 ≤ 4 * (Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4))) / (k / 2) := by
  have h1 : 0 < WW P X q (k / 2 / 4) := S_W_pos 𝓕 P X hX hq (by positivity)
  have h2 : WW P X q (k / 2 / 4) ≤ WW P X q (k / 2) := S_W_mono 𝓕 P X hX hq (by linarith)
  have := Real.log_le_log h1 h2
  have : 0 ≤ Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4)) := by linarith
  positivity

lemma gap_estimate (hX : Shared.IsSNLevyWrt 𝓕 P X) {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hW0 : 0 < W0 P X q) {β η δ ε : ℝ} {N : ℕ} (hβ : 0 ≤ β)
    (hU : ∀ n ≥ N, ∀ a ∈ Icc (-k - 1) (-(k / 4)),
      n * P.real {ω | X (1 / (n : ℝ≥0)) ω ∈ Icc a (a + η)} ≤ β)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη : 3 * ε ≤ η) (hεk : ε ≤ k / 4)
    (hv : kap P X q < 1 / ε) :
    ∫ ω, gapD X q k ε ω ∂P ≤ β * kap P X q * ε / q +
      Real.exp (1 / ε * ε) * (WW P X q (k / 2) *
        (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(1 / ε * δ)) / W0 P X q)) *
      (ZZ P X q 0 (k / 2) *
        (4 * (Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4))) / (k / 2) * ε)) := by
  have hXL := hX.isSNLevy
  have hκ := kap_pos 𝓕 P X hX hq
  have hTp : IsStoppingTime 𝓕 (Sup' X ε) := Sup'_isStoppingTime 𝓕 P X hX ε
  have hSAm : Measurable (fun ω => liminf (fun n => SA X (Sup' X ε) q k ε n ω) atTop) :=
    Measurable.liminf fun n => Measurable.ennreal_tsum fun j =>
      measurable_termA 𝓕 P X hX hTp q k ε n j
  set x1 := β * kap P X q * ε / q
  set a1 := Real.exp (1 / ε * ε) * (WW P X q (k / 2) *
        (1 / W0 P X q - 1 / WW P X q δ + Real.exp (-(1 / ε * δ)) / W0 P X q))
  set b1 := ZZ P X q 0 (k / 2) *
        (4 * (Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4))) / (k / 2) * ε)
  have hx1 : 0 ≤ x1 := by positivity
  have ha1 : 0 ≤ a1 :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (WW_nonneg 𝓕 P X hX hq _)
      (B_nonneg 𝓕 P X hX hq hW0 hδ))
  have hb1 : 0 ≤ b1 :=
    mul_nonneg (ZZ0_nonneg 𝓕 P X hX hq (by positivity))
      (mul_nonneg (Mterm_nonneg 𝓕 P X hX hq hk) hε.le)
  have hlint : ∫⁻ ω, ENNReal.ofReal (gapD X q k ε ω) ∂P ≤ ENNReal.ofReal (x1 + a1 * b1) := by
    calc ∫⁻ ω, ENNReal.ofReal (gapD X q k ε ω) ∂P
        ≤ ∫⁻ ω, (liminf (fun n => SA X (Sup' X ε) q k ε n ω) atTop + FB X q k ε ω) ∂P :=
          lintegral_mono fun ω => gap_pointwise hXL hq hk hε (by linarith) ω
      _ = ∫⁻ ω, liminf (fun n => SA X (Sup' X ε) q k ε n ω) atTop ∂P +
            ∫⁻ ω, FB X q k ε ω ∂P := lintegral_add_left hSAm _
      _ ≤ ENNReal.ofReal x1 + ENNReal.ofReal a1 * ENNReal.ofReal b1 := by
          refine add_le_add (caseA_bound 𝓕 P X hX hq hk hε hε1 hη hβ hU) ?_
          refine (caseB_lint 𝓕 P X hX hq hk hv (by positivity) hδ hW0).trans ?_
          exact mul_le_mul_of_nonneg_left (Tprime_bound 𝓕 P X hX hq hk hε hεk) bot_le
      _ = ENNReal.ofReal (x1 + a1 * b1) := by
          rw [← ENNReal.ofReal_mul ha1, ← ENNReal.ofReal_add hx1 (mul_nonneg ha1 hb1)]
  by_cases hI : Integrable (fun ω => gapD X q k ε ω) P
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => gapD_nonneg X ω)
      hI.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hx1 (mul_nonneg ha1 hb1)) hlint
  · rw [integral_undef hI]; exact add_nonneg hx1 (mul_nonneg ha1 hb1)

theorem S_gap_BV_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hW0 : ∃ c > 0, ∀ x > 0, c ≤ WW P X q x) :
    Tendsto (fun ε => (∫ ω, gapD X q k ε ω ∂P) / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c0, hc0, hc⟩ := hW0
  have hW0p : 0 < W0 P X q := lt_of_lt_of_le hc0 (le_W0 P X hc)
  have hAC := levyAC_of_W0 𝓕 P X hX hS hq hW0p
  have hκ := kap_pos 𝓕 P X hX hq
  set κ := kap P X q with hκdef
  set W0' := W0 P X q
  set Mt := 4 * (Real.log (WW P X q (k / 2)) - Real.log (WW P X q (k / 2 / 4))) / (k / 2)
  set C := Real.exp 1 * WW P X q (k / 2) * (ZZ P X q 0 (k / 2) * Mt) with hCdef
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.exp_pos _).le (WW_nonneg 𝓕 P X hX hq _))
    (mul_nonneg (ZZ0_nonneg 𝓕 P X hX hq (by positivity)) (Mterm_nonneg 𝓕 P X hX hq hk))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun γ hγ => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_of_lt_of_le ha (div_nonneg (integral_nonneg fun ω => gapD_nonneg X ω) (le_of_lt hε))
  ·
    set β := γ * q / (3 * (κ + 1)) with hβdef
    have hβ : 0 < β := by positivity
    have hβκ : β * κ / q < γ / 3 := by
      rw [hβdef]
      have : γ * q / (3 * (κ + 1)) * κ / q = γ / 3 * (κ / (κ + 1)) := by field_simp
      rw [this]
      have : κ / (κ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      nlinarith
    obtain ⟨η, hη, N, hU⟩ := uniform_small 𝓕 P X hX hAC (a1 := -k - 1) (a2 := -(k / 4))
      (by linarith) hβ

    have hWlim : Tendsto (fun δ => C * (1 / W0' - 1 / WW P X q δ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ => 1 / WW P X q δ) (𝓝[>] 0) (𝓝 (1 / W0')) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_W0 𝓕 P X hX hq) hW0p.ne'
      have := (tendsto_const_nhds (x := 1 / W0')).sub h1 |>.const_mul C
      simpa using this
    obtain ⟨δ, hδC, hδ⟩ := ((hWlim.eventually (gt_mem_nhds (show (0 : ℝ) < γ / 3 by positivity))).and
      self_mem_nhdsWithin).exists
    have hδ0 : 0 < δ := hδ

    have hexp : Tendsto (fun ε : ℝ => C * Real.exp (-(1 / ε * δ)) / W0') (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => 1 / ε * δ) (𝓝[>] 0) atTop := by
        have := tendsto_inv_nhdsGT_zero.atTop_mul_const hδ0
        simpa [one_div] using this
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have := (h2.const_mul C).div_const W0'
      simpa using this
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (min (1 / 2) (η / 3)) (min (k / 4) (1 / (κ + 1))) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hev,
      hexp.eventually (gt_mem_nhds (show (0 : ℝ) < γ / 3 by positivity))] with ε hε hεs hεe
    have hε0 : 0 < ε := hε
    simp only [lt_min_iff] at hεs
    obtain ⟨⟨hε1, hε2⟩, hε3, hε4⟩ := hεs
    have hv : κ < 1 / ε := by
      have : κ + 1 < 1 / ε := by
        rw [lt_one_div (by linarith) hε0]; exact hε4
      linarith
    have hest := gap_estimate 𝓕 P X hX hq hk hW0p hβ.le hU hδ0 hε0 hε1.le (by linarith) hε3.le hv
    rw [one_div_mul_cancel hε0.ne'] at hest
    rw [div_lt_iff₀ hε0]
    have hsplit : β * κ * ε / q + Real.exp 1 * (WW P X q (k / 2) *
        (1 / W0' - 1 / WW P X q δ + Real.exp (-(1 / ε * δ)) / W0')) *
        (ZZ P X q 0 (k / 2) * (Mt * ε)) =
        (β * κ / q + C * (1 / W0' - 1 / WW P X q δ) + C * Real.exp (-(1 / ε * δ)) / W0') * ε := by
      rw [hCdef]; ring
    rw [hsplit] at hest
    have : β * κ / q + C * (1 / W0' - 1 / WW P X q δ) + C * Real.exp (-(1 / ε * δ)) / W0' < γ := by
      linarith
    calc ∫ ω, gapD X q k ε ω ∂P ≤ _ := hest
      _ < γ * ε := mul_lt_mul_of_pos_right this hε0


end Avram2004.EX.BV

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {q k : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hW0 : ∃ c > 0, ∀ x > 0, c ≤ WW P X q x) :
    Tendsto (fun ε => (∫ ω, gapD X q k ε ω ∂P) / ε) (𝓝[>] 0) (𝓝 0) :=
  @Avram2004.EX.BV.S_gap_BV_pf Ω m 𝓕 P _ X hX hS q k hq hk hW0
