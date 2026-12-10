-- Prove2me | solution 1 for Chemla2026.cont_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T22:59:07.724102+00:00
-- url     : https://prove2.me/submissions/9c899827-fb64-4af1-bb2b-1bfe96b72bd4

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib


open MeasureTheory

namespace Chemla2026

section wp

theorem cub_le_sup {N : ℕ} (b : Fin N → ℝ) (j : Fin N) : b j ≤ ⨆ k, b k :=
  le_ciSup (Finite.bddAbove_range b) j

theorem cub_wp_nonneg {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : 0 ≤ contWinProb b i := by
  unfold contWinProb; split_ifs <;> positivity

theorem cub_wp_sum {n : ℕ} (b : Fin (n + 2) → ℝ) : ∑ i, contWinProb b i = 1 := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := b)
  have hpos : 0 < ((Finset.univ.filter fun j => b j = ⨆ k, b k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  unfold contWinProb
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem cub_wp_le_one {n : ℕ} (b : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : contWinProb b i ≤ 1 := by
  rw [← cub_wp_sum b]
  exact Finset.single_le_sum (fun j _ => cub_wp_nonneg b j) (Finset.mem_univ i)

theorem cub_wp_pair {n : ℕ} (b : Fin (n + 2) → ℝ) : contWinProb b 0 + contWinProb b 1 ≤ 1 := by
  rw [← cub_wp_sum b]
  have h01 : ({0, 1} : Finset (Fin (n + 2))) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg h01 (fun j _ _ => cub_wp_nonneg b j)
  rwa [Finset.sum_pair (by simp)] at this

theorem cub_wp_top {N : ℕ} (b : Fin N → ℝ) (i : Fin N) (h : contWinProb b i ≠ 0) :
    b i = ⨆ k, b k := by
  unfold contWinProb at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-- Raising bidder `i` strictly above every bid makes it the sole winner. -/
theorem cub_wp_update_gt {N : ℕ} (b : Fin N → ℝ) (i : Fin N) (r : ℝ) (hr : (⨆ k, b k) < r) :
    contWinProb (Function.update b i r) i = 1 := by
  have : Nonempty (Fin N) := ⟨i⟩
  have hsup : (⨆ k, Function.update b i r k) = r := by
    apply le_antisymm
    · apply ciSup_le
      intro k
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact ((cub_le_sup b k).trans hr.le)
    · have := cub_le_sup (Function.update b i r) i
      simpa using this
  have hfil : (Finset.univ.filter fun j => Function.update b i r j = ⨆ k, Function.update b i r k)
      = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsup]
    constructor
    · intro hj
      by_contra hji
      rw [Function.update_of_ne hji] at hj
      have := cub_le_sup b j
      linarith
    · intro hj; subst hj; simp
  unfold contWinProb
  rw [hfil, hsup]
  simp

end wp

section gain

/-- The pointwise gain of bidder `i` from the floor `r`. -/
noncomputable def cubG {N : ℕ} (v : Fin N → ℝ) (r : ℝ) (i : Fin N) (b : Fin N → ℝ) : ℝ :=
  contPayoff v (Function.update b i (max (b i) r)) i - contPayoff v b i

theorem cub_gain_nonneg {n : ℕ} (v : Fin (n + 2) → ℝ) (r : ℝ) (i : Fin (n + 2)) (b : Fin (n + 2) → ℝ)
    (hvi : r ≤ v i) (hr : r ≤ ⨆ k, b k) : 0 ≤ cubG v r i b := by
  unfold cubG
  rcases le_total r (b i) with h | h
  · rw [max_eq_left h, Function.update_eq_self]; simp
  · rw [max_eq_right h]
    rcases eq_or_lt_of_le h with h' | h'
    · rw [← h', Function.update_eq_self]; simp
    have hz : contWinProb b i = 0 := by
      by_contra hne
      have := cub_wp_top b i hne
      linarith
    unfold contPayoff
    rw [hz, Function.update_self]
    have := cub_wp_nonneg (Function.update b i r) i
    nlinarith

theorem cub_gain_gt {n : ℕ} (v : Fin (n + 2) → ℝ) (r : ℝ) (i : Fin (n + 2)) (b : Fin (n + 2) → ℝ)
    (hr : (⨆ k, b k) < r) : cubG v r i b = (v i - r) - (v i - b i) * contWinProb b i := by
  have hbi : b i < r := lt_of_le_of_lt (cub_le_sup b i) hr
  unfold cubG contPayoff
  rw [max_eq_right hbi.le, cub_wp_update_gt b i r hr, Function.update_self]
  ring

theorem cub_gain_pair {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (r : ℝ) (b : Fin (n + 2) → ℝ)
    (hrM : r ≤ v 1) :
    (if (⨆ k, b k) < r then v 1 + (⨆ k, b k) - 2 * r else 0) ≤ cubG v r 0 b + cubG v r 1 b := by
  have hv01 : v 1 ≤ v 0 := hv (Fin.zero_le _)
  split_ifs with hH
  · rw [cub_gain_gt v r 0 b hH, cub_gain_gt v r 1 b hH]
    set H := ⨆ k, b k
    have k0 := cub_wp_nonneg b 0
    have k1 := cub_wp_nonneg b 1
    have kp := cub_wp_pair b
    have e0 : (b 0 - H) * contWinProb b 0 = 0 := by
      by_cases h : contWinProb b 0 = 0
      · rw [h, mul_zero]
      · rw [cub_wp_top b 0 h, sub_self, zero_mul]
    have e1 : (b 1 - H) * contWinProb b 1 = 0 := by
      by_cases h : contWinProb b 1 = 0
      · rw [h, mul_zero]
      · rw [cub_wp_top b 1 h, sub_self, zero_mul]
    have hk0 : contWinProb b 0 ≤ 1 := by linarith
    have hk1 : contWinProb b 1 ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hv01) (sub_nonneg.mpr hk0),
      mul_nonneg (sub_nonneg.mpr (le_refl (v 1))) (sub_nonneg.mpr hk1),
      mul_nonneg (sub_nonneg.mpr kp) (sub_nonneg.mpr (show H ≤ v 1 by linarith))]
  · replace hH := not_lt.mp hH
    have := cub_gain_nonneg v r 0 b (by linarith) hH
    have := cub_gain_nonneg v r 1 b hrM hH
    linarith

end gain

section meas

theorem cub_meas_sup {N : ℕ} : Measurable (fun b : Fin N → ℝ => ⨆ k, b k) :=
  Measurable.iSup (fun k => measurable_pi_apply k)

theorem cub_meas_wp {N : ℕ} (i : Fin N) : Measurable (fun b : Fin N → ℝ => contWinProb b i) := by
  have hs : ∀ j, MeasurableSet {b : Fin N → ℝ | b j = ⨆ k, b k} :=
    fun j => measurableSet_eq_fun (measurable_pi_apply j) cub_meas_sup
  unfold contWinProb
  refine Measurable.ite (hs i) ?_ measurable_const
  simp_rw [Finset.natCast_card_filter]
  exact measurable_const.div
    (Finset.measurable_sum _ (fun j _ => Measurable.ite (hs j) measurable_const measurable_const))

theorem cub_meas_upd {N : ℕ} (i : Fin N) (r : ℝ) :
    Measurable (fun b : Fin N → ℝ => Function.update b i (max (b i) r)) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  by_cases h : j = i
  · subst h; simp only [Function.update_self]
    exact (measurable_pi_apply j).max measurable_const
  · simp only [Function.update_of_ne h]; exact measurable_pi_apply j

theorem cub_meas_pay {N : ℕ} (v : Fin N → ℝ) (i : Fin N) {c : (Fin N → ℝ) → (Fin N → ℝ)}
    (hc : Measurable c) : Measurable (fun b => contPayoff v (c b) i) := by
  unfold contPayoff
  exact (measurable_const.sub ((measurable_pi_apply i).comp hc)).mul ((cub_meas_wp i).comp hc)

theorem cub_meas_gain {N : ℕ} (v : Fin N → ℝ) (r : ℝ) (i : Fin N) : Measurable (cubG v r i) := by
  unfold cubG
  exact (cub_meas_pay v i (cub_meas_upd i r)).sub (cub_meas_pay v i measurable_id)

end meas

section bounds

theorem cub_sup_box {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (b : Fin (n + 2) → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc 0 (v i)) : 0 ≤ ⨆ k, b k ∧ (⨆ k, b k) ≤ v 0 :=
  ⟨(hb 0).1.trans (cub_le_sup b 0),
    ciSup_le (fun k => (hb k).2.trans (hv (Fin.zero_le k)))⟩

theorem cub_pay_abs {n : ℕ} (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (c : Fin (n + 2) → ℝ)
    (hc : c i ∈ Set.Icc 0 (v i)) : |contPayoff v c i| ≤ v i := by
  unfold contPayoff
  have k0 := cub_wp_nonneg c i
  have k1 := cub_wp_le_one c i
  rw [abs_le]; constructor <;> nlinarith [hc.1, hc.2]

theorem cub_gain_abs {n : ℕ} (v : Fin (n + 2) → ℝ) (r : ℝ) (i : Fin (n + 2)) (b : Fin (n + 2) → ℝ)
    (hb : b i ∈ Set.Icc 0 (v i)) (hri : r ≤ v i) : |cubG v r i b| ≤ 2 * v i := by
  unfold cubG
  have h1 := cub_pay_abs v i b hb
  have h2 := cub_pay_abs v i (Function.update b i (max (b i) r)) (by
    rw [Function.update_self]; exact ⟨le_max_of_le_left hb.1, max_le hb.2 hri⟩)
  calc |_ - _| ≤ |contPayoff v (Function.update b i (max (b i) r)) i| + |contPayoff v b i| :=
        abs_sub _ _
    _ ≤ 2 * v i := by linarith

theorem cub_phi_step (H M r r' : ℝ) (hrr : r ≤ r') (hM : r' ≤ M) :
    max (r' - H) 0 * (M - r') - max (r - H) 0 * (M - r) ≤
      (if H < r' then M + H - 2 * r' else 0) * (r' - r) + (r' - r) ^ 2 := by
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    rcases le_total H r with h2 | h2
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr h2),
        mul_nonneg (sub_nonneg.mpr hrr) (sub_nonneg.mpr h2)]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith

end bounds

section integrals

theorem cub_int {n : ℕ} (v : Fin (n + 2) → ℝ) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) {f : (Fin (n + 2) → ℝ) → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ b : Fin (n + 2) → ℝ, (∀ i, b i ∈ Set.Icc 0 (v i)) → |f b| ≤ C) : Integrable f μ := by
  have := hμ.1
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hμ.2] with b hb
  rw [Real.norm_eq_abs]; exact hC b hb

theorem cub_e_ge {n : ℕ} (v : Fin (n + 2) → ℝ) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) (i : Fin (n + 2)) (M : ℝ) (hMi : M ≤ v i) (r : ℝ) (hr : r ∈ Set.Icc 0 M) :
    ∫ b, cubG v r i b ∂μ ≤ contFloorGap v μ i M := by
  have := hμ.1
  have hbd : BddAbove (Set.range fun r : Set.Icc (0 : ℝ) M =>
      ∫ b, (contPayoff v (Function.update b i (max (b i) r.1)) i - contPayoff v b i) ∂μ) := by
    refine ⟨2 * v i, ?_⟩
    rintro _ ⟨r, rfl⟩
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 2 * v i)
      (f := fun b => cubG v r.1 i b) (by
        filter_upwards [hμ.2] with b hb
        rw [Real.norm_eq_abs]
        exact cub_gain_abs v r.1 i b (hb i) (r.2.2.trans hMi))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  exact le_ciSup hbd ⟨r, hr⟩

theorem cub_e_nonneg {n : ℕ} (v : Fin (n + 2) → ℝ) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) (i : Fin (n + 2)) (M : ℝ) (hM0 : 0 ≤ M) (hMi : M ≤ v i) :
    0 ≤ contFloorGap v μ i M := by
  have h := cub_e_ge v μ hμ i M hMi 0 ⟨le_rfl, hM0⟩
  have h0 : ∫ b, cubG v 0 i b ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hμ.2] with b hb
    unfold cubG
    rw [max_eq_left (hb i).1, Function.update_eq_self, sub_self]; rfl
  linarith

/-- The floor test function `G(r) = E[(M + H - 2r) 1{H < r}]`. -/
noncomputable def cubGG {n : ℕ} (v : Fin (n + 2) → ℝ) (μ : Measure (Fin (n + 2) → ℝ)) (r : ℝ) : ℝ :=
  ∫ b, (if (⨆ k, b k) < r then v 1 + (⨆ k, b k) - 2 * r else 0) ∂μ

theorem cub_meas_GG {n : ℕ} (v : Fin (n + 2) → ℝ) (r : ℝ) :
    Measurable (fun b : Fin (n + 2) → ℝ =>
      if (⨆ k, b k) < r then v 1 + (⨆ k, b k) - 2 * r else 0) :=
  Measurable.ite (measurableSet_lt cub_meas_sup measurable_const)
    ((measurable_const.add cub_meas_sup).sub measurable_const) measurable_const

theorem cub_int_GG {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) (r : ℝ) (hr : r ∈ Set.Icc 0 (v 1)) :
    Integrable (fun b : Fin (n + 2) → ℝ =>
      if (⨆ k, b k) < r then v 1 + (⨆ k, b k) - 2 * r else 0) μ := by
  refine cub_int v μ hμ (cub_meas_GG v r) (3 * v 1 + v 0) (fun b hb => ?_)
  have hH := cub_sup_box v hv b hb
  have hv01 : v 1 ≤ v 0 := hv (Fin.zero_le _)
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [hr.1, hr.2]

theorem cub_GG_le {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) (r : ℝ) (hr : r ∈ Set.Icc 0 (v 1)) :
    cubGG v μ r ≤ contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1) := by
  have hv01 : v 1 ≤ v 0 := hv (Fin.zero_le _)
  have hint : ∀ i : Fin (n + 2), v 1 ≤ v i → Integrable (cubG v r i) μ := fun i hi =>
    cub_int v μ hμ (cub_meas_gain v r i) (2 * v i)
      (fun b hb => cub_gain_abs v r i b (hb i) (hr.2.trans hi))
  have i0 := hint 0 hv01
  have i1 := hint 1 le_rfl
  calc cubGG v μ r ≤ ∫ b, (cubG v r 0 b + cubG v r 1 b) ∂μ :=
        integral_mono (cub_int_GG v hv μ hμ r hr) (i0.add i1)
          (fun b => cub_gain_pair v hv r b hr.2)
    _ = ∫ b, cubG v r 0 b ∂μ + ∫ b, cubG v r 1 b ∂μ := integral_add i0 i1
    _ ≤ _ := add_le_add (cub_e_ge v μ hμ 0 (v 1) hv01 r hr) (cub_e_ge v μ hμ 1 (v 1) le_rfl r hr)

end integrals

section potential

/-- The potential `Φ(r) = E[(r - H)_+ (M - r)]`. -/
noncomputable def cubPhi {n : ℕ} (v : Fin (n + 2) → ℝ) (μ : Measure (Fin (n + 2) → ℝ)) (r : ℝ) : ℝ :=
  ∫ b, max (r - ⨆ k, b k) 0 * (v 1 - r) ∂μ

theorem cub_int_phi {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) (r : ℝ) (hr : r ∈ Set.Icc 0 (v 1)) :
    Integrable (fun b : Fin (n + 2) → ℝ => max (r - ⨆ k, b k) 0 * (v 1 - r)) μ := by
  refine cub_int v μ hμ (((measurable_const.sub cub_meas_sup).max measurable_const).mul
    measurable_const) (v 1 * v 1) (fun b hb => ?_)
  have hH := cub_sup_box v hv b hb
  have h1 : max (r - ⨆ k, b k) 0 ≤ v 1 := max_le (by linarith [hr.2]) (hr.1.trans hr.2)
  have h2 : 0 ≤ max (r - ⨆ k, b k) 0 := le_max_right _ _
  have h3 : 0 ≤ v 1 - r := by linarith [hr.2]
  have h4 : v 1 - r ≤ v 1 := by linarith [hr.1]
  rw [abs_of_nonneg (mul_nonneg h2 h3)]
  exact mul_le_mul h1 h4 h3 (hr.1.trans hr.2)

theorem cub_phi_zero {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (μ : Measure (Fin (n + 2) → ℝ))
    (hμ : IsContDist v μ) : cubPhi v μ 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hμ.2] with b hb
  have hH := cub_sup_box v hv b hb
  rw [max_eq_right (by linarith)]; simp

theorem cub_phi_step_int {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v)
    (μ : Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) (E r r' : ℝ) (h0 : 0 ≤ r)
    (hrr : r ≤ r') (hM : r' ≤ v 1) (hE : cubGG v μ r' ≤ E) :
    cubPhi v μ r' - cubPhi v μ r ≤ E * (r' - r) + (r' - r) ^ 2 := by
  have := hμ.1
  have ir := cub_int_phi v hv μ hμ r ⟨h0, hrr.trans hM⟩
  have ir' := cub_int_phi v hv μ hμ r' ⟨h0.trans hrr, hM⟩
  have ig := cub_int_GG v hv μ hμ r' ⟨h0.trans hrr, hM⟩
  have igm := ig.mul_const (r' - r)
  unfold cubPhi
  rw [← integral_sub ir' ir]
  calc _ ≤ ∫ b, ((if (⨆ k, b k) < r' then v 1 + (⨆ k, b k) - 2 * r' else 0) * (r' - r) +
        (r' - r) ^ 2) ∂μ :=
        integral_mono (ir'.sub ir) (igm.add (integrable_const _))
          (fun b => cub_phi_step _ _ r r' hrr hM)
    _ = cubGG v μ r' * (r' - r) + (r' - r) ^ 2 := by
        rw [integral_add igm (integrable_const _), integral_mul_const, integral_const, probReal_univ,
          one_smul]; rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hrr)]

theorem cub_phi_tele {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v)
    (μ : Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) (E α : ℝ)
    (hE : ∀ r ∈ Set.Icc 0 (v 1), cubGG v μ r ≤ E) (hα : α ∈ Set.Icc 0 (v 1)) (K : ℕ) (hK : 0 < K) :
    cubPhi v μ α ≤ E * α + α ^ 2 / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set t : ℕ → ℝ := fun k => α * k / K with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => div_nonneg (mul_nonneg hα.1 (Nat.cast_nonneg k)) hKr.le
  have htK : ∀ k, k ≤ K → t k ≤ v 1 := fun k hk => by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    calc t k = α * (k / K) := by rw [ht]; ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left ((div_le_one hKr).mpr this) hα.1
      _ ≤ v 1 := by linarith [hα.2]
  have hstep : ∀ k ∈ Finset.range K, cubPhi v μ (t (k + 1)) - cubPhi v μ (t k) ≤
      E * (α / K) + (α / K) ^ 2 := by
    intro k hk
    have hk' : k + 1 ≤ K := Finset.mem_range.mp hk
    have hd : t (k + 1) - t k = α / K := by rw [ht]; push_cast; ring
    have hle : t k ≤ t (k + 1) := by linarith [div_nonneg hα.1 hKr.le]
    have := cub_phi_step_int v hv μ hμ E (t k) (t (k + 1)) (ht0 k) hle (htK _ hk')
      (hE _ ⟨ht0 _, htK _ hk'⟩)
    rwa [hd] at this
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k => cubPhi v μ (t k)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have e0 : t 0 = 0 := by rw [ht]; simp
  have eK : t K = α := by rw [ht]; field_simp
  rw [e0, eK, cub_phi_zero v hv μ hμ] at hsum
  have : (K : ℝ) * (E * (α / K) + (α / K) ^ 2) = E * α + α ^ 2 / K := by field_simp
  linarith

theorem cub_phi_le {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v)
    (μ : Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) (E α : ℝ)
    (hE : ∀ r ∈ Set.Icc 0 (v 1), cubGG v μ r ≤ E) (hα : α ∈ Set.Icc 0 (v 1)) :
    cubPhi v μ α ≤ E * α := by
  by_contra hc
  push Not at hc
  obtain ⟨K, hK⟩ := exists_nat_gt (α ^ 2 / (cubPhi v μ α - E * α))
  have hpos : 0 < cubPhi v μ α - E * α := by linarith
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hpos.le) hK
  have h := cub_phi_tele v hv μ hμ E α hE hα K (by exact_mod_cast hK0)
  have : α ^ 2 / K < cubPhi v μ α - E * α := by
    rw [div_lt_iff₀ hK0]; rw [div_lt_iff₀ hpos] at hK; linarith
  linarith

theorem cub_phi_ge {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v)
    (μ : Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) (α : ℝ) (hα : α ∈ Set.Icc 0 (v 1)) :
    (v 1 - α) * (α - v 1 + contShortfall μ (v 1)) ≤ cubPhi v μ α := by
  have := hμ.1
  have iD : Integrable (fun b : Fin (n + 2) → ℝ => max (v 1 - ⨆ k, b k) 0) μ := by
    refine cub_int v μ hμ ((measurable_const.sub cub_meas_sup).max measurable_const) (v 1)
      (fun b hb => ?_)
    have hH := cub_sup_box v hv b hb
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (hα.1.trans hα.2)
  have iL := ((integrable_const (α - v 1)).add iD).const_mul (v 1 - α)
  have h1 : (v 1 - α) * (α - v 1 + contShortfall μ (v 1)) =
      ∫ b, (v 1 - α) * ((α - v 1) + max (v 1 - ⨆ k, b k) 0) ∂μ := by
    rw [integral_const_mul, integral_add (integrable_const _) iD, integral_const, probReal_univ,
      one_smul]; rfl
  rw [h1]
  unfold cubPhi
  refine integral_mono iL (cub_int_phi v hv μ hμ α hα) (fun b => ?_)
  have hs : 0 ≤ v 1 - α := by linarith [hα.2]
  show (v 1 - α) * ((α - v 1) + max (v 1 - ⨆ k, b k) 0) ≤ max (α - ⨆ k, b k) 0 * (v 1 - α)
  rw [mul_comm (max (α - ⨆ k, b k) 0)]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rcases le_total (⨆ k, b k) (v 1) with h | h
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ v 1 - ⨆ k, b k)]
    linarith [le_max_left (α - ⨆ k, b k) 0]
  · rw [max_eq_right (by linarith : v 1 - ⨆ k, b k ≤ 0)]
    linarith [le_max_right (α - ⨆ k, b k) 0, hα.2]

end potential

section final

theorem cub_hM_of_le {M u : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) :
    hM M u = 2 * Real.sqrt (M * u) - u := by
  unfold hM
  have hsq : Real.sqrt u ≤ Real.sqrt M := Real.sqrt_le_sqrt huM
  rw [max_eq_left (by linarith), Real.sqrt_mul (hu.trans huM)]
  have h1 := Real.sq_sqrt (hu.trans huM)
  have h2 := Real.sq_sqrt hu
  nlinarith

theorem cub_hM_of_ge {M u : ℝ} (huM : M ≤ u) : hM M u = M := by
  unfold hM
  rw [max_eq_right (by linarith [Real.sqrt_le_sqrt huM])]; ring

theorem cub_hM_le_two_sqrt {M u : ℝ} (hM0 : 0 ≤ M) (hu : 0 ≤ u) :
    hM M u ≤ 2 * Real.sqrt (M * u) := by
  rcases le_total u M with h | h
  · rw [cub_hM_of_le hu h]; linarith
  · rw [cub_hM_of_ge h]
    have h1 : Real.sqrt (M * M) ≤ Real.sqrt (M * u) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_mul_self hM0] at h1
    linarith

theorem cub_alg (M D E : ℝ) (hM0 : 0 < M) (hDM : D ≤ M) (hE : 0 ≤ E)
    (h : ∀ α ∈ Set.Icc 0 M, (M - α) * (α - M + D) ≤ E * α) : D ≤ hM M E := by
  rcases le_total M E with hME | hEM
  · rw [cub_hM_of_ge hME]; exact hDM
  · rw [cub_hM_of_le hE hEM]
    have hME0 : 0 ≤ M * E := mul_nonneg hM0.le hE
    have hss := Real.sq_sqrt hME0
    have hs0 := Real.sqrt_nonneg (M * E)
    have hsM : Real.sqrt (M * E) ≤ M := by
      have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEM hM0.le)
      rwa [Real.sqrt_mul_self hM0.le] at this
    rcases eq_or_lt_of_le hs0 with hs | hs
    · rw [← hs] at hss ⊢
      have hE0 : E = 0 := by
        rcases mul_eq_zero.mp (by nlinarith : M * E = 0) with h1 | h1
        · linarith
        · exact h1
      subst hE0
      by_contra hc
      push Not at hc
      have := h (M - D / 2) ⟨by linarith, by linarith⟩
      nlinarith
    · have := h (M - Real.sqrt (M * E)) ⟨by linarith, by linarith⟩
      have hmul : Real.sqrt (M * E) * D ≤ Real.sqrt (M * E) * (2 * Real.sqrt (M * E) - E) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hs

theorem cub_main {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (hv1 : 0 < v 1)
    (μ : Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) :
    contShortfall μ (v 1) ≤
        hM (v 1) (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1)) ∧
      hM (v 1) (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1)) ≤
        2 * Real.sqrt (v 1 * (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1))) := by
  have := hμ.1
  have hv01 : v 1 ≤ v 0 := hv (Fin.zero_le _)
  set E := contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1) with hEdef
  have hE0 : 0 ≤ E := add_nonneg (cub_e_nonneg v μ hμ 0 (v 1) hv1.le hv01)
    (cub_e_nonneg v μ hμ 1 (v 1) hv1.le le_rfl)
  have hG : ∀ r ∈ Set.Icc 0 (v 1), cubGG v μ r ≤ E := fun r hr => cub_GG_le v hv μ hμ r hr
  have hDM : contShortfall μ (v 1) ≤ v 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := v 1)
      (f := fun b : Fin (n + 2) → ℝ => max (v 1 - ⨆ k, b k) 0) (by
        filter_upwards [hμ.2] with b hb
        have hH := cub_sup_box v hv b hb
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) hv1.le)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨cub_alg (v 1) _ E hv1 hDM hE0 (fun α hα => ?_), cub_hM_le_two_sqrt hv1.le hE0⟩
  exact (cub_phi_ge v hv μ hμ α hα).trans (cub_phi_le v hv μ hμ E α hG hα)

end final

end Chemla2026

theorem solution {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (hv1 : 0 < v 1)
    (μ : MeasureTheory.Measure (Fin (n + 2) → ℝ)) (hμ : Chemla2026.IsContDist v μ) :
    Chemla2026.contShortfall μ (v 1) ≤
        Chemla2026.hM (v 1) (Chemla2026.contFloorGap v μ 0 (v 1) +
          Chemla2026.contFloorGap v μ 1 (v 1)) ∧
      Chemla2026.hM (v 1) (Chemla2026.contFloorGap v μ 0 (v 1) +
          Chemla2026.contFloorGap v μ 1 (v 1)) ≤
        2 * Real.sqrt (v 1 * (Chemla2026.contFloorGap v μ 0 (v 1) +
          Chemla2026.contFloorGap v μ 1 (v 1))) :=
  Chemla2026.cub_main v hv hv1 μ hμ
