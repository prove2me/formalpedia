-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.correlation_extension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:15:51.162164+00:00
-- url     : https://prove2.me/submissions/e76ff6cc-b7eb-4f0e-b208-27ab7759865e

import Definitions.hex_b6.hex_27.Def_DetTerminalEmbedding1373_Real_solver

set_option autoImplicit false
open scoped ENNReal

namespace DetTerminalEmbedding1373.Real

private lemma direction_norm_eq_one {d : ℕ} {v : E d} (hv : v ≠ 0) :
    ‖direction v‖ = 1 := by
  unfold direction
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma linear_prod_decomp {m : ℕ} (f : StrongDual ℝ (E m × ℝ)) :
    ∃ (w : E m) (c : ℝ), ∀ (y : E m) (r : ℝ), f (y, r) = inner ℝ w y + c * r := by
  let w : E m := WithLp.toLp 2 fun j => f (EuclideanSpace.single j 1, 0)
  let c : ℝ := f (0, 1)
  refine ⟨w, c, fun y r => ?_⟩
  have hy_decomp : (y, r) = (∑ j : Fin m, (y j) • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))) +
      r • ((0 : E m), (1 : ℝ)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      ext j
      simp [Pi.single_apply]
    · rw [Prod.snd_add, Prod.snd_sum]; simp
  conv_lhs => rw [hy_decomp]
  rw [map_add, map_sum, map_smul, smul_eq_mul]
  have hinner : inner ℝ w y = ∑ j : Fin m, y j * f (EuclideanSpace.single j 1, 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, w]
  rw [hinner]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  · dsimp only [c]; ring

end DetTerminalEmbedding1373.Real

theorem solution {N d m : ℕ} (x : Fin N → DetTerminalEmbedding1373.Real.E d)
    (_hx : ∀ i, x i ≠ 0) (A : DetTerminalEmbedding1373.Real.E d →ₗ[ℝ] DetTerminalEmbedding1373.Real.E m)
    (η : ℝ)
    (hA : DetTerminalEmbedding1373.Real.ConvexHullDistortion A
      (DetTerminalEmbedding1373.Real.signedDirections x) η)
    (u : DetTerminalEmbedding1373.Real.E d) :
    ∃ u' : DetTerminalEmbedding1373.Real.E m, ‖u'‖ ≤ ‖u‖ ∧
      ∀ i, |inner ℝ u' (A (DetTerminalEmbedding1373.Real.direction (x i))) -
            inner ℝ u (DetTerminalEmbedding1373.Real.direction (x i))| ≤ η * ‖u‖ := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let S : Set (DetTerminalEmbedding1373.Real.E d) := DetTerminalEmbedding1373.Real.signedDirections x
  let s : Set (DetTerminalEmbedding1373.Real.E m × ℝ) := {p | ‖u‖ * ‖p.1‖ < p.2}
  let t : Set (DetTerminalEmbedding1373.Real.E m × ℝ) :=
    {p | ∃ z ∈ convexHull ℝ S, p = (A z, inner ℝ u z - η * ‖u‖)}
  have hs_conv : Convex ℝ s := by
    rintro ⟨y1, r1⟩ h1 ⟨y2, r2⟩ h2 a b ha hb hab
    change ‖u‖ * ‖y1‖ < r1 at h1
    change ‖u‖ * ‖y2‖ < r2 at h2
    change ‖u‖ * ‖a • y1 + b • y2‖ < a * r1 + b * r2
    have htri : ‖a • y1 + b • y2‖ ≤ a * ‖y1‖ + b * ‖y2‖ := by
      calc ‖a • y1 + b • y2‖
          ≤ ‖a • y1‖ + ‖b • y2‖ := norm_add_le _ _
        _ = a * ‖y1‖ + b * ‖y2‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hmul : ‖u‖ * ‖a • y1 + b • y2‖ ≤ a * (‖u‖ * ‖y1‖) + b * (‖u‖ * ‖y2‖) := by
      calc ‖u‖ * ‖a • y1 + b • y2‖
          ≤ ‖u‖ * (a * ‖y1‖ + b * ‖y2‖) := mul_le_mul_of_nonneg_left htri (norm_nonneg u)
        _ = a * (‖u‖ * ‖y1‖) + b * (‖u‖ * ‖y2‖) := by ring
    have hlt : a * (‖u‖ * ‖y1‖) + b * (‖u‖ * ‖y2‖) < a * r1 + b * r2 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1' : a * (‖u‖ * ‖y1‖) < a * r1 := mul_lt_mul_of_pos_left h1 ha_pos
        have h2' : b * (‖u‖ * ‖y2‖) ≤ b * r2 := mul_le_mul_of_nonneg_left (le_of_lt h2) hb
        linarith
    exact lt_of_le_of_lt hmul hlt
  have hs_open : IsOpen s :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨z1, hz1, rfl⟩ _ ⟨z2, hz2, rfl⟩ a b ha hb hab
    refine ⟨a • z1 + b • z2, convex_convexHull ℝ S hz1 hz2 ha hb hab, ?_⟩
    apply Prod.ext
    · simp [map_add, map_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, inner_add_right, real_inner_smul_right]
      linear_combination -(η * ‖u‖) * hab
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro p hp ⟨z, hz, rfl⟩
    change ‖u‖ * ‖A z‖ < inner ℝ u z - η * ‖u‖ at hp
    have hdist := (abs_le.mp (hA z hz)).1
    have hcs : inner ℝ u z ≤ ‖u‖ * ‖z‖ := real_inner_le_norm u z
    have hnorm : ‖u‖ * ‖z‖ ≤ ‖u‖ * (‖A z‖ + η) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg u)
    linarith
  obtain ⟨f, α, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  obtain ⟨w, c, hf_eq⟩ := DetTerminalEmbedding1373.Real.linear_prod_decomp f
  have hle_closure : ∀ y : DetTerminalEmbedding1373.Real.E m, inner ℝ w y + c * (‖u‖ * ‖y‖) ≤ α := by
    intro y
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / (2 * (|c| + 1))
    have hε : 0 < ε := by
      have hden : 0 < 2 * (|c| + 1) := by positivity
      exact div_pos (by linarith) hden
    have hmem : (y, ‖u‖ * ‖y‖ + ε) ∈ s := by
      show ‖u‖ * ‖y‖ < ‖u‖ * ‖y‖ + ε; linarith
    have hlt := hfs _ hmem
    rw [hf_eq] at hlt
    have hc_le : -(c * ε) ≤ |c| * ε := by
      have := neg_le_abs (c * ε)
      rw [abs_mul, abs_of_pos hε] at this
      exact this
    have hbound : |c| * ε < (inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / 2 := by
      have hc1 : 0 < |c| + 1 := by positivity
      have hnum : 0 < inner ℝ w y + c * (‖u‖ * ‖y‖) - α := by linarith
      dsimp only [ε]
      calc |c| * ((inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / (2 * (|c| + 1)))
          = (|c| / (|c| + 1)) * ((inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / 2) := by
              field_simp [ne_of_gt hc1]
        _ < 1 * ((inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / 2) := by
            refine mul_lt_mul_of_pos_right ?_ (by linarith)
            rw [div_lt_one hc1]; linarith
        _ = (inner ℝ w y + c * (‖u‖ * ‖y‖) - α) / 2 := one_mul _
    linarith
  have hα_nn : 0 ≤ α := by
    have h0 := hle_closure 0
    simp at h0; exact h0
  have hc_np : c ≤ 0 := by
    by_contra hc_pos
    push Not at hc_pos
    let r0 : ℝ := (α + 1) / c
    have hr0 : 0 < r0 := div_pos (by linarith) hc_pos
    have hmem : ((0 : DetTerminalEmbedding1373.Real.E m), r0) ∈ s := by
      show ‖u‖ * ‖(0 : DetTerminalEmbedding1373.Real.E m)‖ < r0; simpa using hr0
    have hlt := hfs _ hmem
    rw [hf_eq] at hlt
    simp only [inner_zero_right, zero_add] at hlt
    have hcr : c * r0 = α + 1 := mul_div_cancel₀ _ (ne_of_gt hc_pos)
    linarith
  have hw_le : ‖w‖ ≤ (-c) * ‖u‖ := by
    by_contra hgt
    push Not at hgt
    have hw_pos : 0 < ‖w‖ := by
      have : 0 ≤ (-c) * ‖u‖ := mul_nonneg (by linarith) (norm_nonneg u)
      linarith
    have hgap : 0 < ‖w‖ ^ 2 + c * ‖u‖ * ‖w‖ := by nlinarith
    let R : ℝ := (α + 1) / (‖w‖ ^ 2 + c * ‖u‖ * ‖w‖)
    have hR : 0 < R := div_pos (by linarith) hgap
    have hRle := hle_closure (R • w)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (le_of_lt hR)] at hRle
    have hcalc : R * ‖w‖ ^ 2 + c * (‖u‖ * (R * ‖w‖)) = R * (‖w‖ ^ 2 + c * ‖u‖ * ‖w‖) := by ring
    rw [hcalc, show R * (‖w‖ ^ 2 + c * ‖u‖ * ‖w‖) = α + 1 from div_mul_cancel₀ _ (ne_of_gt hgap)] at hRle
    linarith
  have hc_neg : c < 0 := by
    rcases lt_or_eq_of_le hc_np with hlt | hc0
    · exact hlt
    · exfalso
      rw [hc0, neg_zero, zero_mul] at hw_le
      have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm hw_le (norm_nonneg w))
      have h0s : ((0 : DetTerminalEmbedding1373.Real.E m), (1 : ℝ)) ∈ s := by
        show ‖u‖ * ‖(0 : DetTerminalEmbedding1373.Real.E m)‖ < 1; simp
      have hlt := hfs _ h0s
      rw [hf_eq, hw0, hc0] at hlt
      simp at hlt
      let i0 : Fin N := ⟨0, hNpos⟩
      have hz0 : DetTerminalEmbedding1373.Real.direction (x i0) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ⟨i0, Or.inl rfl⟩
      have hge := hft _ ⟨_, hz0, rfl⟩
      rw [hf_eq, hw0, hc0] at hge
      simp at hge
      linarith
  have hmc_pos : 0 < -c := by linarith
  have hc_ne : c ≠ 0 := ne_of_lt hc_neg
  let u' : DetTerminalEmbedding1373.Real.E m := (-c)⁻¹ • w
  refine ⟨u', ?_, ?_⟩
  · dsimp only [u']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmc_pos)]
    calc (-c)⁻¹ * ‖w‖ ≤ (-c)⁻¹ * ((-c) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr (le_of_lt hmc_pos))
      _ = ‖u‖ := by field_simp [hc_ne]
  · intro i
    have hside : ∀ z ∈ S, inner ℝ u z - inner ℝ u' (A z) ≤ η * ‖u‖ := by
      intro z hz
      have hge := hft _ ⟨z, subset_convexHull ℝ S hz, rfl⟩
      rw [hf_eq] at hge
      have h0 : 0 ≤ inner ℝ w (A z) + c * (inner ℝ u z - η * ‖u‖) := le_trans hα_nn hge
      have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (le_of_lt hmc_pos))
      rw [mul_zero] at hmul
      have hu' : inner ℝ u' (A z) = (-c)⁻¹ * inner ℝ w (A z) := by
        dsimp only [u']; rw [real_inner_smul_left]
      have hsimp : (-c)⁻¹ * (inner ℝ w (A z) + c * (inner ℝ u z - η * ‖u‖)) =
          inner ℝ u' (A z) - (inner ℝ u z - η * ‖u‖) := by
        rw [hu']
        field_simp [hc_ne]
        ring
      linarith
    have hpos := hside (DetTerminalEmbedding1373.Real.direction (x i)) ⟨i, Or.inl rfl⟩
    have hneg := hside (-DetTerminalEmbedding1373.Real.direction (x i)) ⟨i, Or.inr rfl⟩
    rw [map_neg, inner_neg_right, inner_neg_right] at hneg
    rw [abs_le]
    constructor <;> linarith
