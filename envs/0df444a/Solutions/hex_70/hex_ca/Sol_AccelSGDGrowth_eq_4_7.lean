-- Prove2me | solution 1 for AccelSGDGrowth.eq_4_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:28:23.378789+00:00
-- url     : https://prove2.me/submissions/ed978821-7c84-487e-bb0c-2b44879f9896

import Mathlib
import Definitions.hex_1c.hex_92.Def_AccelSGDGrowth_cumWeight
import Definitions.hex_1a.hex_82.Def_AccelSGDGrowth_phiStar

namespace AccelSGDGrowthEq47

open AccelSGDGrowth

private lemma cumWeight_pos {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) : 0 < cumWeight a k := by
  unfold cumWeight
  exact Finset.sum_pos ha ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

private lemma cumWeight_succ_sub {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    cumWeight a k = cumWeight a (k - 1) + a k := by
  unfold cumWeight
  have h1 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma phi_expand {d : ℕ} {m : ℝ} (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (z u v : EuclideanSpace ℝ (Fin d))
    (hu : (cumWeight a k * m) • u = z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i) :
    (inner ℝ z u - phi m a x k u) - (inner ℝ z v - phi m a x k v) =
      cumWeight a k * m / 2 * ‖v - u‖ ^ 2 := by
  have hsum : ∑ i ∈ Finset.Icc 1 k, (a i * m) • (u - x i) = z := by
    have h1 : ∑ i ∈ Finset.Icc 1 k, (a i * m) • (u - x i) =
        (∑ i ∈ Finset.Icc 1 k, a i * m) • u - m • ∑ i ∈ Finset.Icc 1 k, a i • x i := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.smul_sum, mul_smul]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [smul_comm]
    rw [h1, ← Finset.sum_mul]
    change (cumWeight a k * m) • u - m • ∑ i ∈ Finset.Icc 1 k, a i • x i = z
    rw [hu, add_sub_cancel_right]
  have hdiff : phi m a x k v - phi m a x k u =
      cumWeight a k * m / 2 * ‖v - u‖ ^ 2 + inner ℝ z (v - u) := by
    unfold phi
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.Icc 1 k,
        a i * m / 2 * ‖v - x i‖ ^ 2 - a i * m / 2 * ‖u - x i‖ ^ 2 =
        a i * m / 2 * ‖v - u‖ ^ 2 + inner ℝ ((a i * m) • (u - x i)) (v - u) := fun i _ => by
      have hsplit : v - x i = (v - u) + (u - x i) := by abel
      rw [hsplit, norm_add_sq_real, real_inner_smul_left, real_inner_comm (u - x i) (v - u)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← sum_inner, hsum]
    have hcoeff : (∑ i ∈ Finset.Icc 1 k, a i * m / 2) = cumWeight a k * m / 2 := by
      unfold cumWeight; rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hcoeff]
  rw [inner_sub_right] at hdiff
  linarith

private lemma phiStar_eq_of_u {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) (z u : EuclideanSpace ℝ (Fin d))
    (hu : u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)) :
    (∀ v, inner ℝ z v - phi m a x k v ≤ inner ℝ z u - phi m a x k u) ∧
    (∀ v, inner ℝ z v - phi m a x k v = inner ℝ z u - phi m a x k u → v = u) ∧
    phiStar m a x k z = inner ℝ z u - phi m a x k u := by
  have hAm : 0 < cumWeight a k * m := mul_pos (cumWeight_pos hk ha) hm
  have hu' : (cumWeight a k * m) • u = z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i := by
    rw [hu, smul_smul, mul_one_div_cancel hAm.ne', one_smul]
  have hle : ∀ v, inner ℝ z v - phi m a x k v ≤ inner ℝ z u - phi m a x k u := fun v => by
    have h := phi_expand a x k z u v hu'
    have hnn : 0 ≤ cumWeight a k * m / 2 * ‖v - u‖ ^ 2 := by positivity
    linarith
  have huniq : ∀ v, inner ℝ z v - phi m a x k v = inner ℝ z u - phi m a x k u → v = u := fun v hv => by
    have h := phi_expand a x k z u v hu'
    have h0 : cumWeight a k * m / 2 * ‖v - u‖ ^ 2 = 0 := by linarith
    have hnorm : ‖v - u‖ = 0 := by
      have hsq : ‖v - u‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
      exact sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hsup : phiStar m a x k z = inner ℝ z u - phi m a x k u := by
    unfold phiStar
    refine le_antisymm (ciSup_le hle) ?_
    exact le_ciSup ⟨inner ℝ z u - phi m a x k u, Set.forall_mem_range.mpr hle⟩ u
  exact ⟨hle, huniq, hsup⟩

private lemma phiStar_quad_expansion {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) (z u w : EuclideanSpace ℝ (Fin d))
    (hu : u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)) :
    phiStar m a x k w =
      phiStar m a x k z + inner ℝ u (w - z) + 1 / (2 * (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
  have hAm : 0 < cumWeight a k * m := mul_pos (cumWeight_pos hk ha) hm
  have hu' : (cumWeight a k * m) • u = z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i := by
    rw [hu, smul_smul, mul_one_div_cancel hAm.ne', one_smul]
  let uw : EuclideanSpace ℝ (Fin d) :=
    (1 / (cumWeight a k * m)) • (w + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)
  have huw_diff : uw - u = (1 / (cumWeight a k * m)) • (w - z) := by
    dsimp only [uw]; rw [hu, ← smul_sub]; congr 1; abel
  have hz_val := (phiStar_eq_of_u hm a x k hk ha z u hu).2.2
  have hw_val := (phiStar_eq_of_u hm a x k hk ha w uw rfl).2.2
  have hexp := phi_expand a x k z u uw hu'
  have h1 : inner ℝ w uw - phi m a x k uw =
      (inner ℝ z uw - phi m a x k uw) + inner ℝ (w - z) uw := by
    rw [inner_sub_left]; ring
  have h2 : inner ℝ (w - z) uw = inner ℝ u (w - z) + (1 / (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
    have huw_eq : uw = u + (1 / (cumWeight a k * m)) • (w - z) := by
      rw [← huw_diff]; abel
    rw [huw_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (w - z) u]
  have h3 : ‖uw - u‖ ^ 2 = (1 / (cumWeight a k * m)) ^ 2 * ‖w - z‖ ^ 2 := by
    rw [huw_diff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have h4 : cumWeight a k * m / 2 * ‖uw - u‖ ^ 2 = 1 / (2 * (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
    rw [h3]; field_simp [hAm.ne']
  have h5 : 1 / (cumWeight a k * m) * ‖w - z‖ ^ 2 - 1 / (2 * (cumWeight a k * m)) * ‖w - z‖ ^ 2 =
      1 / (2 * (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
    field_simp [hAm.ne']; ring
  rw [hw_val, hz_val, h1, h2]
  linarith

private lemma gradient_phiStar_eq {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) (z u : EuclideanSpace ℝ (Fin d))
    (hu : u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)) :
    gradient (phiStar m a x k) z = u := by
  have htot : HasFDerivAt (phiStar m a x k) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : EuclideanSpace ℝ (Fin d) =>
        phiStar m a x k (z + h) - phiStar m a x k z -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u h) =
        fun h => 1 / (2 * (cumWeight a k * m)) * ‖h‖ ^ 2 := by
      ext h
      have hexp := phiStar_quad_expansion hm a x k hk ha z u (z + h) hu
      rw [add_sub_cancel_left] at hexp
      rw [hexp, InnerProductSpace.toDual_apply_apply]
      ring
    rw [hrem]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK_nn : 0 ≤ |1 / (2 * (cumWeight a k * m))| := abs_nonneg _
    let δ : ℝ := c / (|1 / (2 * (cumWeight a k * m))| + 1)
    have hδ : 0 < δ := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
    have h1 : |1 / (2 * (cumWeight a k * m))| * ‖h‖ ≤ c := by
      calc |1 / (2 * (cumWeight a k * m))| * ‖h‖
          ≤ |1 / (2 * (cumWeight a k * m))| * δ :=
            mul_le_mul_of_nonneg_left hh.le hK_nn
        _ ≤ (|1 / (2 * (cumWeight a k * m))| + 1) * δ := by nlinarith
        _ = c := mul_div_cancel₀ c (by positivity)
    calc |1 / (2 * (cumWeight a k * m))| * ‖h‖ ^ 2
        = (|1 / (2 * (cumWeight a k * m))| * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient

theorem eq_4_7_impl {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : 1 ≤ k) (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) :
    (∀ z u : EuclideanSpace ℝ (Fin d),
      u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i) →
      (∀ v : EuclideanSpace ℝ (Fin d),
        inner ℝ z v - phi m a x k v ≤ inner ℝ z u - phi m a x k u) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        inner ℝ z v - phi m a x k v = inner ℝ z u - phi m a x k u → v = u) ∧
      phiStar m a x k z = inner ℝ z u - phi m a x k u ∧
      gradient (phiStar m a x k) z = u ∧
      u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i) +
        (a k / cumWeight a k) • x k) ∧
    (2 ≤ k → ∀ y z : EuclideanSpace ℝ (Fin d), ∃! v : EuclideanSpace ℝ (Fin d),
      v = (cumWeight a (k - 1) / cumWeight a k) • y +
        (a k / cumWeight a k) • gradient (phiStar m a (Function.update x k v) k) z) ∧
    (k = 1 → ∀ y z : EuclideanSpace ℝ (Fin d),
      (x 1 = (cumWeight a 0 / cumWeight a 1) • y +
        (a 1 / cumWeight a 1) • gradient (phiStar m a x 1) z ↔ z = 0)) := by
  have hAk : 0 < cumWeight a k := cumWeight_pos hk ha
  have hAm : 0 < cumWeight a k * m := mul_pos hAk hm
  have hsplit_u : ∀ (x' : ℕ → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)),
      (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x' i) =
      (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x' i) +
        (a k / cumWeight a k) • x' k := fun x' z => by
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), smul_add, smul_add,
      smul_add, smul_add, smul_smul, smul_smul,
      show 1 / (cumWeight a k * m) * m * a k = a k / cumWeight a k by field_simp [hAk.ne', hm.ne']]
    abel
  refine ⟨fun z u hu => ?_, fun hk2 y z => ?_, fun hk1 y z => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := phiStar_eq_of_u hm a x k hk ha z u hu
    have h4 := gradient_phiStar_eq hm a x k hk ha z u hu
    have h5 := hu.trans (hsplit_u x z)
    exact ⟨h1, h2, h3, h4, h5⟩
  · have hsum_upd : ∀ v, ∑ i ∈ Finset.Icc 1 (k - 1), a i • Function.update x k v i =
        ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i := fun v =>
      Finset.sum_congr rfl fun i hi => by
        have hne : i ≠ k := by simp only [Finset.mem_Icc] at hi; omega
        rw [Function.update_of_ne hne]
    have hAk1 : 0 < cumWeight a (k - 1) :=
      cumWeight_pos (by omega) fun i hi => ha i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
        have := (Finset.mem_Icc.mp hi).2; omega⟩)
    have hak : 0 < a k := ha k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    have hAk_eq : cumWeight a k = cumWeight a (k - 1) + a k := cumWeight_succ_sub hk
    have hr_lt1 : a k / cumWeight a k < 1 := by
      rw [div_lt_one hAk]; linarith
    have hc_pos : 0 < 1 - (a k / cumWeight a k) ^ 2 := by
      have hr_nn : 0 ≤ a k / cumWeight a k := div_nonneg hak.le hAk.le
      nlinarith
    let rhs : EuclideanSpace ℝ (Fin d) :=
      (cumWeight a (k - 1) / cumWeight a k) • y +
        (a k / cumWeight a k) •
          ((1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i))
    have heq_iff : ∀ v : EuclideanSpace ℝ (Fin d),
        v = (cumWeight a (k - 1) / cumWeight a k) • y +
            (a k / cumWeight a k) • gradient (phiStar m a (Function.update x k v) k) z ↔
          (1 - (a k / cumWeight a k) ^ 2) • v = rhs := fun v => by
      have hg : gradient (phiStar m a (Function.update x k v) k) z =
          (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i) +
            (a k / cumWeight a k) • v := by
        rw [gradient_phiStar_eq hm a (Function.update x k v) k hk ha z _ rfl,
          hsplit_u (Function.update x k v) z, hsum_upd v, Function.update_self]
      rw [hg, smul_add, ← add_assoc]
      rw [smul_smul (a k / cumWeight a k) (a k / cumWeight a k), ← sq]
      change v = rhs + (a k / cumWeight a k) ^ 2 • v ↔ (1 - (a k / cumWeight a k) ^ 2) • v = rhs
      rw [sub_smul, one_smul]
      constructor <;> intro h
      · calc v - (a k / cumWeight a k) ^ 2 • v
            = (rhs + (a k / cumWeight a k) ^ 2 • v) - (a k / cumWeight a k) ^ 2 • v :=
              congrArg (· - (a k / cumWeight a k) ^ 2 • v) h
          _ = rhs := add_sub_cancel_right _ _
      · calc v = (v - (a k / cumWeight a k) ^ 2 • v) + (a k / cumWeight a k) ^ 2 • v :=
              (sub_add_cancel _ _).symm
          _ = rhs + (a k / cumWeight a k) ^ 2 • v :=
              congrArg (· + (a k / cumWeight a k) ^ 2 • v) h
    refine ⟨(1 - (a k / cumWeight a k) ^ 2)⁻¹ • rhs, ?_, fun v hv => ?_⟩
    · dsimp only
      rw [heq_iff, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    · dsimp only at hv
      rw [heq_iff] at hv
      rw [← hv, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  · subst hk1
    have ha1 : 0 < a 1 := ha 1 (by simp)
    have hA0 : cumWeight a 0 = 0 := by unfold cumWeight; simp
    have hA1 : cumWeight a 1 = a 1 := by unfold cumWeight; simp
    have hgrad := gradient_phiStar_eq hm a x 1 le_rfl ha z _ rfl
    rw [hgrad, hA0, hA1, zero_div, zero_smul, zero_add, div_self ha1.ne', one_smul]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [smul_add, smul_smul, smul_smul,
      show 1 / (a 1 * m) * m * a 1 = 1 by field_simp [ha1.ne', hm.ne'], one_smul]
    constructor
    · intro h
      have h0 : (1 / (a 1 * m)) • z = 0 := by
        have := congrArg (· - x 1) h; simpa using this.symm
      exact (smul_eq_zero.mp h0).resolve_left (by positivity)
    · intro hz; rw [hz, smul_zero, zero_add]

end AccelSGDGrowthEq47

open AccelSGDGrowth

theorem solution {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : 1 ≤ k) (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) :
    (∀ z u : EuclideanSpace ℝ (Fin d),
      u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i) →
      (∀ v : EuclideanSpace ℝ (Fin d),
        inner ℝ z v - phi m a x k v ≤ inner ℝ z u - phi m a x k u) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        inner ℝ z v - phi m a x k v = inner ℝ z u - phi m a x k u → v = u) ∧
      phiStar m a x k z = inner ℝ z u - phi m a x k u ∧
      gradient (phiStar m a x k) z = u ∧
      u = (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i) +
        (a k / cumWeight a k) • x k) ∧
    (2 ≤ k → ∀ y z : EuclideanSpace ℝ (Fin d), ∃! v : EuclideanSpace ℝ (Fin d),
      v = (cumWeight a (k - 1) / cumWeight a k) • y +
        (a k / cumWeight a k) • gradient (phiStar m a (Function.update x k v) k) z) ∧
    (k = 1 → ∀ y z : EuclideanSpace ℝ (Fin d),
      (x 1 = (cumWeight a 0 / cumWeight a 1) • y +
        (a 1 / cumWeight a 1) • gradient (phiStar m a x 1) z ↔ z = 0)) :=
  AccelSGDGrowthEq47.eq_4_7_impl hm a x k hk ha
