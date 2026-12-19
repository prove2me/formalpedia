-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_dafermos_affine_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:33.308937+00:00
-- url     : https://prove2.me/submissions/64208d06-b83b-4257-9b0f-504bac671c36

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hsym : ∀ p q, A p q = A q p) (hpsd : ∀ v : N.Flow, 0 ≤ ∑ p, ∑ q, v p * A p q * v q) :
    let c : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p
    IsConvexPotential (Set.Ici 0) Φ c ∧ IsConvexPotential N.feasible Φ c ∧
      ∃ x, N.IsWardrop c x := by
  intro c Φ
  -- (C) the value of `Φ` on a convex combination
  have hC : ∀ (x y : N.Flow) (t : ℝ), Φ ((1 - t) • x + t • y) = (1 - t) * Φ x + t * Φ y -
      (1 - t) * t / 2 * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q) := by
    intro x y t
    show (1 / 2) * ∑ p, ∑ q, ((1 - t) • x + t • y) p * A p q * ((1 - t) • x + t • y) q +
        ∑ p, b p * ((1 - t) • x + t • y) p =
      (1 - t) * ((1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p) +
        t * ((1 / 2) * ∑ p, ∑ q, y p * A p q * y q + ∑ p, b p * y p) -
        (1 - t) * t / 2 * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ p, ∑ q, ((1 - t) * x p + t * y p) * A p q * ((1 - t) * x q + t * y q) =
        ∑ p, ∑ q, ((1 - t) * (x p * A p q * x q) + t * (y p * A p q * y q) -
          (1 - t) * t * ((y p - x p) * A p q * (y q - x q))) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ p, b p * ((1 - t) * x p + t * y p) =
        ∑ p, ((1 - t) * (b p * x p) + t * (b p * y p)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [e1, e2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- (D) the exact second-order expansion (uses symmetry)
  have hD : ∀ x y : N.Flow, Φ y = Φ x + ∑ p, c x p * (y p - x p) +
      (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q) := by
    intro x y
    show (1 / 2) * ∑ p, ∑ q, y p * A p q * y q + ∑ p, b p * y p =
      ((1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p) +
        ∑ p, (∑ q, A p q * x q + b p) * (y p - x p) +
        (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)
    have e1 : ∑ p, ∑ q, y p * A p q * y q = ∑ p, ∑ q, (x p * A p q * x q +
        x p * A p q * (y q - x q) + (y p - x p) * A p q * x q +
        (y p - x p) * A p q * (y q - x q)) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have cross : ∑ p, ∑ q, x p * A p q * (y q - x q) = ∑ p, ∑ q, (y p - x p) * A p q * x q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsym q p]; ring
    have e2 : ∑ p, (∑ q, A p q * x q + b p) * (y p - x p) =
        ∑ p, ∑ q, (y p - x p) * A p q * x q + ∑ p, b p * (y p - x p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    have e3 : ∑ p, b p * y p = ∑ p, b p * x p + ∑ p, b p * (y p - x p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e1, e2, e3]
    simp only [Finset.sum_add_distrib]
    rw [cross]
    ring
  have hconv : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb hab => ?_⟩
    have ha' : a = 1 - b' := by linarith
    subst ha'
    simp only [smul_eq_mul]
    rw [hC x y b']
    have := mul_nonneg (mul_nonneg ha hb) (hpsd (fun p => y p - x p))
    linarith
  have hL : ∀ x : N.Flow,
      HasFDerivAt Φ (∑ p, c x p • (ContinuousLinearMap.proj p : N.Flow →L[ℝ] ℝ)) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have e : (fun h : N.Flow => Φ (x + h) - Φ x -
        (∑ p, c x p • (ContinuousLinearMap.proj p : N.Flow →L[ℝ] ℝ)) h) =
        fun h => (1 / 2) * ∑ p, ∑ q, h p * A p q * h q := by
      funext h
      have := hD x (x + h)
      simp only [Pi.add_apply, add_sub_cancel_left] at this
      rw [this, ContinuousLinearMap.sum_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [e]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : N.Flow => ‖h‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound ((1 / 2) * ∑ p, ∑ q, |A p q|)
      (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖h‖ ^ 2)]
    have hb : ∀ p, |h p| ≤ ‖h‖ := fun p => by
      have := norm_le_pi_norm h p
      rwa [Real.norm_eq_abs] at this
    calc |1 / 2 * ∑ p, ∑ q, h p * A p q * h q|
        = 1 / 2 * |∑ p, ∑ q, h p * A p q * h q| := by rw [abs_mul]; norm_num
      _ ≤ 1 / 2 * ∑ p, ∑ q, |A p q| * ‖h‖ ^ 2 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul, abs_mul]
          have h1 := hb p
          have h2 := hb q
          calc |h p| * |A p q| * |h q| ≤ ‖h‖ * |A p q| * ‖h‖ := by gcongr
            _ = |A p q| * ‖h‖ ^ 2 := by ring
      _ = 1 / 2 * (∑ p, ∑ q, |A p q|) * ‖h‖ ^ 2 := by
          simp only [← Finset.sum_mul]; ring
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := by
    refine uniqueDiffOn_convex (convex_Ici (0 : N.Flow)) ⟨fun _ => 1, ?_⟩
    rw [mem_interior]
    refine ⟨Set.pi Set.univ (fun _ => Set.Ioi 0), fun y hy => ?_,
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
    exact fun i => (hy i (Set.mem_univ i)).le
  have hpot : ∀ S : Set N.Flow, S ⊆ Set.Ici 0 → IsConvexPotential S Φ c := by
    intro S hS
    refine ⟨⟨fun x _ => (hL x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩,
      hconv.subset (Set.subset_univ _) (convex_Ici 0)⟩
    rw [(hL x).hasFDerivWithinAt.fderivWithin (huniq x (hS hx)), ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro q _ hq; simp [Pi.single_apply, hq]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hF : N.feasible ⊆ Set.Ici 0 := fun x hx => fun p => hx.1 p
  have hPF := hpot N.feasible hF
  exact ⟨hpot _ le_rfl, hPF, (CarbonPricingTraffic.proposition_4_1 N c Φ hPF).2.1⟩
