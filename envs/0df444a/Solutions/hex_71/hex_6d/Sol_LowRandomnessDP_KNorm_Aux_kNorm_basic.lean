-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.kNorm_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:29.91806+00:00
-- url     : https://prove2.me/submissions/27bbe109-e426-4bd1-99f2-4c73c29fe880

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_BAS

theorem sqrt_sum_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    Real.sqrt (∑ j, ((c • x) j) ^ 2) = |c| * Real.sqrt (∑ j, (x j) ^ 2) := by
  have : ∑ j, ((c • x) j) ^ 2 = c ^ 2 * ∑ j, (x j) ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext j; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem zero_mem {d : ℕ} {K : Set (Vec d)} (hK : IsBody K) : (0 : Vec d) ∈ K := by
  obtain ⟨t, ht, z, hz, h0⟩ := hK.2.2.2 0
  have : z = 0 := by
    have := h0.symm
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h ht.ne'
    · exact h
  simpa [this] using hz

theorem balanced {d : ℕ} {K : Set (Vec d)} (hK : IsBody K) : Balanced ℝ K :=
  (balanced_iff_neg_mem hK.2.1).2 (fun x hx => (hK.2.2.1 x).1 hx)

theorem absorbent {d : ℕ} {K : Set (Vec d)} (hK : IsBody K) : Absorbent ℝ K := by
  intro x
  obtain ⟨t, ht, z, hz, rfl⟩ := hK.2.2.2 x
  refine Absorbs.of_norm ⟨t, fun a ha => ?_⟩
  rw [Set.singleton_subset_iff]
  have : ‖t‖ ≤ ‖a‖ := by rw [Real.norm_of_nonneg ht.le]; exact ha
  exact (balanced hK).smul_mono this (Set.smul_mem_smul_set hz)

end LRDP_BAS

open LRDP_BAS in
theorem solution {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) :
    (∀ x, 0 ≤ kNorm K x) ∧
    (∀ x y, kNorm K (x + y) ≤ kNorm K x + kNorm K y) ∧
    (∀ x, kNorm K (-x) = kNorm K x) ∧
    (∀ (t : ℝ) x, kNorm K (t • x) = |t| * kNorm K x) ∧
    (∀ x, kNorm K x = 0 → x = 0) ∧
    (∀ x, x ∈ K ↔ kNorm K x ≤ 1) ∧
    Continuous (kNorm K) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, kNorm K x ≤ c * ‖x‖) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ kNorm K x) ∧
    (∃ n : Seminorm ℝ (Vec d), ∀ x, n x = kNorm K x) ∧
    (∀ R : ℝ, 0 < R → euclideanBall d R ⊆ K →
      ∀ x, R * kNorm K x ≤ Real.sqrt (∑ j, (x j) ^ 2)) ∧
    (∀ R : ℝ, 0 < R → K ⊆ euclideanBall d R →
      ∀ x, Real.sqrt (∑ j, (x j) ^ 2) ≤ R * kNorm K x) := by
  have h0 := zero_mem hK
  have hbal := balanced hK
  have habs := absorbent hK
  have hconv := hK.2.1
  have hnn : ∀ x, 0 ≤ kNorm K x := fun x => gauge_nonneg x
  have hadd : ∀ x y, kNorm K (x + y) ≤ kNorm K x + kNorm K y := gauge_add_le hconv habs
  have hneg : ∀ x, kNorm K (-x) = kNorm K x :=
    gauge_neg (fun x hx => (hK.2.2.1 x).1 hx)
  have hsmul : ∀ (t : ℝ) x, kNorm K (t • x) = |t| * kNorm K x := by
    intro t x
    unfold kNorm
    rw [gauge_smul hbal t x, Real.norm_eq_abs]
  have hmem : ∀ x, x ∈ K ↔ kNorm K x ≤ 1 := by
    intro x
    constructor
    · intro hx; exact gauge_le_one_of_mem hx
    · intro hx
      have := mem_closure_of_gauge_le_one hconv h0 habs hx
      rwa [hK.1.isClosed.closure_eq] at this
  -- upper bound
  have hup : ∃ c : ℝ, 0 < c ∧ ∀ x, kNorm K x ≤ c * ‖x‖ := by
    classical
    refine ⟨∑ i : Fin d, kNorm K (Pi.single i 1) + 1, by
      have : 0 ≤ ∑ i : Fin d, kNorm K (Pi.single i 1) :=
        Finset.sum_nonneg (fun i _ => hnn _)
      linarith, ?_⟩
    intro x
    have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Vec d) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : kNorm K x ≤ ∑ i, kNorm K (x i • (Pi.single i (1 : ℝ) : Vec d)) := by
      conv_lhs => rw [hx]
      exact gauge_sum_le hconv habs _ _
    have h2 : ∀ i, kNorm K (x i • (Pi.single i (1 : ℝ) : Vec d)) ≤
        ‖x‖ * kNorm K (Pi.single i 1) := by
      intro i
      rw [hsmul]
      exact mul_le_mul_of_nonneg_right (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i) (hnn _)
    calc kNorm K x ≤ ∑ i, ‖x‖ * kNorm K (Pi.single i 1) :=
          h1.trans (Finset.sum_le_sum (fun i _ => h2 i))
      _ = ‖x‖ * ∑ i : Fin d, kNorm K (Pi.single i 1) := by rw [Finset.mul_sum]
      _ ≤ ‖x‖ * (∑ i : Fin d, kNorm K (Pi.single i 1) + 1) := by
          have := norm_nonneg x; nlinarith
      _ = _ := by ring
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ kNorm K x := by
    obtain ⟨R, hR⟩ := hK.1.isBounded.subset_closedBall 0
    refine ⟨1 / max R 1, by positivity, fun x => ?_⟩
    have := le_gauge_of_subset_closedBall (x := x) habs (by positivity : (0:ℝ) ≤ max R 1)
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))
    calc 1 / max R 1 * ‖x‖ = ‖x‖ / max R 1 := by ring
      _ ≤ _ := this
  refine ⟨hnn, hadd, hneg, hsmul, ?_, hmem, ?_, hup, hlow, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, h⟩ := hlow
    have := h x
    rw [hx] at this
    have : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
    exact norm_le_zero_iff.1 this
  · obtain ⟨c, hc, h⟩ := hup
    have hlip : ∀ x y, dist (kNorm K x) (kNorm K y) ≤ c * dist x y := by
      intro x y
      rw [Real.dist_eq, dist_eq_norm]
      have a1 := hadd (x - y) y
      have a2 := hadd (y - x) x
      simp only [sub_add_cancel] at a1 a2
      have : kNorm K (y - x) = kNorm K (x - y) := by rw [← neg_sub, hneg]
      have := h (x - y)
      rw [abs_le]; constructor <;> linarith
    exact (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) hlip).continuous
  · exact ⟨gaugeSeminorm hbal hconv habs, fun x => rfl⟩
  · intro R hR hB x
    set e := Real.sqrt (∑ j, (x j) ^ 2) with he
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    rcases he0.eq_or_lt with h | h
    · have : ∑ j, (x j) ^ 2 = 0 := by
        rw [he] at h
        have := (Real.sqrt_eq_zero (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))).1 h.symm
        exact this
      have hx0 : x = 0 := by
        funext j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 this j
          (Finset.mem_univ _)
        simpa using this
      rw [hx0]; unfold kNorm; rw [gauge_zero, ← h]; simp
    · have hy : (R / e) • x ∈ K := by
        apply hB
        show Real.sqrt _ ≤ R
        rw [sqrt_sum_smul, ← he, abs_of_pos (by positivity)]
        field_simp; rfl
      have := (hmem _).1 hy
      rw [hsmul, abs_of_pos (by positivity)] at this
      have : R * kNorm K x ≤ e := by
        rw [div_mul_eq_mul_div, div_le_one h] at this; exact this
      exact this
  · intro R hR hB x
    set g := kNorm K x with hg
    rcases (hnn x).eq_or_lt with h | h
    · have hx0 : x = 0 := by
        obtain ⟨c, hc, hl⟩ := hlow
        have := hl x
        rw [← h] at this
        exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
      subst hx0; rw [hg, ← h]; simp
    · have hy : g⁻¹ • x ∈ K := by
        rw [hmem, hsmul, abs_of_pos (inv_pos.2 h), ← hg, inv_mul_cancel₀ h.ne']
      have := hB hy
      simp only [euclideanBall, Set.mem_ofPred_eq] at this
      rw [sqrt_sum_smul, abs_of_pos (inv_pos.2 h)] at this
      rw [inv_mul_le_iff₀ h] at this
      linarith
