-- Prove2me | solution 1 for StableVotingDistortion.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:25.136845+00:00
-- url     : https://prove2.me/submissions/151eaaff-9470-4661-ac17-52e69cf6d11a

import Mathlib
import Definitions.hex_12.hex_27.Def_PctDistortion_Election
import Definitions.hex_af.hex_dc.Def_StableVotingDistortion_voterMean
import Definitions.hex_46.hex_8d.Def_StableVotingDistortion_activation
import Definitions.hex_ce.hex_23.Def_StableVotingDistortion_Supplement_IsStableKLottery

set_option autoImplicit false

open PctDistortion StableVotingDistortion StableVotingDistortion.Supplement

variable {V C : Type}

-- Add a new best candidate: its interval begins at the previous total mass.
private lemma rank_telescope (r : C → C → Prop) [IsStrictTotalOrder C r] [DecidableRel r]
    (P : C → ℝ) (F : ℝ → ℝ) (s : Finset C) :
    (∑ i ∈ s, (F ((∑ j ∈ s.filter (r i), P j) + P i) -
      F (∑ j ∈ s.filter (r i), P j))) = F (∑ i ∈ s, P i) - F 0 := by
  let _ := linearOrderOfSTO r
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hbest : (insert a s).filter (r a) = s := by
      rw [Finset.filter_insert, if_neg (show ¬r a a from lt_irrefl a)]
      exact Finset.filter_true_of_mem ha
    have hrest : ∀ i ∈ s, (insert a s).filter (r i) = s.filter (r i) := by
      intro i hi
      rw [Finset.filter_insert, if_neg (show ¬r i a from not_lt_of_gt (ha i hi))]
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, hbest, add_comm (P a)]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hrest i hi] :
      ∀ i ∈ s, (F ((∑ j ∈ (insert a s).filter (r i), P j) + P i) -
        F (∑ j ∈ (insert a s).filter (r i), P j)) =
        (F ((∑ j ∈ s.filter (r i), P j) + P i) - F (∑ j ∈ s.filter (r i), P j))), ih]
    ring

variable [Fintype C]

private lemma self_payoff (k : ℕ) (E : Election V C) (v : V)
    (P : C → ℝ) (hP : P ∈ stdSimplex ℝ C) :
    (∑ i, P i * activation (fun x => x ^ k) E P v i) = 1 / ((k : ℝ) + 1) := by
  classical
  let _ := E.isStrictTotalOrder v
  let F := fun x : ℝ => x ^ (k + 1) / ((k : ℝ) + 1)
  calc
    _ = ∑ i, (F (leftRank E P v i + P i) - F (leftRank E P v i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold activation
      split_ifs with hi
      · simp [hi]
      · rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul, integral_pow, sub_div]
    _ = F (∑ i, P i) - F 0 := rank_telescope (E.prefers v) P F Finset.univ
    _ = _ := by simp [hP.2, F]

private lemma activation_as_integral (k : ℕ) (E : Election V C) (P : C → ℝ) (v : V) (i : C) :
    activation (fun x => x ^ k) E P v i =
      ∫ u in (0 : ℝ)..1, (leftRank E P v i + P i * u) ^ k := by
  unfold activation
  split_ifs with hi
  · simp [hi]
  · simpa only [mul_zero, mul_one, add_zero, smul_eq_mul] using
      (intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
        (fun x : ℝ => x ^ k) hi (leftRank E P v i)).symm

private lemma activation_convex (k : ℕ) (E : Election V C) (v : V) (i : C) :
    ConvexOn ℝ (stdSimplex ℝ C) (fun P => activation (fun x => x ^ k) E P v i) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro P hP Q hQ a b ha hb hab
  simp only [activation_as_integral, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro u hu
    have hnonneg (R : C → ℝ) (hR : R ∈ stdSimplex ℝ C) :
        leftRank E R v i + R i * u ∈ Set.Ici (0 : ℝ) :=
      add_nonneg (Finset.sum_nonneg fun j _ => hR.1 j) (mul_nonneg (hR.1 i) hu.1)
    have heq : leftRank E (a • P + b • Q) v i + (a • P + b • Q) i * u =
        a * (leftRank E P v i + P i * u) + b * (leftRank E Q v i + Q i * u) := by
      simp only [leftRank, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    rw [heq]
    exact (convexOn_pow k).2 (hnonneg P hP) (hnonneg Q hQ) ha hb hab
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

variable [Fintype V] [Nonempty V]

private lemma mean_convex (k : ℕ) (E : Election V C) (i : C) :
    ConvexOn ℝ (stdSimplex ℝ C)
      (fun P => voterMean (fun v => activation (fun x => x ^ k) E P v i)) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro P hP Q hQ a b ha hb hab
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    (activation_convex k E v i).2 hP hQ ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [voterMean, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card V : ℝ)⁻¹)).trans_eq ?_
  ring

private lemma mean_self_payoff (k : ℕ) (E : Election V C)
    (P : C → ℝ) (hP : P ∈ stdSimplex ℝ C) :
    (∑ i, P i * voterMean (fun v => activation (fun x => x ^ k) E P v i)) =
      1 / ((k : ℝ) + 1) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [voterMean, mul_left_comm (P _) (Fintype.card V : ℝ)⁻¹, ← Finset.mul_sum]
  simp_rw [Finset.mul_sum _ _ (P _)]
  rw [Finset.sum_comm]
  simp_rw [self_payoff k E _ P hP]
  simp [hcard]

-- A separating functional for the strict upper bounds provides a lottery of attackers.
private lemma convex_game_bound (A : (C → ℝ) → C → ℝ) (t c : ℝ)
    (hconv : ∀ i, ConvexOn ℝ (stdSimplex ℝ C) (fun P => A P i))
    (hdiag : ∀ P ∈ stdSimplex ℝ C, ∑ i, P i * A P i = c)
    (D : C → ℝ) (hD : D ∈ stdSimplex ℝ C) (hub : ∀ i, A D i ≤ t)
    (hmin : ∀ P ∈ stdSimplex ℝ C, ∃ i, t ≤ A P i) : t ≤ c := by
  classical
  let U : Set (C → ℝ) := {y | ∃ P ∈ stdSimplex ℝ C, ∀ i, A P i < y i}
  have ho : IsOpen U := by
    have he : U = ⋃ P ∈ stdSimplex ℝ C, ⋂ i, {y : C → ℝ | A P i < y i} := by
      ext y
      simp [U]
    rw [he]
    exact isOpen_biUnion fun P _ => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hc : Convex ℝ U := by
    rintro y ⟨P, hP, hy⟩ z ⟨Q, hQ, hz⟩ a b ha hb hab
    refine ⟨_, convex_stdSimplex ℝ C hP hQ ha hb hab, fun i => ?_⟩
    refine ((hconv i).2 hP hQ ha hb hab).trans_lt ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hy i).le ha)
        (mul_lt_mul_of_pos_left (hz i) hb')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hy i) h)
        (mul_le_mul_of_nonneg_left (hz i).le hb)
  let x := fun _ : C => t
  have hx : x ∉ U := by
    rintro ⟨P, hP, hy⟩
    obtain ⟨i, hi⟩ := hmin P hP
    exact (hy i).not_ge hi
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hc ho hx
  let w := fun i : C => L (Pi.single i 1)
  have repr (y : C → ℝ) : L y = ∑ i, y i * w i := by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    simp only [map_smul, smul_eq_mul, w]
  have hpos : 0 < L 1 := by
    have h := hL (x + 1) ⟨D, hD, fun i => (hub i).trans_lt (lt_add_one _)⟩
    rwa [map_add, lt_add_iff_pos_right] at h
  have hw (i : C) : 0 ≤ w i := by
    by_contra! hi
    let u := L 1 / (-w i)
    have hu : 0 ≤ u := (div_pos hpos (neg_pos.mpr hi)).le
    have he : u * w i = -L 1 := by
      dsimp [u]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hi.ne]
    have h := hL (x + 1 + u • (Pi.single i 1 : C → ℝ)) (by
      refine ⟨D, hD, fun j => ?_⟩
      have hs : 0 ≤ (Pi.single i 1 : C → ℝ) j := by
        by_cases hij : j = i <;> simp [hij]
      exact ((hub j).trans_lt (lt_add_one _)).trans_le
        (le_add_of_nonneg_right (mul_nonneg hu hs)))
    rw [map_add, map_add, map_smul, smul_eq_mul, show L (Pi.single i 1) = w i from rfl, he] at h
    linarith
  let P := fun i => w i / L 1
  have hP : P ∈ stdSimplex ℝ C := by
    refine ⟨fun i => div_nonneg (hw i) hpos.le, ?_⟩
    have hs : (∑ i, w i) = L 1 := by simpa using (repr 1).symm
    dsimp [P]
    rw [← Finset.sum_div, hs, div_self hpos.ne']
  have hval : L (A P) = c * L 1 := by
    rw [repr, ← hdiag P hP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [P]
    rw [mul_right_comm, div_mul_cancel₀ _ hpos.ne', mul_comm]
  by_contra! htc
  have h := hL (A P + (t - c) • (1 : C → ℝ))
    ⟨P, hP, fun i => lt_add_of_pos_right _ (by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using sub_pos.mpr htc)⟩
  have hx' : x = t • (1 : C → ℝ) := by ext; simp [x]
  rw [hx', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hval] at h
  linarith

theorem solution {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    {k : ℕ} (hk : 1 ≤ k) (E : Election V C) {D : C → ℝ} (hD : IsStableKLottery k E D) (a : C) :
    voterMean (fun v => activation (fun r => r ^ k) E D v a) ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let A := fun P i => voterMean (fun v => activation (fun r => r ^ n.succ) E P v i)
  let t := maxActivation (fun r => r ^ n.succ) E D
  have hub (i : C) : A D i ≤ t := Finset.le_sup' (A D) (Finset.mem_univ i)
  refine (hub a).trans (convex_game_bound A t _ (mean_convex n.succ E) (mean_self_payoff n.succ E)
    D hD.1 hub ?_)
  intro P hP
  obtain ⟨i, _, hi⟩ := (Finset.le_sup'_iff (f := A P) Finset.univ_nonempty).mp (hD.2 P hP)
  exact ⟨i, hi⟩
