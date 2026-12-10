-- Prove2me | solution 1 for AccelSGDGrowth.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:31:53.27334+00:00
-- url     : https://prove2.me/submissions/f8886061-f96b-4a8b-9ac6-bbc2ff6b94b8

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Definitions.hex_93.hex_fc.Def_AccelSGDGrowth_lowerL
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7

namespace AccelSGDGrowthLem42

open AccelSGDGrowth

private lemma cumWeight_succ_sub {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    cumWeight a k = cumWeight a (k - 1) + a k := by
  unfold cumWeight
  have h1 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma cumWeight_pos {a : ℕ → ℝ} (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {k : ℕ} (hk : 1 ≤ k) :
    0 < cumWeight a k := by
  unfold cumWeight
  exact Finset.sum_pos (fun i hi => ha i (Finset.mem_Icc.mp hi).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

private lemma cumWeight_nonneg {a : ℕ → ℝ} (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) (k : ℕ) :
    0 ≤ cumWeight a k := by
  unfold cumWeight
  exact Finset.sum_nonneg fun i hi => (ha i (Finset.mem_Icc.mp hi).1).le

private lemma z_eq_neg_sum {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) :
    ∀ j : ℕ, z (j + 1) = -(∑ i ∈ Finset.Icc 1 j, a i • g i) := by
  intro j
  induction j with
  | zero =>
    have hz1 : z 1 = 0 :=
      ((eq_4_7 hm a x 1 le_rfl (fun i hi => ha i (Finset.mem_Icc.mp hi).1)).2.2
        rfl (y 1) (z 1)).mp (hrun 1 le_rfl).1
    simp [hz1]
  | succ n ih =>
    have hstep := (hrun (n + 1) (by omega)).2.1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, ih, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    abel

theorem lemma_4_2_impl {d : ℕ} {m L : ℝ} (hm : 0 < m) (_hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (_hxstar : IsMinOn f Set.univ xstar)
    (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    cumWeight a k * f (y (k + 1)) - cumWeight a (k - 1) * f (y k) ≤
      a k * f (x k) + cumWeight a k * (f (y (k + 1)) - f (x k)) +
        a k * inner ℝ (gradient f (x k)) (gradient (phiStar m a x k) (z k) - x k) ∧
    cumWeight a k * lowerL f m a x g xstar (k + 1) -
        cumWeight a (k - 1) * lowerL f m a x g xstar k =
      a k * f (x k) - a k * inner ℝ (g k - gradient f (x k)) xstar -
        a k * inner ℝ (gradient f (x k)) (x k) - phiStar m a x k (z (k + 1)) +
        phiStar m a x (k - 1) (z k) := by
  have hAk : 0 < cumWeight a k := cumWeight_pos ha hk
  have hAk1_nn : 0 ≤ cumWeight a (k - 1) := cumWeight_nonneg ha (k - 1)
  have hAk_eq : cumWeight a k = cumWeight a (k - 1) + a k := cumWeight_succ_sub hk
  constructor
  · have hvec : cumWeight a (k - 1) • (x k - y k) =
        a k • (gradient (phiStar m a x k) (z k) - x k) := by
      have h46a := (hrun k hk).1
      have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin d) => cumWeight a k • v) h46a
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hAk.ne'] at hmul
      rw [hAk_eq, add_smul] at hmul
      rw [smul_sub, smul_sub]
      calc cumWeight a (k - 1) • x k - cumWeight a (k - 1) • y k
          = (cumWeight a (k - 1) • y k + a k • gradient (phiStar m a x k) (z k) - a k • x k) -
              cumWeight a (k - 1) • y k := by
                congr 1
                calc cumWeight a (k - 1) • x k
                    = (cumWeight a (k - 1) • x k + a k • x k) - a k • x k := (add_sub_cancel_right _ _).symm
                  _ = (cumWeight a (k - 1) • y k + a k • gradient (phiStar m a x k) (z k)) - a k • x k := by
                    rw [hmul]
        _ = a k • gradient (phiStar m a x k) (z k) - a k • x k := by abel
    have hconv : f (x k) - f (y k) ≤ inner ℝ (gradient f (x k)) (x k - y k) := by
      have hsc := hf.2.2 (x k) (y k)
      have hnn : 0 ≤ m / 2 * ‖y k - x k‖ ^ 2 := by positivity
      have hneg : inner ℝ (gradient f (x k)) (y k - x k) =
          -inner ℝ (gradient f (x k)) (x k - y k) := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hmul_conv : cumWeight a (k - 1) * (f (x k) - f (y k)) ≤
        a k * inner ℝ (gradient f (x k)) (gradient (phiStar m a x k) (z k) - x k) := by
      calc cumWeight a (k - 1) * (f (x k) - f (y k))
          ≤ cumWeight a (k - 1) * inner ℝ (gradient f (x k)) (x k - y k) :=
            mul_le_mul_of_nonneg_left hconv hAk1_nn
        _ = inner ℝ (gradient f (x k)) (cumWeight a (k - 1) • (x k - y k)) := by
            rw [real_inner_smul_right]
        _ = inner ℝ (gradient f (x k)) (a k • (gradient (phiStar m a x k) (z k) - x k)) := by
            rw [hvec]
        _ = a k * inner ℝ (gradient f (x k)) (gradient (phiStar m a x k) (z k) - x k) := by
            rw [real_inner_smul_right]
    rw [hAk_eq]
    linarith [hmul_conv]
  · have hAL : ∀ j : ℕ,
        cumWeight a j * lowerL f m a x g xstar (j + 1) =
        ∑ i ∈ Finset.Icc 1 j, a i * (f (x i) - inner ℝ (g i - gradient f (x i)) (xstar - x i)) -
          phiStar m a x j (z (j + 1)) - ∑ i ∈ Finset.Icc 1 j, a i * inner ℝ (g i) (x i) := by
      intro j
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
      · have hA0 : cumWeight a 0 = 0 := by unfold cumWeight; simp
        have hz1 : z 1 = 0 := by simpa using z_eq_neg_sum hm ha hrun 0
        have hphi0 : phiStar m a x 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
          unfold phiStar phi; simp
        rw [hA0, zero_mul, hz1, hphi0]
        simp
      · have hAj : 0 < cumWeight a j := cumWeight_pos ha hj
        unfold lowerL
        simp only [Nat.add_sub_cancel]
        rw [← z_eq_neg_sum hm ha hrun j]
        field_simp [hAj.ne']
    have hAL_k := hAL k
    have hAL_k1 := hAL (k - 1)
    rw [Nat.sub_add_cancel hk] at hAL_k1
    rw [hAL_k, hAL_k1]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hinner : inner ℝ (g k - gradient f (x k)) (xstar - x k) =
        inner ℝ (g k - gradient f (x k)) xstar - inner ℝ (g k) (x k) +
          inner ℝ (gradient f (x k)) (x k) := by
      rw [inner_sub_right, inner_sub_left, inner_sub_left]; ring
    rw [hinner]; ring

end AccelSGDGrowthLem42

open AccelSGDGrowth

theorem solution {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    cumWeight a k * f (y (k + 1)) - cumWeight a (k - 1) * f (y k) ≤
      a k * f (x k) + cumWeight a k * (f (y (k + 1)) - f (x k)) +
        a k * inner ℝ (gradient f (x k)) (gradient (phiStar m a x k) (z k) - x k) ∧
    cumWeight a k * lowerL f m a x g xstar (k + 1) -
        cumWeight a (k - 1) * lowerL f m a x g xstar k =
      a k * f (x k) - a k * inner ℝ (g k - gradient f (x k)) xstar -
        a k * inner ℝ (gradient f (x k)) (x k) - phiStar m a x k (z (k + 1)) +
        phiStar m a x (k - 1) (z k) :=
  AccelSGDGrowthLem42.lemma_4_2_impl hm hmL hf hxstar a η ha x y z g hrun k hk
