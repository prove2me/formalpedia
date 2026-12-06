-- Prove2me | solution 1 for PCLAssort.lemma_8_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T22:45:45.799169+00:00
-- url     : https://prove2.me/submissions/e626db6f-7a84-4dfa-b0e5-7e3d037e33fa

import Mathlib
import Definitions.hex_a0.hex_87.Def_PCLAssort_PCLInstance
import Definitions.hex_0c.hex_cc.Def_PCLAssort_gValue

namespace PCLAssort.L8

open Finset

/-- Coefficient of `z` in `xiShare` (with sign flipped). -/
noncomputable def coef {n : ℕ} (I : PCLInstance n) (k l p : Fin n) : ℝ :=
  I.v p ^ (1 / I.γ k l) / (I.v k ^ (1 / I.γ k l) + I.v l ^ (1 / I.γ k l)) ^ (1 - I.γ k l)

noncomputable def slope {n : ℕ} (I : PCLInstance n) : Option (Fin n) × Option (Fin n) → ℝ
  | (some i, none) => ∑ k ∈ Finset.univ.erase i, (coef I i k i + coef I k i i)
  | (some i, some j) => if i = j then 0 else 2 * I.v i - coef I i j i - coef I j i i
  | (none, _) => 0

lemma xi_eq {n : ℕ} (I : PCLInstance n) (z : ℝ) (k l p : Fin n) :
    xiShare I z k l p = xiShare I 0 k l p - z * coef I k l p := by
  unfold xiShare coef; ring

lemma w_eq {n : ℕ} (I : PCLInstance n) (z : ℝ) (e : Option (Fin n) × Option (Fin n)) :
    pclWeight I z e = pclWeight I 0 e - z * slope I e := by
  rcases e with ⟨_ | i, _ | j⟩
  · simp [pclWeight, slope]
  · simp [pclWeight, slope]
  · simp only [pclWeight, slope, xi_eq I z]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [pclWeight, slope, xi_eq I z]
    split_ifs <;> ring

lemma coef_nonneg {n : ℕ} (I : PCLInstance n) (k l p : Fin n) : 0 ≤ coef I k l p := by
  unfold coef
  exact div_nonneg (Real.rpow_nonneg (I.v_nonneg p) _)
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (I.v_nonneg k) _)
      (Real.rpow_nonneg (I.v_nonneg l) _)) _)

lemma aux_le (a b γ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    a ^ (1 / γ) / (a ^ (1 / γ) + b ^ (1 / γ)) ^ (1 - γ) ≤ a := by
  set A := a ^ (1 / γ) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg ha _
  have hB0 : 0 ≤ b ^ (1 / γ) := Real.rpow_nonneg hb _
  rcases hA0.eq_or_lt with h | h
  · rw [← h]; simp [ha]
  · calc A / (A + b ^ (1 / γ)) ^ (1 - γ) ≤ A / A ^ (1 - γ) := by
          apply div_le_div_of_nonneg_left hA0 (Real.rpow_pos_of_pos h _)
          exact Real.rpow_le_rpow hA0 (by linarith) (by linarith)
      _ = A ^ γ := by
          have h' := Real.rpow_sub h 1 (1 - γ)
          rw [Real.rpow_one] at h'
          rw [← h']; congr 1; ring
      _ = a := by
          rw [hA, one_div, Real.rpow_inv_rpow ha hγ0.ne']

lemma slope_nonneg {n : ℕ} (I : PCLInstance n) (e : Option (Fin n) × Option (Fin n)) :
    0 ≤ slope I e := by
  rcases e with ⟨_ | i, _ | j⟩
  · simp [slope]
  · simp [slope]
  · simp only [slope]
    exact Finset.sum_nonneg fun k _ => add_nonneg (coef_nonneg I _ _ _) (coef_nonneg I _ _ _)
  · simp only [slope]
    split_ifs with h
    · exact le_refl _
    · have h1 : coef I i j i ≤ I.v i :=
        aux_le _ _ _ (I.v_nonneg i) (I.v_nonneg j) (I.γ_pos i j h) (I.γ_le_one i j h)
      have h2 : coef I j i i ≤ I.v i := by
        unfold coef
        rw [add_comm]
        exact aux_le _ _ _ (I.v_nonneg i) (I.v_nonneg j) (I.γ_pos j i (Ne.symm h))
          (I.γ_le_one j i (Ne.symm h))
      linarith

end PCLAssort.L8

open PCLAssort PCLAssort.L8 in
theorem solution {n : ℕ} (I : PCLInstance n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ zhat : ℝ, 0 ≤ zhat ∧ gValue I s c zhat = I.v0 * zhat := by
  classical
  set S := LPzFeasible n s c with hSdef
  set E := pclEdges n
  let obj : ℝ → ((Option (Fin n) → ℝ) × (Option (Fin n) × Option (Fin n) → ℝ)) → ℝ :=
    fun z p => LP9Objective E (pclWeight I z) p
  let T : ((Option (Fin n) → ℝ) × (Option (Fin n) × Option (Fin n) → ℝ)) → ℝ :=
    fun p => ∑ e ∈ E, slope I e * p.2 e
  set L := ∑ e ∈ E, slope I e with hLdef
  have hg : ∀ z, gValue I s c z = sSup (obj z '' S) := fun z => rfl
  have hy : ∀ p ∈ S, ∀ e ∈ E, 0 ≤ p.2 e ∧ p.2 e ≤ 1 := by
    intro p hp e he
    obtain ⟨-, h2, -, -, -, h6, h7, -⟩ := hp
    exact ⟨h7 e he, by linarith [h2 e he, h6 e.2]⟩
  have h0S : ((0 : Option (Fin n) → ℝ), (0 : Option (Fin n) × Option (Fin n) → ℝ)) ∈ S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  have hobj : ∀ z p, obj z p = obj 0 p - z * T p := by
    intro z p
    simp only [obj, T, LP9Objective]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [w_eq I z e]; ring
  have hT : ∀ p ∈ S, 0 ≤ T p ∧ T p ≤ L := by
    intro p hp
    constructor
    · exact Finset.sum_nonneg fun e he => mul_nonneg (slope_nonneg I e) (hy p hp e he).1
    · exact Finset.sum_le_sum fun e he =>
        mul_le_of_le_one_right (slope_nonneg I e) (hy p hp e he).2
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun e _ => slope_nonneg I e
  have hbdd : ∀ z, BddAbove (obj z '' S) := by
    intro z
    refine ⟨∑ e ∈ E, |pclWeight I z e|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨h0, h1⟩ := hy p hp e he
    calc pclWeight I z e * p.2 e ≤ |pclWeight I z e * p.2 e| := le_abs_self _
      _ = |pclWeight I z e| * p.2 e := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |pclWeight I z e| := mul_le_of_le_one_right (abs_nonneg _) h1
  have hne : ∀ z, (obj z '' S).Nonempty := fun z => ⟨_, Set.mem_image_of_mem _ h0S⟩
  have key : ∀ z z', gValue I s c z ≤ gValue I s c z' + L * |z - z'| := by
    intro z z'
    rw [hg, hg]
    refine csSup_le (hne z) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := le_csSup (hbdd z') (Set.mem_image_of_mem _ hp)
    obtain ⟨hT0, hTL⟩ := hT p hp
    have e1 := hobj z p
    have e2 := hobj z' p
    have h3 : (z' - z) * T p ≤ |z - z'| * L :=
      calc (z' - z) * T p ≤ |z' - z| * T p := mul_le_mul_of_nonneg_right (le_abs_self _) hT0
        _ ≤ |z' - z| * L := mul_le_mul_of_nonneg_left hTL (abs_nonneg _)
        _ = |z - z'| * L := by rw [abs_sub_comm]
    linarith
  have mono : ∀ z, 0 ≤ z → gValue I s c z ≤ gValue I s c 0 := by
    intro z hz
    rw [hg, hg]
    refine csSup_le (hne z) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := le_csSup (hbdd 0) (Set.mem_image_of_mem _ hp)
    have := hobj z p
    nlinarith [(hT p hp).1]
  have g0 : 0 ≤ gValue I s c 0 := by
    rw [hg]
    have h1 := le_csSup (hbdd 0) (Set.mem_image_of_mem _ h0S)
    have h2 : obj 0 ((0 : Option (Fin n) → ℝ), (0 : Option (Fin n) × Option (Fin n) → ℝ)) = 0 := by
      simp [obj, LP9Objective]
    linarith
  have hcont : Continuous (fun z => gValue I s c z) := by
    refine (LipschitzWith.of_le_add_mul L.toNNReal fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
    exact key x y
  have hv0 := I.v0_pos
  set Z := gValue I s c 0 / I.v0 with hZ
  have hZ0 : 0 ≤ Z := div_nonneg g0 hv0.le
  have hZv : I.v0 * Z = gValue I s c 0 := by rw [hZ]; field_simp
  have hc2 : Continuous (fun z => gValue I s c z - I.v0 * z) :=
    hcont.sub (continuous_const.mul continuous_id)
  have hivt := intermediate_value_Icc' hZ0 hc2.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (gValue I s c Z - I.v0 * Z) (gValue I s c 0 - I.v0 * 0) := by
    constructor
    · linarith [mono Z hZ0]
    · simpa using g0
  obtain ⟨zh, ⟨hz0, -⟩, hzh⟩ := hivt hmem
  exact ⟨zh, hz0, by linarith⟩
