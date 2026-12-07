-- Prove2me | solution 1 for ShrinkingUCB.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:27:29.146514+00:00
-- url     : https://prove2.me/submissions/1df66097-e6bb-4013-98a5-85fee21268bd

import Mathlib
import Definitions.hex_05.hex_0a.Def_ShrinkingUCB_designMatrix
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma

open Matrix

lemma sucb2_quad_le_one {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hge : ∀ y : Fin d → ℝ, y ⬝ᵥ y ≤ y ⬝ᵥ V *ᵥ y) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) :
    x ⬝ᵥ V⁻¹ *ᵥ x ≤ 1 := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  set y := V⁻¹ *ᵥ x with hy
  have hVy : V *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hxy : x ⬝ᵥ y = y ⬝ᵥ V *ᵥ y := by rw [dotProduct_comm, hVy]
  have h0 : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]; ring
  have := hge y
  linarith

lemma sucb2_Icc_range {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 r, f j = ∑ j ∈ Finset.range r, f (j + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sucb2_flatten {M : Type*} [AddCommMonoid M] (K u : ℕ) (hK : 0 < K) (F : ℕ → ℕ → M) :
    ∑ s ∈ Finset.range (u * K), F (s / K) (s % K) =
      ∑ i ∈ Finset.range u, ∑ j ∈ Finset.range K, F i j := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < K := Finset.mem_range.mp hj
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma sucb2_design {d : ℕ} (v : ℕ → ℕ → Fin d → ℝ) (K u r : ℕ) (hK : 0 < K) (hr : r < K) :
    ShrinkingUCB.designMatrix v K (u + 1) r =
      1 + ∑ s ∈ Finset.range (u * K + r),
        vecMulVec (v (s / K + 1) (s % K + 1)) (v (s / K + 1) (s % K + 1)) := by
  unfold ShrinkingUCB.designMatrix
  rw [Finset.sum_range_add, add_assoc]
  congr 2
  · rw [sucb2_flatten K u hK (fun i j => vecMulVec (v (i + 1) (j + 1)) (v (i + 1) (j + 1))),
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sucb2_Icc_range, add_comm 1 i]
  · rw [sucb2_Icc_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < K := lt_trans (Finset.mem_range.mp hj) hr
    rw [Nat.add_comm (u * K) j, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem solution {d : ℕ} (K T : ℕ) (hKT : 2 ≤ K * T) (v : ℕ → ℕ → Fin d → ℝ)
    (hv : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ Finset.Icc 1 K, √(v t k ⬝ᵥ v t k) ≤ 1) :
    ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 K,
        √(v t k ⬝ᵥ (ShrinkingUCB.designMatrix v K t (k - 1))⁻¹ *ᵥ v t k) ≤
      5 * √((d : ℝ) * K * T * Real.log ((K : ℝ) * T)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero,
      Finset.sum_const_zero]
    positivity
  have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hKT)
  set n := T * K with hn
  let a : ℕ → Fin d → ℝ := fun m => v ((m - 1) / K + 1) ((m - 1) % K + 1)
  have ha1 : ∀ s, a (s + 1) = v (s / K + 1) (s % K + 1) := fun s => by simp [a]
  have hmem : ∀ s ∈ Finset.range n,
      s / K + 1 ∈ Finset.Icc 1 T ∧ s % K + 1 ∈ Finset.Icc 1 K := by
    intro s hs
    have hs : s < T * K := Finset.mem_range.mp hs
    have h1 : s / K < T := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hs)
    have h2 : s % K < K := Nat.mod_lt _ hK
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left _ _, h1⟩, Finset.mem_Icc.mpr ⟨Nat.le_add_left _ _, h2⟩⟩
  have hV₀ : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hEPL := BanditAlgorithm.elliptical_potential_lemma (n := n) (L := 1) hd hV₀ a
    (fun s hs => by rw [ha1]; exact hv _ (hmem s hs).1 _ (hmem s hs).2)
  set w : ℕ → ℝ := fun s => min 1 (a (s + 1) ⬝ᵥ
      (1 + ∑ s' ∈ Finset.range s, vecMulVec (a (s' + 1)) (a (s' + 1)))⁻¹ *ᵥ a (s + 1)) with hw
  have hlhs : ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 K,
        √(v t k ⬝ᵥ (ShrinkingUCB.designMatrix v K t (k - 1))⁻¹ *ᵥ v t k) =
      ∑ s ∈ Finset.range n, √(w s) := by
    rw [sucb2_Icc_range]
    simp_rw [sucb2_Icc_range K]
    simp only [Nat.add_sub_cancel]
    rw [← sucb2_flatten K T hK (fun i j => √(v (i + 1) (j + 1) ⬝ᵥ
      (ShrinkingUCB.designMatrix v K (i + 1) j)⁻¹ *ᵥ v (i + 1) (j + 1)))]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [hw, ha1]
    rw [sucb2_design v K (s / K) (s % K) hK (Nat.mod_lt _ hK), Nat.div_add_mod' s K]
    have hS : (∑ s' ∈ Finset.range s, vecMulVec (v (s' / K + 1) (s' % K + 1))
        (v (s' / K + 1) (s' % K + 1))).PosSemidef :=
      Matrix.posSemidef_sum _ fun s' _ => by
        simpa using Matrix.posSemidef_vecMulVec_self_star (v (s' / K + 1) (s' % K + 1))
    congr 1
    refine (min_eq_right (sucb2_quad_le_one (hV₀.add_posSemidef hS) ?_ _ ?_)).symm
    · intro y
      have h1 := hS.dotProduct_mulVec_nonneg y
      simp only [star_trivial] at h1
      rw [add_mulVec, dotProduct_add, one_mulVec]
      linarith
    · have := hv _ (hmem s hs).1 _ (hmem s hs).2
      rwa [Real.sqrt_le_one] at this
  rw [hlhs]
  have hsum : ∑ s ∈ Finset.range n, w s ≤
      2 * d * Real.log (((d : ℝ) + n) / d) := by
    have := hEPL.1.trans hEPL.2
    simpa [hw] using this
  have hw0 : ∀ s, 0 ≤ w s := fun s => by
    have hS : (∑ s' ∈ Finset.range s, vecMulVec (a (s' + 1)) (a (s' + 1))).PosSemidef :=
      Matrix.posSemidef_sum _ fun s' _ => by
        simpa using Matrix.posSemidef_vecMulVec_self_star (a (s' + 1))
    have := (hV₀.add_posSemidef hS).inv.posSemidef.dotProduct_mulVec_nonneg (a (s + 1))
    simp only [star_trivial] at this
    exact le_min zero_le_one this
  have hCS : ∑ s ∈ Finset.range n, √(w s) ≤ √(n : ℝ) * √(∑ s ∈ Finset.range n, w s) := by
    have := Real.sum_sqrt_mul_sqrt_le (Finset.range n) (f := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) hw0
    simpa using this
  refine hCS.trans ?_
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by rw [hn, mul_comm]; exact hKT
    exact_mod_cast this
  have hKTr : (d : ℝ) * K * T = d * n := by push_cast [hn]; ring
  have hKTr' : (K : ℝ) * T = n := by push_cast [hn]; ring
  rw [hKTr, hKTr']
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : Real.log (((d : ℝ) + n) / d) ≤ 2 * Real.log n := by
    rw [show (2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (0 : ℝ) ≤ ((n : ℝ) ^ 2 - 1) * (d - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hX : (n : ℝ) * (2 * d * Real.log (((d : ℝ) + n) / d)) ≤ 25 * (d * n * Real.log n) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ n * (2 * d))
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ d) (by positivity : (0 : ℝ) ≤ n)) hlogn]
  calc √(n : ℝ) * √(∑ s ∈ Finset.range n, w s)
      ≤ √(n : ℝ) * √(2 * d * Real.log (((d : ℝ) + n) / d)) := by gcongr
    _ = √((n : ℝ) * (2 * d * Real.log (((d : ℝ) + n) / d))) := (Real.sqrt_mul (by positivity) _).symm
    _ ≤ √(25 * (d * n * Real.log n)) := Real.sqrt_le_sqrt hX
    _ = 5 * √((d : ℝ) * n * Real.log n) := by
      rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
