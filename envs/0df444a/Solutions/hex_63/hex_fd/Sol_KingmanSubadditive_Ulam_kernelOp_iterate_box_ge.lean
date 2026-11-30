-- Prove2me | solution 1 for KingmanSubadditive.Ulam.kernelOp_iterate_box_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:07.328406+00:00
-- url     : https://prove2.me/submissions/2cf046ce-d053-49e0-b3b1-d31a9b3fd1db

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

open KingmanSubadditive.Ulam

lemma KOD1_lin (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (a c : ℝ) (f g : ℕ × ℕ → ℝ) :
    kernelOp D ρ (fun z => a * f z + c * g z) =
      fun z => a * kernelOp D ρ f z + c * kernelOp D ρ g z := by
  funext z
  simp only [kernelOp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun d _ => by ring)

lemma KOD1_itlin (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (k : ℕ) :
    ∀ (a c : ℝ) (f g : ℕ × ℕ → ℝ), (kernelOp D ρ)^[k] (fun z => a * f z + c * g z) =
      fun z => a * (kernelOp D ρ)^[k] f z + c * (kernelOp D ρ)^[k] g z := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro a c f g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, KOD1_lin]

lemma KOD1_itmono (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (hρ : ∀ d ∈ D, 0 ≤ ρ d) (k : ℕ) :
    ∀ (f g : ℕ × ℕ → ℝ), (∀ z, f z ≤ g z) →
      ∀ z, (kernelOp D ρ)^[k] f z ≤ (kernelOp D ρ)^[k] g z := by
  induction k with
  | zero => intro f g h z; exact h z
  | succ k ih =>
    intro f g h z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (ih f g h _) (hρ d hd))

lemma KOD1_itconst (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (s : ℝ) (hs : ∑ d ∈ D, ρ d = s)
    (k : ℕ) : ∀ c : ℝ, (kernelOp D ρ)^[k] (fun _ => c) = fun _ => s ^ k * c := by
  induction k with
  | zero => intro c; funext z; simp
  | succ k ih =>
    intro c
    rw [Function.iterate_succ_apply', ih]
    funext z
    simp only [kernelOp, ← Finset.sum_mul, hs]
    ring

lemma KOD1_quad (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (φ : ℕ × ℕ → ℝ)
    (hφ : ∀ z d, φ (z + d) = φ z + φ d) (s M1 M2 : ℝ) (hs : ∑ d ∈ D, ρ d = s)
    (hM1 : ∑ d ∈ D, ρ d * φ d = M1) (hM2 : ∑ d ∈ D, ρ d * φ d ^ 2 = M2) (hs0 : s ≠ 0) (b : ℝ) :
    kernelOp D ρ (fun z => (φ z + b) ^ 2) =
      fun z => s * (φ z + (b + M1 / s)) ^ 2 + (M2 - M1 ^ 2 / s) * (fun _ => (1 : ℝ)) z := by
  funext z
  have e : ∀ d, ρ d * (φ (z + d) + b) ^ 2 =
      (φ z + b) ^ 2 * ρ d + (2 * (φ z + b)) * (ρ d * φ d) + ρ d * φ d ^ 2 := by
    intro d; rw [hφ]; ring
  simp only [kernelOp, e, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hM1, hM2]
  field_simp
  ring

lemma KOD1_itquad (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (φ : ℕ × ℕ → ℝ)
    (hφ : ∀ z d, φ (z + d) = φ z + φ d) (s M1 M2 : ℝ) (hs : ∑ d ∈ D, ρ d = s)
    (hM1 : ∑ d ∈ D, ρ d * φ d = M1) (hM2 : ∑ d ∈ D, ρ d * φ d ^ 2 = M2) (hs0 : s ≠ 0) (k : ℕ) :
    ∀ b z, (kernelOp D ρ)^[k] (fun z => (φ z + b) ^ 2) z =
      s ^ k * ((φ z + b + k * (M1 / s)) ^ 2 + k * (M2 / s - (M1 / s) ^ 2)) := by
  induction k with
  | zero => intro b z; simp
  | succ k ih =>
    intro b z
    rw [Function.iterate_succ_apply, KOD1_quad D ρ φ hφ s M1 M2 hs hM1 hM2 hs0 b,
      KOD1_itlin]
    simp only []
    rw [ih, KOD1_itconst D ρ s hs]
    push_cast
    field_simp
    ring

theorem solution (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ)
    (hρ : ∀ d ∈ D, 0 ≤ ρ d) (L k : ℕ) (s m1 m2 n1 n2 : ℝ)
    (hs : ∑ d ∈ D, ρ d = s) (hm1 : ∑ d ∈ D, ρ d * (d.1 : ℝ) = m1)
    (hm2 : ∑ d ∈ D, ρ d * (d.1 : ℝ) ^ 2 = m2) (hn1 : ∑ d ∈ D, ρ d * (d.2 : ℝ) = n1)
    (hn2 : ∑ d ∈ D, ρ d * (d.2 : ℝ) ^ 2 = n2) (hs0 : 0 < s)
    (hx : (k : ℝ) * m1 < s * L) (hy : (k : ℝ) * n1 < s * L) :
    s ^ k * (1 - (k : ℝ) * (m2 / s) / ((L : ℝ) - k * m1 / s) ^ 2
        - (k : ℝ) * (n2 / s) / ((L : ℝ) - k * n1 / s) ^ 2) ≤
      (kernelOp D ρ)^[k] (boxIndicator L) (0, 0) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (k : ℝ) * m1 / s := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = (k : ℝ) * n1 / s := ⟨_, rfl⟩
  rw [← ha, ← ha']
  have hLa : 0 < (L : ℝ) - a := by
    rw [ha, sub_pos, div_lt_iff₀ hs0]; linarith
  have hLa' : 0 < (L : ℝ) - a' := by
    rw [ha', sub_pos, div_lt_iff₀ hs0]; linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / ((L : ℝ) - a) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / ((L : ℝ) - a') ^ 2 := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hα]; positivity
  have hβpos : 0 < β := by rw [hβ]; positivity
  let φ1 : ℕ × ℕ → ℝ := fun z => (z.1 : ℝ)
  let φ2 : ℕ × ℕ → ℝ := fun z => (z.2 : ℝ)
  have hφ1 : ∀ z d, φ1 (z + d) = φ1 z + φ1 d := by
    intro z d; simp [φ1, Prod.fst_add]
  have hφ2 : ∀ z d, φ2 (z + d) = φ2 z + φ2 d := by
    intro z d; simp [φ2, Prod.snd_add]
  let G1 : ℕ × ℕ → ℝ := fun z => (-α) * (φ1 z + -a) ^ 2 + (-β) * (φ2 z + -a') ^ 2
  let g : ℕ × ℕ → ℝ := fun z => 1 * G1 z + 1 * (fun _ => (1 : ℝ)) z
  -- pointwise lower bound
  have hg : ∀ z, g z ≤ boxIndicator L z := by
    intro z
    simp only [g, G1, φ1, φ2, boxIndicator]
    have t1 : 0 ≤ α * ((z.1 : ℝ) + -a) ^ 2 := by positivity
    have t2 : 0 ≤ β * ((z.2 : ℝ) + -a') ^ 2 := by positivity
    split_ifs with h
    · nlinarith
    · rcases not_and_or.1 h with h1 | h1
      · have hz : (L : ℝ) < z.1 := by exact_mod_cast Nat.lt_of_not_le h1
        have hsq : ((L : ℝ) - a) ^ 2 ≤ ((z.1 : ℝ) + -a) ^ 2 := by
          apply pow_le_pow_left₀ hLa.le; linarith
        have : 1 ≤ α * ((z.1 : ℝ) + -a) ^ 2 := by
          rw [hα, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
        nlinarith
      · have hz : (L : ℝ) < z.2 := by exact_mod_cast Nat.lt_of_not_le h1
        have hsq : ((L : ℝ) - a') ^ 2 ≤ ((z.2 : ℝ) + -a') ^ 2 := by
          apply pow_le_pow_left₀ hLa'.le; linarith
        have : 1 ≤ β * ((z.2 : ℝ) + -a') ^ 2 := by
          rw [hβ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
        nlinarith
  have hmono := KOD1_itmono D ρ hρ k g (boxIndicator L) hg (0, 0)
  refine le_trans ?_ hmono
  -- compute the iterate of g at the origin
  have hcomp : (kernelOp D ρ)^[k] g (0, 0) =
      1 * ((-α) * (s ^ k * ((0 + -a + k * (m1 / s)) ^ 2 + k * (m2 / s - (m1 / s) ^ 2)))
        + (-β) * (s ^ k * ((0 + -a' + k * (n1 / s)) ^ 2 + k * (n2 / s - (n1 / s) ^ 2))))
      + 1 * (s ^ k * 1) := by
    simp only [g]
    rw [KOD1_itlin]
    simp only [G1]
    rw [KOD1_itlin, KOD1_itconst D ρ s hs]
    simp only
    rw [KOD1_itquad D ρ φ1 hφ1 s m1 m2 hs (by simpa [φ1] using hm1) (by simpa [φ1] using hm2)
        hs0.ne' k, KOD1_itquad D ρ φ2 hφ2 s n1 n2 hs (by simpa [φ2] using hn1)
        (by simpa [φ2] using hn2) hs0.ne' k]
    simp [φ1, φ2]
  rw [hcomp]
  have e1 : -a + (k : ℝ) * (m1 / s) = 0 := by rw [ha]; ring
  have e2 : -a' + (k : ℝ) * (n1 / s) = 0 := by rw [ha']; ring
  rw [zero_add, zero_add, e1, e2]
  have hsk : 0 < s ^ k := pow_pos hs0 k
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have v1 : (k : ℝ) * (m2 / s - (m1 / s) ^ 2) ≤ (k : ℝ) * (m2 / s) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hk0
  have v2 : (k : ℝ) * (n2 / s - (n1 / s) ^ 2) ≤ (k : ℝ) * (n2 / s) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hk0
  have r1 : (k : ℝ) * (m2 / s) / ((L : ℝ) - a) ^ 2 = α * ((k : ℝ) * (m2 / s)) := by
    rw [hα]; ring
  have r2 : (k : ℝ) * (n2 / s) / ((L : ℝ) - a') ^ 2 = β * ((k : ℝ) * (n2 / s)) := by
    rw [hβ]; ring
  rw [r1, r2]
  have w1 := mul_le_mul_of_nonneg_left v1 hαpos.le
  have w2 := mul_le_mul_of_nonneg_left v2 hβpos.le
  have w3 := mul_le_mul_of_nonneg_left (add_le_add w1 w2) hsk.le
  have eL : s ^ k * (1 - α * ((k : ℝ) * (m2 / s)) - β * ((k : ℝ) * (n2 / s))) =
      s ^ k - s ^ k * (α * ((k : ℝ) * (m2 / s)) + β * ((k : ℝ) * (n2 / s))) := by ring
  rw [eL]
  generalize (k : ℝ) * (m2 / s - (m1 / s) ^ 2) = V1 at w3 ⊢
  generalize (k : ℝ) * (n2 / s - (n1 / s) ^ 2) = V2 at w3 ⊢
  have eR : 1 * (-α * (s ^ k * ((0 : ℝ) ^ 2 + V1)) + -β * (s ^ k * ((0 : ℝ) ^ 2 + V2))) + 1 * (s ^ k * 1)
      = s ^ k - s ^ k * (α * V1 + β * V2) := by ring
  rw [eR]
  linarith
