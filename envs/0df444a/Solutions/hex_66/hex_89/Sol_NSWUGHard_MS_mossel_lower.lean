-- Prove2me | solution 1 for NSWUGHard.MS.mossel_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:00.382099+00:00
-- url     : https://prove2.me/submissions/78e66428-891b-4c51-aacc-2d99890fe7b6

import Mathlib
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence
import Theorems.hex_93.hex_85.Thm_NSWUGHard_MS_es_facts
import Theorems.hex_c6.hex_9c.Thm_NSWUGHard_MS_bonami
import Theorems.hex_23.hex_d0.Thm_NSWUGHard_MS_noise_factor
import Theorems.hex_42.hex_53.Thm_NSWUGHard_MS_hybrid

noncomputable section
open Classical

namespace NSWUGHard.MS.Mossel_pf
open NSWUGHard NSWUGHard.MS Finset

lemma cubeExp_nonneg {R : ℕ} (h : Cube 2 R → ℝ) (hh : ∀ y, 0 ≤ h y) :
    0 ≤ cubeExp (q := 2) h := by
  unfold cubeExp
  exact div_nonneg (Finset.sum_nonneg fun y _ => hh y) (Nat.cast_nonneg _)

lemma cubeExp_mul_const {R : ℕ} (c : ℝ) (h : Cube 2 R → ℝ) :
    cubeExp (q := 2) (fun y => c * h y) = c * cubeExp (q := 2) h := by
  unfold cubeExp; rw [← Finset.mul_sum, mul_div_assoc]

lemma sq_sum_es {R : ℕ} (h : Cube 2 R → ℝ) (A : Finset (Finset (Fin R))) :
    cubeExp (q := 2) (fun y => (∑ S ∈ A, esComp h S y) ^ 2) =
      ∑ S ∈ A, cubeExp (q := 2) (fun y => esComp h S y ^ 2) := by
  have horth := (es_facts 2 R).2.2.1
  unfold cubeExp
  rw [← Finset.sum_div]; congr 1
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S hS
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single S]
  · intro T _ hTS; exact horth h h S T (Ne.symm hTS)
  · intro h'; exact absurd hS h'

lemma noise_bounds (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {R : ℕ} (f : Cube 2 R → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (y : Cube 2 R) :
    0 ≤ noiseSmooth γ f y ∧ noiseSmooth γ f y ≤ 1 := by
  unfold noiseSmooth
  set k : Fin R → Fin 3 → ℝ := fun i t =>
    (1 - γ) * (if y i = t then 1 else 0) + γ / (((2 : ℕ) : ℝ) + 1) with hk
  have hk0 : ∀ i t, 0 ≤ k i t := by
    intro i t; simp only [hk]; split_ifs <;> [nlinarith; positivity]
  have hK0 : ∀ z : Cube 2 R, 0 ≤ ∏ i, k i (z i) := fun z => Finset.prod_nonneg fun i _ => hk0 i _
  have hsum : ∑ z : Cube 2 R, ∏ i, k i (z i) = 1 := by
    have : ∑ z : Cube 2 R, ∏ i, k i (z i) = ∏ i, ∑ t, k i t := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [this]
    apply Finset.prod_eq_one; intro i _
    simp only [hk]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  change 0 ≤ ∑ z, (∏ i, k i (z i)) * f z ∧ ∑ z, (∏ i, k i (z i)) * f z ≤ 1
  constructor
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (hK0 z) (hf z).1
  · calc ∑ z, (∏ i, k i (z i)) * f z ≤ ∑ z, (∏ i, k i (z i)) * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z).2 (hK0 z)
      _ = 1 := by simp [hsum]

lemma cubeExp_eq_empty {R : ℕ} (h : Cube 2 R → ℝ) :
    cubeExp (q := 2) h = esComp h ∅ (fun _ => 0) := by
  rw [(es_facts 2 R).1]
  simp only [Finset.notMem_empty, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold cubeExp
  rw [← Finset.mul_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_eq_inv_mul, ← inv_pow]; norm_num

lemma pow_bound1 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℕ) :
    (s : ℝ) * (1 - γ) ^ (2 * s) ≤ 1 / (2 * γ) := by
  have h1 : 1 + ((2 * s : ℕ) : ℝ) * γ ≤ (1 + γ) ^ (2 * s) := one_add_mul_le_pow (by linarith) _
  have h2 : (1 - γ) ^ (2 * s) * (1 + γ) ^ (2 * s) ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ <;> nlinarith
  have h3 : 0 ≤ (1 - γ) ^ (2 * s) := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

lemma pow_bound2 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℕ) (hs : 1 ≤ s) :
    (s : ℝ) * (1 - γ) ^ (2 * s) ≤ 1 / (γ ^ 2 * s) := by
  have h1 : 1 + (s : ℝ) * γ ≤ (1 + γ) ^ s := one_add_mul_le_pow (by linarith) _
  have hsγ : 0 ≤ (s : ℝ) * γ := by positivity
  have h1' : ((s : ℝ) * γ) ^ 2 ≤ (1 + γ) ^ (2 * s) := by
    rw [pow_mul']; apply pow_le_pow_left₀ hsγ (by linarith)
  have h2 : (1 - γ) ^ (2 * s) * (1 + γ) ^ (2 * s) ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ <;> nlinarith
  have h3 : 0 ≤ (1 - γ) ^ (2 * s) := pow_nonneg (by linarith) _
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have key : (1 - γ) ^ (2 * s) * ((s : ℝ) * γ) ^ 2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h1' h3) h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma swap_sum {R : ℕ} (P : Finset (Fin R) → Prop) (w : Finset (Fin R) → ℝ) :
    ∑ k : Fin R, ∑ S ∈ univ.filter (fun S : Finset (Fin R) => k ∈ S ∧ P S), w S =
      ∑ S ∈ univ.filter P, (S.card : ℝ) * w S := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  by_cases hP : P S
  · simp only [hP, and_true, if_true]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  · simp [hP]


lemma key (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (D : ℕ) (hD : 1 ≤ D) (t0 : ℝ) (ht0 : 0 < t0)
    (ν : (Fin 4 → Fin 3) → ℝ) (hν0 : ∀ w, 0 ≤ ν w) (hν1 : ∑ w, ν w = 1)
    (hνp : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9)
    {R : ℕ} (f : Cube 2 R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinf : ∀ i : Fin R, degInfluence (q := 2) f D i ≤ t0 ^ 4) :
    |∑ W : Fin R → Fin 4 → Fin 3, (∏ i : Fin R, ν (W i)) *
        ∏ j : Fin 4, noiseSmooth γ f (fun i => W i j) - cubeExp (q := 2) (noiseSmooth γ f) ^ 4| ≤
      10 * (2 ^ D * t0 / (2 * γ) + √(1 / (γ ^ 2 * D)) * √(1 / (2 * γ))) := by
  obtain ⟨_, hsum, _, _, hjunta, hnoise, havg, hdeg, hpars, _, _⟩ := es_facts 2 R
  set g := noiseSmooth γ f with hgdef
  have hg := noise_bounds γ hγ0 hγ1 f hf
  set A : Fin R → Finset (Finset (Fin R)) :=
    fun k => univ.filter (fun S : Finset (Fin R) => k ∈ S ∧ S.card ≤ D) with hA
  set B : Fin R → Finset (Finset (Fin R)) :=
    fun k => univ.filter (fun S : Finset (Fin R) => k ∈ S ∧ ¬ S.card ≤ D) with hB
  set C : Fin R → Finset (Finset (Fin R)) :=
    fun k => univ.filter (fun S : Finset (Fin R) => k ∈ S) with hC
  have hCAB : ∀ k (w : Finset (Fin R) → ℝ), ∑ S ∈ C k, w S = ∑ S ∈ A k, w S + ∑ S ∈ B k, w S := by
    intro k w
    rw [← Finset.sum_filter_add_sum_filter_not (C k) (fun S => S.card ≤ D)]
    simp only [hA, hB, hC, Finset.filter_filter]
  set Lf : Fin R → Cube 2 R → ℝ := fun k y => ∑ S ∈ A k, esComp g S y with hLf
  set Hf : Fin R → Cube 2 R → ℝ := fun k y => ∑ S ∈ B k, esComp g S y with hHf
  have hDk : ∀ k y, g y - avgAt k g y = ∑ S ∈ C k, esComp g S y := by
    intro k y
    have := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin R)))
      (fun S => k ∈ S) (fun S => esComp g S y)
    rw [hsum g y] at this
    rw [havg]; simp only [hC]; linarith
  have hsplit : ∀ k y, g y - avgAt k g y = Lf k y + Hf k y := by
    intro k y; rw [hDk]; exact hCAB k (fun S => esComp g S y)
  -- weights
  set c : Finset (Fin R) → ℝ := fun S => cubeExp (q := 2) (fun y => esComp f S y ^ 2) with hc
  set w : Finset (Fin R) → ℝ := fun S => (1 - γ) ^ (2 * S.card) * c S with hw
  have hc0 : ∀ S, 0 ≤ c S := fun S => cubeExp_nonneg _ fun y => sq_nonneg _
  have hw0 : ∀ S, 0 ≤ w S := fun S => mul_nonneg (pow_nonneg (by linarith) _) (hc0 S)
  have hwc : ∀ S, w S ≤ c S := fun S => by
    have : (1 - γ) ^ (2 * S.card) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa using mul_le_mul_of_nonneg_right this (hc0 S)
  have hgw : ∀ S, cubeExp (q := 2) (fun y => esComp g S y ^ 2) = w S := by
    intro S
    rw [hgdef, hnoise]
    simp only [mul_pow, ← pow_mul]
    rw [cubeExp_mul_const, mul_comm S.card 2]
  have hEL : ∀ k, cubeExp (q := 2) (fun y => Lf k y ^ 2) = ∑ S ∈ A k, w S := by
    intro k; simp only [hLf]; rw [sq_sum_es]; exact Finset.sum_congr rfl fun S _ => hgw S
  have hEH : ∀ k, cubeExp (q := 2) (fun y => Hf k y ^ 2) = ∑ S ∈ B k, w S := by
    intro k; simp only [hHf]; rw [sq_sum_es]; exact Finset.sum_congr rfl fun S _ => hgw S
  have hEa : ∀ k, cubeExp (q := 2) (fun y => (g y - avgAt k g y) ^ 2) = ∑ S ∈ C k, w S := by
    intro k; simp only [hDk]; rw [sq_sum_es]; exact Finset.sum_congr rfl fun S _ => hgw S
  set EL : Fin R → ℝ := fun k => ∑ S ∈ A k, w S with hELd
  set EH : Fin R → ℝ := fun k => ∑ S ∈ B k, w S with hEHd
  set Ea : Fin R → ℝ := fun k => ∑ S ∈ C k, w S with hEad
  have hEL0 : ∀ k, 0 ≤ EL k := fun k => Finset.sum_nonneg fun S _ => hw0 S
  have hEH0 : ∀ k, 0 ≤ EH k := fun k => Finset.sum_nonneg fun S _ => hw0 S
  have hEa0 : ∀ k, 0 ≤ Ea k := fun k => Finset.sum_nonneg fun S _ => hw0 S
  have hELτ : ∀ k, EL k ≤ t0 ^ 4 := by
    intro k
    calc EL k ≤ ∑ S ∈ A k, c S := Finset.sum_le_sum fun S _ => hwc S
      _ = degInfluence (q := 2) f D k := by rw [hdeg]
      _ ≤ t0 ^ 4 := hinf k
  have hELa : ∀ k, EL k ≤ Ea k := by
    intro k; simp only [hELd, hEad]; rw [hCAB k w]; linarith [hEH0 k]
  -- E f^2 ≤ 1
  have hEf2 : ∑ S : Finset (Fin R), c S ≤ 1 := by
    rw [← hpars]
    unfold cubeExp
    rw [div_le_one (by positivity)]
    calc ∑ x, f x ^ 2 ≤ ∑ _x : Cube 2 R, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hf x]
      _ = _ := by simp
  -- sums over k
  have hsumA : ∑ k, EL k = ∑ S ∈ univ.filter (fun S : Finset (Fin R) => S.card ≤ D),
      (S.card : ℝ) * w S := by
    convert swap_sum (fun S => S.card ≤ D) w using 1
    all_goals first | rfl | (simp only [hELd, hA]; congr!) | congr!
  have hsumB : ∑ k, EH k = ∑ S ∈ univ.filter (fun S : Finset (Fin R) => ¬ S.card ≤ D),
      (S.card : ℝ) * w S := by
    convert swap_sum (fun S => ¬ S.card ≤ D) w using 1
    all_goals first | rfl | (simp only [hEHd, hB]; congr!) | congr!
  have hsumEa : ∑ k, Ea k ≤ 1 / (2 * γ) := by
    have h1 : ∑ k, Ea k = ∑ k, EL k + ∑ k, EH k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => hCAB k w
    rw [h1, hsumA, hsumB, Finset.sum_filter_add_sum_filter_not]
    calc ∑ S : Finset (Fin R), (S.card : ℝ) * w S ≤ ∑ S : Finset (Fin R), 1 / (2 * γ) * c S := by
          apply Finset.sum_le_sum; intro S _
          simp only [hw]; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_bound1 γ hγ0 hγ1 _) (hc0 S)
      _ = 1 / (2 * γ) * ∑ S, c S := by rw [Finset.mul_sum]
      _ ≤ 1 / (2 * γ) * 1 := mul_le_mul_of_nonneg_left hEf2 (by positivity)
      _ = 1 / (2 * γ) := mul_one _
  have hsumEH : ∑ k, EH k ≤ 1 / (γ ^ 2 * D) := by
    rw [hsumB]
    calc ∑ S ∈ univ.filter (fun S : Finset (Fin R) => ¬ S.card ≤ D), (S.card : ℝ) * w S
        ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin R) => ¬ S.card ≤ D), 1 / (γ ^ 2 * D) * c S := by
          apply Finset.sum_le_sum; intro S hS
          have hS' : D < S.card := by simpa using (Finset.mem_filter.1 hS).2
          simp only [hw]; rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (hc0 S)
          refine le_trans (pow_bound2 γ hγ0 hγ1 _ (by omega)) ?_
          apply one_div_le_one_div_of_le (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hS'.le
      _ ≤ ∑ S : Finset (Fin R), 1 / (γ ^ 2 * D) * c S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun S _ _ => mul_nonneg (by positivity) (hc0 S))
      _ = 1 / (γ ^ 2 * D) * ∑ S, c S := by rw [Finset.mul_sum]
      _ ≤ 1 / (γ ^ 2 * D) * 1 := mul_le_mul_of_nonneg_left hEf2 (by positivity)
      _ = 1 / (γ ^ 2 * D) := mul_one _
  -- Bonami
  have hbon : ∀ k, cubeExp (q := 2) (fun y => Lf k y ^ 4) ≤ (2 ^ D * √(EL k)) ^ 4 := by
    intro k
    have hb := bonami D (fun j : A k => (j : Finset (Fin R))) (fun j y => esComp g j.1 y)
      (fun j => hjunta g j.1) (fun j => (Finset.mem_filter.1 j.2).2.2)
    have e : ∀ y, ∑ j : A k, esComp g j.1 y = Lf k y :=
      fun y => Finset.sum_coe_sort (A k) (fun S => esComp g S y)
    beta_reduce at hb
    simp only [e] at hb
    rw [hEL k] at hb
    calc _ ≤ _ := hb
      _ = (2 ^ D * √(EL k)) ^ 4 := by
        rw [mul_pow, show (√(EL k)) ^ 4 = (√(EL k) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (hEL0 k)]
        have h16 : ((2:ℝ) ^ D) ^ 4 = 16 ^ D := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h16]
  have hyb := hybrid ν hν0 hν1 hνp g hg Lf Hf hsplit (fun k => 2 ^ D * √(EL k)) (fun k => √(EH k))
    (fun k => √(Ea k)) (fun k => by positivity) (fun k => Real.sqrt_nonneg _)
    (fun k => Real.sqrt_nonneg _) hbon
    (fun k => by rw [hEH k, Real.sq_sqrt (hEH0 k)])
    (fun k => by rw [hEa k, Real.sq_sqrt (hEa0 k)])
  refine le_trans hyb ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · -- term1
    have hterm : ∀ k, 2 ^ D * √(EL k) * √(Ea k) * √(√(Ea k)) ≤ 2 ^ D * t0 * Ea k := by
      intro k
      have ha0 := Real.sqrt_nonneg (Ea k)
      have h1 : EL k ≤ t0 ^ 2 * √(Ea k) := by
        have hmul : EL k * EL k ≤ t0 ^ 4 * Ea k :=
          mul_le_mul (hELτ k) (hELa k) (hEL0 k) (by positivity)
        calc EL k = √(EL k * EL k) := (Real.sqrt_mul_self (hEL0 k)).symm
          _ ≤ √(t0 ^ 4 * Ea k) := Real.sqrt_le_sqrt hmul
          _ = t0 ^ 2 * √(Ea k) := by
            rw [Real.sqrt_mul (by positivity), show t0 ^ 4 = (t0 ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
      have h2 : √(EL k) ≤ t0 * √(√(Ea k)) := by
        calc √(EL k) ≤ √(t0 ^ 2 * √(Ea k)) := Real.sqrt_le_sqrt h1
          _ = t0 * √(√(Ea k)) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
      have h3 : √(√(Ea k)) * √(√(Ea k)) = √(Ea k) := Real.mul_self_sqrt ha0
      have h4 : √(Ea k) * √(Ea k) = Ea k := Real.mul_self_sqrt (hEa0 k)
      calc 2 ^ D * √(EL k) * √(Ea k) * √(√(Ea k))
          ≤ 2 ^ D * (t0 * √(√(Ea k))) * √(Ea k) * √(√(Ea k)) := by gcongr
        _ = 2 ^ D * t0 * (√(Ea k) * (√(√(Ea k)) * √(√(Ea k)))) := by ring
        _ = 2 ^ D * t0 * Ea k := by rw [h3, h4]
    calc ∑ k, 2 ^ D * √(EL k) * √(Ea k) * √(√(Ea k)) ≤ ∑ k, 2 ^ D * t0 * Ea k :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = 2 ^ D * t0 * ∑ k, Ea k := by rw [Finset.mul_sum]
      _ ≤ 2 ^ D * t0 * (1 / (2 * γ)) := mul_le_mul_of_nonneg_left hsumEa (by positivity)
      _ = 2 ^ D * t0 / (2 * γ) := by ring
  · -- term2
    calc ∑ k, √(EH k) * √(Ea k) ≤ √(∑ k, √(EH k) ^ 2) * √(∑ k, √(Ea k) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √(∑ k, EH k) * √(∑ k, Ea k) := by
          congr 2 <;> exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by simp only [hEHd, hEad]; first | exact hEH0 k | exact hEa0 k)
      _ ≤ √(1 / (γ ^ 2 * D)) * √(1 / (2 * γ)) := by
          gcongr

end NSWUGHard.MS.Mossel_pf

open NSWUGHard NSWUGHard.MS in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) (f : Cube 2 R → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i : Fin R, degInfluence (q := 2) f d i ≤ τ) →
      cubeExp (q := 2) f ^ 4 - ε ≤ ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j) := by
  obtain ⟨ν, hν0, hν1, hνp, hfac⟩ := NSWUGHard.MS.noise_factor ε hε0 hε1
  have hγ0 : 0 < ε / 54 := by positivity
  have hγ1 : ε / 54 < 1 := by linarith
  set γ := ε / 54 with hγ
  set D : ℕ := ⌈200 / (γ ^ 3 * ε ^ 2)⌉₊ + 1 with hDdef
  have hD1 : 1 ≤ D := by omega
  have hDge : 200 / (γ ^ 3 * ε ^ 2) ≤ (D : ℝ) := by
    have := Nat.le_ceil (200 / (γ ^ 3 * ε ^ 2))
    rw [hDdef]; push_cast; linarith
  set t0 : ℝ := ε * γ / (10 * 2 ^ D) with ht0
  have ht0pos : 0 < t0 := by positivity
  refine ⟨D, by omega, t0 ^ 4, by positivity, ?_⟩
  intro R f hf hinf
  have hk := Mossel_pf.key γ hγ0 hγ1 D hD1 t0 ht0pos ν hν0 hν1 hνp f hf hinf
  have hE : cubeExp (q := 2) (noiseSmooth γ f) = cubeExp (q := 2) f := by
    rw [Mossel_pf.cubeExp_eq_empty, Mossel_pf.cubeExp_eq_empty, (es_facts 2 R).2.2.2.2.2.1]
    simp
  have hX := hfac R (fun _ => f)
  have h1 : 10 * (2 ^ D * t0 / (2 * γ)) = ε / 2 := by
    rw [ht0]; field_simp
  have h2 : 10 * (√(1 / (γ ^ 2 * D)) * √(1 / (2 * γ))) ≤ ε / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hin : 1 / (γ ^ 2 * D) * (1 / (2 * γ)) ≤ (ε / 20) ^ 2 := by
      rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
      have : 200 ≤ (D : ℝ) * (γ ^ 3 * ε ^ 2) := by
        rwa [div_le_iff₀ (by positivity)] at hDge
      nlinarith
    calc 10 * √(1 / (γ ^ 2 * D) * (1 / (2 * γ))) ≤ 10 * √((ε / 20) ^ 2) := by gcongr
      _ = ε / 2 := by rw [Real.sqrt_sq (by positivity)]; ring
  rw [hE] at hk
  rw [hX]
  have h3 := abs_le.1 (le_trans hk (by nlinarith : _ ≤ ε))
  linarith [h3.1]
