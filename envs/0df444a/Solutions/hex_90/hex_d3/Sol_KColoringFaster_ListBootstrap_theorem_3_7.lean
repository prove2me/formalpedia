-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:33:10.927169+00:00
-- url     : https://prove2.me/submissions/6ca56c80-e4ce-44b7-aaa2-11fb86874625

import Mathlib
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Definitions.hex_a8.hex_02.Def_KCF_TBX_4
import Definitions.hex_23.hex_a5.Def_KCF_PT_D

open Classical
open KColoringFaster.ListBootstrap KColoringFaster.TB CongruencyTU KColoringFaster.RAM

theorem tb_width (b n m L : ℕ) (hn : n ≤ b) (hm : m ≤ b) (hL : L ≤ b) :
    4 * roomT n m L < 2 ^ ((b + 8) * 2 ^ 55 + b * (b + 1) + 4 * b + 60) := by
  unfold roomT roomS
  obtain ⟨V, hV⟩ : ∃ V, V = 2 ^ b := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (b * (b + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ ((b + 8) * 2 ^ 55) := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := hV ▸ Nat.one_le_two_pow
  have hZ1 : 1 ≤ Z := hZ ▸ Nat.one_le_two_pow
  have hG1 : 1 ≤ G := hG ▸ Nat.one_le_two_pow
  have hbV : b < V := hV ▸ Nat.lt_two_pow_self
  have hnV : 2 ^ n ≤ V := hV ▸ Nat.pow_le_pow_right (by norm_num) hn
  have hnZ : (2 ^ n) ^ (m + 1) ≤ Z := by
    rw [hZ, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hn (by omega))
  have e : 2 ^ ((b + 8) * 2 ^ 55 + b * (b + 1) + 4 * b + 60) = G * Z * (V * V * V * V) * 2 ^ 60 := by
    rw [hG, hZ, hV]; simp only [pow_add]; ring
  rw [e]
  have h1 : V ≤ V * V * V * V := by
    calc V ≤ V * V := Nat.le_mul_of_pos_right _ hV1
      _ ≤ V * V * V := Nat.le_mul_of_pos_right _ hV1
      _ ≤ V * V * V * V := Nat.le_mul_of_pos_right _ hV1
  obtain ⟨V4, hV4⟩ : ∃ V4, V4 = V * V * V * V := ⟨_, rfl⟩
  rw [← hV4] at h1 ⊢
  have h2 : Z * V4 ≤ G * Z * V4 := by rw [mul_assoc G]; exact Nat.le_mul_of_pos_left _ hG1
  have h3 : Z + V4 ≤ 2 * (Z * V4) := by nlinarith
  omega

theorem solution :
    RandDecides encTwoBlock TwoBlockInstance.n (fun _ => True) TwoBlockInstance.Yes
      (fun I => (2 : ℝ) ^ I.DQ.card + (2 : ℝ) ^ I.DR.card) (expErr 1) zeroErr := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℕ, p = (Polynomial.C 8 * Polynomial.X + Polynomial.C 200) ^ 14 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℕ, q = (Polynomial.X + 8) * Polynomial.C (2 ^ 55) +
      Polynomial.X * (Polynomial.X + 1) + 4 * Polynomial.X + 60 := ⟨_, rfl⟩
  refine ⟨(mainP (PS.st MAIN).code).compile 0, p, q, fun I _ => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize (encTwoBlock I) := ⟨_, rfl⟩
  have hLb : xL I ≤ b := by rw [hb]; exact length_le_bitSize _
  have hxl := xL_ge I
  have hnp := np_le I
  have hn : I.n ≤ b := by have := Nat.le_mul_self I.n; omega
  obtain ⟨W, hW⟩ : ∃ W, W = (b + 8) * 2 ^ 55 + b * (b + 1) + 4 * b + 60 := ⟨_, rfl⟩
  have hroom : 4 * roomT I.n (np I) (xL I) < 2 ^ W := by
    rw [hW]; exact tb_width b I.n (np I) (xL I) hn (by omega) hLb
  have hmain := main_ht I hroom
  let Good : List ℤ → Prop := (· = [if I.Yes then 1 else 0])
  have hS : PSHT W (PS.st MAIN) (PreS (encTwoBlock I))
      (fun σ => ∃ out : List ℤ, out.length ≤ 1 ∧ PostS W out σ) (goodPot W Good) (fun _ => (1 : ℝ)) 0
      (MAINc I.n (np I) (SD I 1).card (SD I 0).card) := by
    apply PSHT.st _ (goodPot_inv16 W Good) (Inv16.const 1)
    intro σ0 hσ0
    refine (hmain.mono (fun σ h => h ▸ hσ0) (fun σ h => ⟨⟨_, by simp, h⟩, ?_⟩) le_rfl)
    unfold goodPot
    rw [if_pos ⟨_, h, rfl⟩]
  have hM : growL proPre (2 ^ (bitSize (encTwoBlock I) + 8)) < 2 ^ W := by
    have h := growL_le_pow proPre (2 ^ (bitSize (encTwoBlock I) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [hW, ← hb]; omega
  obtain ⟨M, hMd⟩ : ∃ M, M = 8 * b + 200 := ⟨_, rfl⟩
  have hcard := card_le_n I (SD_sub I 1)
  have hcard0 := card_le_n I (SD_sub I 0)
  have hcost := mainc_bound M I.n (np I) (SD I 1).card (SD I 0).card (xL I) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hBB : M ^ 14 * (2 ^ (SD I 1).card + 2 ^ (SD I 0).card) ≤
      budget p (encTwoBlock I) ((2 : ℝ) ^ I.DQ.card + (2 : ℝ) ^ I.DR.card) := by
    have hpe : p.eval (bitSize (encTwoBlock I)) = M ^ 14 := by
      rw [hp, hMd, ← hb]
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    unfold budget
    rw [hpe, card_SD_one, card_SD_zero]
    have key : ((M ^ 14 * (2 ^ I.DQ.card + 2 ^ I.DR.card) : ℕ) : ℝ) =
        ((M ^ 14 : ℕ) : ℝ) * ((2 : ℝ) ^ I.DQ.card + (2 : ℝ) ^ I.DR.card) := by push_cast; ring
    have h := Nat.le_ceil (((M ^ 14 : ℕ) : ℝ) * ((2 : ℝ) ^ I.DQ.card + (2 : ℝ) ^ I.DR.card))
    rw [← key] at h
    exact_mod_cast h
  have hIW : bitSize (encTwoBlock I) ≤ W := by rw [← hb, hW]; nlinarith
  have hqW : W ≤ q.eval (bitSize (encTwoBlock I)) := by
    rw [hq, ← hb, hW]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    norm_num
  have htop := top_PT (PS.st MAIN) (encTwoBlock I) W 0 _ 1 _ Good 1 q (by show 1 ≤ xL I; omega) hM hS
    (by show proCost (xL I) + 3 + _ + emCost 1 ≤ _; exact hcost.trans hBB) (Nat.zero_le _) hIW hqW
  refine ⟨htop.1, fun hY => ?_, fun hN => ?_⟩
  · have hG : Good = (· = [1]) := by funext l; simp [Good, hY]
    rw [← hG]
    have : 0 ≤ expErr 1 I.n := (Real.exp_pos _).le
    linarith [htop.2]
  · have hG : Good = (· = [0]) := by funext l; simp [Good, hN]
    rw [← hG]
    simp only [zeroErr, sub_zero]
    exact htop.2
