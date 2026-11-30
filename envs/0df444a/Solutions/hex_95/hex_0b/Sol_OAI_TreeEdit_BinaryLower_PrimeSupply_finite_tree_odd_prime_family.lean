-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.PrimeSupply.finite_tree_odd_prime_family
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:18:00.569988+00:00
-- url     : https://prove2.me/submissions/35548edc-b7c1-4a53-bf6b-3dd23478fa27

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
open Filter Finset
open scoped Topology
theorem h49_pi_pow_lower (e C : ℕ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → C * k ^ e ≤ Nat.primeCounting (k ^ (e + 1)) := by
  let A : ℕ := (e+1)*(C+2)
  refine ⟨16*A^2 + 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by omega
  set x : ℝ := (k:ℝ) with hx
  have hx2 : (2:ℝ) ≤ x := by rw [hx]; exact_mod_cast hk2
  have hxA : (16:ℝ)*(A:ℝ)^2 ≤ x := by rw [hx]; exact_mod_cast (show 16*A^2 ≤ k by omega)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt : 4*(A:ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; nlinarith
  have hlogsq : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hl2 : (1:ℝ)/2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hkey : (A:ℝ) * Real.log x ≤ x * Real.log 2 := by
    have hA0 : (0:ℝ) ≤ A := by positivity
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have : (A:ℝ) * Real.log x ≤ (A:ℝ) * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlogsq hA0
    nlinarith
  set n : ℕ := k ^ (e+1) with hn
  have hn2 : 2 ≤ n := by
    rw [hn]; calc 2 ≤ k := hk2
      _ = k^1 := (pow_one k).symm
      _ ≤ k^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnx : (n:ℝ) = x^(e+1) := by rw [hn, hx]; push_cast; ring
  have hlogn : Real.log n = (e+1) * Real.log x := by rw [hnx, Real.log_pow]; push_cast; ring
  have hlogn0 : 0 < Real.log n := by rw [hlogn]; positivity
  have hpi := Chebyshev.pi_ge n
  have hlog1 : Real.log ((n:ℝ)+1) ≤ 2 * Real.log n := by
    have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
    rw [show (2:ℝ) * Real.log n = Real.log ((n:ℝ)^2) by rw [Real.log_pow]; push_cast; ring]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hxe : (1:ℝ) ≤ x^e := one_le_pow₀ (by linarith)
  have hgoal : (C:ℝ) * x^e ≤ ((n:ℝ) * Real.log 2 - Real.log ((n:ℝ)+1)) / Real.log n := by
    rw [le_div_iff₀ hlogn0]
    have h1 : ((C:ℝ) * x^e + 2) * Real.log n ≤ (n:ℝ) * Real.log 2 := by
      have h2 : (C:ℝ) * x^e + 2 ≤ ((C:ℝ)+2) * x^e := by nlinarith
      have hAc : (A:ℝ) = ((e:ℝ)+1)*((C:ℝ)+2) := by simp [A]
      calc ((C:ℝ) * x^e + 2) * Real.log n ≤ ((C:ℝ)+2) * x^e * Real.log n :=
            mul_le_mul_of_nonneg_right h2 hlogn0.le
        _ = x^e * ((A:ℝ) * Real.log x) := by rw [hlogn, hAc]; ring
        _ ≤ x^e * (x * Real.log 2) := mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = (n:ℝ) * Real.log 2 := by rw [hnx]; ring
    nlinarith
  have := hgoal.trans hpi
  have hcast : ((C * k^e : ℕ) : ℝ) = (C:ℝ) * x^e := by rw [hx]; push_cast; ring
  exact_mod_cast (hcast ▸ this)
theorem h49_pi_le_interval (a b : ℕ) :
    Nat.primeCounting b ≤ ((Finset.Icc a b).filter Nat.Prime).card + a := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc ((Finset.range (b+1)).filter Nat.Prime).card
      ≤ (Finset.range a ∪ (Finset.Icc a b).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : x < a
        · exact Or.inl h
        · exact Or.inr ⟨⟨by omega, by omega⟩, hx.2⟩
    _ ≤ (Finset.range a).card + ((Finset.Icc a b).filter Nat.Prime).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_range, add_comm]

theorem h49_prime_supply : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      20 * k ^ 2 ≤ ((Finset.Icc (k ^ 4) (k ^ 5)).filter Nat.Prime).card ∧
      1600 * k < ((Finset.Icc (k ^ 2) (k ^ 3)).filter Nat.Prime).card := by
  obtain ⟨a, ha⟩ := h49_pi_pow_lower 4 2
  obtain ⟨b, hb⟩ := h49_pi_pow_lower 2 2
  refine ⟨a + b + 1601, fun k hk => ⟨?_, ?_⟩⟩
  · have h1 := ha k (by omega)
    norm_num at h1
    have h2 := h49_pi_le_interval (k^4) (k^5)
    have h3 : 20 * k^2 ≤ k^4 := by
      have : 20 ≤ k^2 := by nlinarith
      calc 20 * k^2 ≤ k^2 * k^2 := Nat.mul_le_mul_right _ this
        _ = k^4 := by ring
    omega
  · have h1 := hb k (by omega)
    norm_num at h1
    have h2 := h49_pi_le_interval (k^2) (k^3)
    have h3 : 1600 * k < k^2 := by nlinarith
    omega

theorem solution :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      2 ≤ k ∧ ∃ p : (Fin k × Fin (20 * k)) ↪ ℕ,
        ∀ ji, Nat.Prime (p ji) ∧ 2 < p ji ∧ k ^ 4 ≤ p ji ∧ p ji ≤ k ^ 5 := by
  obtain ⟨k₀, hk₀⟩ := h49_prime_supply
  refine ⟨k₀ + 2, fun k hk => ⟨by omega, ?_⟩⟩
  have hc := (hk₀ k (by omega)).1
  set S := (Finset.Icc (k ^ 4) (k ^ 5)).filter Nat.Prime with hS
  have hle : k * (20 * k) ≤ S.card := by
    calc k * (20 * k) = 20 * k^2 := by ring
      _ ≤ _ := hc
  let emb : (Fin k × Fin (20 * k)) ↪ ℕ :=
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hle)).trans
      (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨emb, fun ji => ?_⟩
  have hmem : emb ji ∈ S := (S.equivFin.symm _).2
  rw [hS, Finset.mem_filter, Finset.mem_Icc] at hmem
  have h16 : 16 ≤ k^4 := by
    calc 16 = 2^4 := by norm_num
      _ ≤ k^4 := Nat.pow_le_pow_left (by omega) 4
  exact ⟨hmem.2, by omega, hmem.1.1, hmem.1.2⟩

