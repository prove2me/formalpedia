-- Prove2me | solution 1 for CentralStrQ.observation_8_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:44.565257+00:00
-- url     : https://prove2.me/submissions/81f787c9-b029-439a-be62-eded19f65418

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector
import Theorems.hex_4c.hex_13.Thm_CentralStrQ_lemma_8_3

set_option autoImplicit false

namespace CSQF11O
open CentralStrQ

theorem occ_append {β : Type} [DecidableEq β] (P R : List β) (a : β) :
    occurrences (P ++ R) a = occurrences P a ++ (occurrences R a).map (P.length + ·) := by
  unfold occurrences
  rw [List.length_append, ← List.range'_append, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.mem_range'] at hi
    rw [List.getElem?_append_left (by omega)]
  · rw [show 1 + 1 * P.length = P.length + 1 by omega, ← List.map_add_range', List.filter_map]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range'] at hi
    simp only [Function.comp_apply]
    rw [List.getElem?_append_right (by omega), show P.length + i - 1 - P.length = i - 1 by omega]

theorem occ_single {β : Type} [DecidableEq β] (a b : β) :
    occurrences [a] b = if a = b then [1] else [] := by
  unfold occurrences
  by_cases h : a = b <;> simp [h]

theorem length_occ {β : Type} [DecidableEq β] (b : β) : ∀ (H : List β),
    (occurrences H b).length = H.count b
  | [] => by simp [occurrences]
  | a :: H => by
    rw [show a :: H = [a] ++ H from rfl, occ_append, List.length_append, List.length_map,
      length_occ b H, occ_single, List.count_append]
    by_cases h : a = b <;> simp [h]

theorem select_mid (H R : List Bool) :
    select (H ++ [true] ++ R) (H.count true + 1) true = ((H.length + 1 : ℕ) : ℕ∞) := by
  have e : occurrences (H ++ [true] ++ R) true =
      occurrences H true ++ ((H.length + 1) :: ((occurrences R true).map (· + (H.length + 1)))) := by
    rw [List.append_assoc, occ_append, occ_append, occ_single]
    simp [List.map_map, Function.comp_def]
    intro x _; omega
  have hl := length_occ true H
  unfold select
  rw [dif_pos (by rw [e]; simp; omega)]
  congr 1
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp [hl]

variable {α : Type} [DecidableEq α]

def blk (A : List ℕ) (W : List (List α)) (i p : ℕ) : List Bool :=
  List.replicate (profile A W i (p - 1) - profile A W i p) false ++ [true]

theorem prefix_struct (A : List ℕ) (W : List (List α)) (i d : ℕ)
    (mono : ∀ p, d + 1 ≤ p → p ≤ d + (strAt W i).length - d → profile A W i p ≤ profile A W i (p - 1)) :
    ∀ k, k ≤ (strAt W i).length - d → ∃ H : List Bool,
      true :: (List.range' (d + 1) k).flatMap (blk A W i) = H ++ [true] ∧ H.count true = k ∧
        H.count false + profile A W i (d + k) = profile A W i d
  | 0, _ => ⟨[], by simp⟩
  | k + 1, hk => by
    obtain ⟨H, h1, h2, h3⟩ := prefix_struct A W i d mono k (by omega)
    have hm := mono (d + 1 + k) (by omega) (by omega)
    rw [show d + 1 + k - 1 = d + k by omega] at hm
    refine ⟨H ++ [true] ++ List.replicate (profile A W i (d + k) - profile A W i (d + 1 + k)) false,
      ?_, ?_, ?_⟩
    · rw [List.range'_concat, List.flatMap_append, ← List.cons_append, h1]
      simp [blk, show d + 1 + k - 1 = d + k by omega]
    · simp [List.count_replicate, h2]
    · simp only [List.count_append, List.count_replicate, List.count_singleton]
      simp
      rw [show d + (k + 1) = d + 1 + k by omega]
      omega

theorem obs87 (W : List (List α)) (A : List ℕ)
    (hA : A.length = W.length - 1) (d : ℕ) (hd : 1 ≤ d) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ W.length) (hdi : d ≤ (strAt W i).length) :
    (∀ p ∈ Finset.Icc d (strAt W i).length, ∃ x : ℕ,
        select (unaryProfile A W d i) (p - d + 1) true = (x : ℕ∞) ∧
        ((unaryProfile A W d i).take (x - 1)).count false + profile A W i p = profile A W i d) ∧
      (unaryProfile A W d i).count true = (strAt W i).length - d + 1 ∧
      (unaryProfile A W d i).count false + profile A W i (strAt W i).length =
        profile A W i d := by
  set L := (strAt W i).length with hL
  have mono : ∀ p, d + 1 ≤ p → p ≤ d + L - d → profile A W i p ≤ profile A W i (p - 1) := by
    intro p hp1 hp2
    have := lemma_8_3 W A hA i (p - 1) hi1 hi (by omega)
    rwa [show p - 1 + 1 = p by omega] at this
  have hU : unaryProfile A W d i = true :: (List.range' (d + 1) (L - d)).flatMap (blk A W i) := by
    unfold unaryProfile; rw [if_pos hdi]; rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [Finset.mem_Icc] at hp
    obtain ⟨H, h1, h2, h3⟩ := prefix_struct A W i d mono (p - d) (by omega)
    have hsplit : unaryProfile A W d i = H ++ [true] ++
        (List.range' (d + 1 + (p - d)) (L - d - (p - d))).flatMap (blk A W i) := by
      have e : List.range' (d + 1) (L - d) = List.range' (d + 1) (p - d) ++
          List.range' (d + 1 + (p - d)) (L - d - (p - d)) := by
        rw [show d + 1 + (p - d) = d + 1 + 1 * (p - d) by omega, List.range'_append]
        congr 1; omega
      rw [hU, e, List.flatMap_append, ← List.cons_append, h1]
    refine ⟨H.length + 1, ?_, ?_⟩
    · rw [hsplit, ← h2]; exact select_mid _ _
    · rw [hsplit, show H.length + 1 - 1 = H.length by omega, List.append_assoc,
        List.take_left' rfl, ← h3, show d + (p - d) = p by omega]
  · obtain ⟨H, h1, h2, h3⟩ := prefix_struct A W i d mono (L - d) le_rfl
    rw [hU, h1]
    simp only [List.count_append, List.count_singleton]
    refine ⟨by simp [h2], ?_⟩
    simp
    rw [← h3, show d + (L - d) = L by omega]

end CSQF11O

open CentralStrQ

theorem solution {α : Type} [DecidableEq α] (W : List (List α)) (A : List ℕ)
    (hA : A.length = W.length - 1) (d : ℕ) (hd : 1 ≤ d) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ W.length) (hdi : d ≤ (strAt W i).length) :
    (∀ p ∈ Finset.Icc d (strAt W i).length, ∃ x : ℕ,
        select (unaryProfile A W d i) (p - d + 1) true = (x : ℕ∞) ∧
        ((unaryProfile A W d i).take (x - 1)).count false + profile A W i p = profile A W i d) ∧
      (unaryProfile A W d i).count true = (strAt W i).length - d + 1 ∧
      (unaryProfile A W d i).count false + profile A W i (strAt W i).length =
        profile A W i d :=
  CSQF11O.obs87 W A hA d hd i hi1 hi hdi
