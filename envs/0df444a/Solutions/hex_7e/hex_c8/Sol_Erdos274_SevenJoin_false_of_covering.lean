-- Prove2me | solution 1 for Erdos274.SevenJoin.false_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:55:36.916364+00:00
-- url     : https://prove2.me/submissions/19f268f5-164d-4fdf-be47-51cb79af8d95

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Theorems.hex_5c.hex_14.Thm_Erdos274_SevenJoin_isAntichain_minimals
public import Theorems.hex_29.hex_59.Thm_Erdos274_SevenJoin_exists_minimals_le
public import Theorems.hex_cb.hex_a7.Thm_Erdos274_SevenJoin_up_minimals
public import Theorems.hex_36.hex_56.Thm_Erdos274_SevenJoin_up_mono
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_95.hex_75.Thm_Erdos274_DivisorWeight_W_univ_ratio
public import Theorems.hex_3b.hex_c1.Thm_Erdos274_DivisorWeight_smooth_pow
public import Theorems.hex_31.hex_28.Thm_Erdos274_DivisorWeight_vec_injOn
public import Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
public import Theorems.hex_6d.hex_c7.Thm_Erdos274_DivisorWeight_vec_pow
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_9a.hex_4b.Thm_Erdos274_SevenInstance_q_injective
public import Theorems.hex_e2.hex_45.Thm_Erdos274_SevenInstance_q_prime
public import Theorems.hex_83.hex_6b.Thm_Erdos274_SevenInstance_seven
public import Theorems.hex_89.hex_cc.Thm_Erdos274_SevenJoin_W_up_heads_family_le
public import Theorems.hex_e9.hex_83.Thm_Erdos274_SevenJoin_W_up_heads_nonUniv_le
public import Theorems.hex_ac.hex_db.Thm_Erdos274_SevenJoin_card_mul_ncard_le_of_meet
public import Theorems.hex_06.hex_d0.Thm_Erdos274_SevenJoin_injOn_vec_head_add_vec_loc
public import Theorems.hex_d8.hex_1e.Thm_Erdos274_SevenJoin_loc_dvd_card
public import Theorems.hex_2f.hex_13.Thm_Erdos274_SevenJoin_ncard_div_le
public import Theorems.hex_67.hex_fb.Thm_Erdos274_SevenJoin_not_le_of_meet
public import Theorems.hex_57.hex_2f.Thm_Erdos274_SevenJoin_w_vec_head_add_vec_loc


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.SevenJoin
theorem _root_.solution [Group.IsSolvable G] [F.Normal]
    (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, 7 ∣ loc C F j ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F j ∨
      3 ^ orderOf (3 : ZMod 7) ∣ loc C F j ∨ 5 ^ orderOf (5 : ZMod 7) ∣ loc C F j)
    (hch : ∀ j k, (loc C F j = 7 ∨ loc C F j = 2 ^ orderOf (2 : ZMod 7)) →
      ∀ δ ∈ shadow C F j, δ ∈ shadow C F k →
        7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k)
    (hsep : ∀ j k, loc C F j = 7 → loc C F k = 2 ^ orderOf (2 : ZMod 7) →
      Disjoint (shadow C F j) (shadow C F k)) : False := by
  classical
  set t := orderOf (2 : ZMod 7) with ht
  set q := SevenInstance.q
  have hq : ∀ i, (q i).Prime := SevenInstance.q_prime
  have hqi : Function.Injective q := SevenInstance.q_injective
  -- smoothness
  have hsm : Smooth q (Nat.card G) := by
    refine ⟨Nat.card_pos.ne', fun p hp ↦ ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := hG p hpp (Nat.dvd_of_mem_primeFactors hp)
    interval_cases p <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      | norm_num at hpp
  have hsml : ∀ j, Smooth q (loc C F j) := fun j ↦ hsm.of_dvd (loc_dvd_card C F j)
  -- the prime-power indices as vectors
  have e7 : vec q 7 = Pi.single 3 1 := vec_pow hq hqi 3 1
  have e8 : vec q (2 ^ t) = Pi.single 0 t := vec_pow hq hqi 0 t
  have e3 : vec q (3 ^ orderOf (3 : ZMod 7)) = Pi.single 1 (orderOf (3 : ZMod 7)) :=
    vec_pow hq hqi 1 _
  have e5 : vec q (5 ^ orderOf (5 : ZMod 7)) = Pi.single 2 (orderOf (5 : ZMod 7)) :=
    vec_pow hq hqi 2 _
  have s7 : Smooth q 7 := smooth_pow hq 3 1
  have s8 : Smooth q (2 ^ t) := smooth_pow hq 0 t
  have s3 : Smooth q (3 ^ orderOf (3 : ZMod 7)) := smooth_pow hq 1 _
  have s5 : Smooth q (5 ^ orderOf (5 : ZMod 7)) := smooth_pow hq 2 _
  -- the data
  set J := nonUniv C F with hJdef
  set hd : κ → Fin 4 → ℕ := fun j ↦ vec q (head C F j) with hhd_def
  set l : κ → Fin 4 → ℕ := fun j ↦ vec q (loc C F j) with hl_def
  have hwd : ∀ j, w (ratio q) (hd j + l j) = ((((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    w_vec_head_add_vec_loc C F hq hqi hsm
  set J7 := J.filter fun j ↦ loc C F j = 7 with hJ7
  set J8 := J.filter fun j ↦ loc C F j = 2 ^ t with hJ8
  set Ω7 : Set (G ⧸ F) := ⋃ j ∈ J7, shadow C F j with hΩ7
  set Ω8 : Set (G ⧸ F) := ⋃ j ∈ J8, shadow C F j with hΩ8
  set J78 := J.filter fun k ↦ ∃ δ ∈ Ω7 ∪ Ω8, δ ∈ shadow C F k with hJ78
  set HS := J.image hd with hHS
  set H₀ := minimals HS with hH₀
  set A := H₀.filter fun x ↦ ∃ j ∈ J7, hd j = x with hA
  set B := H₀.filter fun x ↦ ∃ j ∈ J8, hd j = x with hB
  set ν : ℝ≥0∞ := ∑ j ∈ J, w (ratio q) (hd j + l j) with hν
  set a₇ : ℝ≥0∞ := ((((Ω7.ncard : ℝ≥0) / F.index : ℝ≥0) : ℝ≥0∞)) with ha₇
  set a₈ : ℝ≥0∞ := ((((Ω8.ncard : ℝ≥0) / F.index : ℝ≥0) : ℝ≥0∞)) with ha₈
  have hWu : W (ratio q) univ = (PiN q : ℝ≥0∞) := W_univ_ratio hq
  have hmemJ : ∀ {j}, j ∈ J → ¬ F ≤ C.parts j := fun hj ↦ (Finset.mem_filter.mp hj).2
  -- a part meeting the shadow of a part in `J` is in `J`
  have hmeet : ∀ {j k δ}, j ∈ J → δ ∈ shadow C F j → δ ∈ shadow C F k → k ∈ J :=
    fun hj hδj hδk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, not_le_of_meet C F (hmemJ hj) hδj hδk⟩
  -- the ν-sum in `ℝ≥0`
  have hνsum : ∀ T : Finset κ, ∑ j ∈ T, w (ratio q) (hd j + l j) =
      ((∑ j ∈ T, ((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun T ↦ by
    rw [ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ hwd j
  -- Lemma O through the untruncated weight, for a family `T ⊆ J`
  have hLOT := W_up_heads_family_le C F hq hqi hsm
  -- `pr A + pr B ≤ ν₇₈`
  have hsepΩ : Disjoint Ω7 Ω8 := by
    rw [hΩ7, hΩ8, Set.disjoint_iUnion₂_left]
    intro j hj
    rw [Set.disjoint_iUnion₂_right]
    intro k hk
    exact hsep j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  have hJ7J : ∀ {j}, j ∈ J7 → j ∈ J := fun hj ↦ (Finset.mem_filter.mp hj).1
  have hJ8J : ∀ {j}, j ∈ J8 → j ∈ J := fun hj ↦ (Finset.mem_filter.mp hj).1
  have hΩ78 : ∀ {δ}, δ ∈ Ω7 ∪ Ω8 → ∃ j ∈ J, (loc C F j = 7 ∨ loc C F j = 2 ^ t) ∧
      δ ∈ shadow C F j := by
    intro δ hδ
    rcases hδ with hδ | hδ
    · obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
      exact ⟨j, hJ7J hj, Or.inl (Finset.mem_filter.mp hj).2, hδj⟩
    · obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
      exact ⟨j, hJ8J hj, Or.inr (Finset.mem_filter.mp hj).2, hδj⟩
  have ha : a₇ + a₈ ≤ ∑ p ∈ J78, w (ratio q) (hd p + l p) := by
    rw [hνsum, ha₇, ha₈, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, ← Nat.cast_add,
      ← Set.ncard_union_eq hsepΩ (Set.toFinite _) (Set.toFinite _)]
    refine ncard_div_le C F _ _ (card_mul_ncard_le_of_meet C F _ _ fun k δ hδ hδk ↦ ?_)
    obtain ⟨j, hj, -, hδj⟩ := hΩ78 hδ
    exact Finset.mem_filter.mpr ⟨hmeet hj hδj hδk, δ, hδ, hδk⟩
  -- the pieces of `seven`
  have hHSne : HS.Nonempty := hne.image _
  have hH₀ne : H₀.Nonempty := by
    obtain ⟨x, hx⟩ := hHSne
    obtain ⟨m, hm, -⟩ := exists_minimals_le hx
    exact ⟨m, hm⟩
  have hhd : ∀ p ∈ J, hd p ∈ up (H₀ : Set (Fin 4 → ℕ)) := by
    intro p hp
    obtain ⟨m, hm, hle⟩ := exists_minimals_le (Finset.mem_image_of_mem hd hp)
    exact ⟨m, hm, hle⟩
  have hdivl : ∀ {p} {x : ℕ} (hx : Smooth q x), vec q x ≤ l p ↔ x ∣ loc C F p :=
    fun hx ↦ vec_le_iff hx (hsml _).1
  have hCB' : ∀ p ∈ J, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p ∨
      ∃ f ∈ ({Pi.single 1 (orderOf (3 : ZMod 7)), Pi.single 2 (orderOf (5 : ZMod 7))} :
        Finset (Fin 4 → ℕ)), f ≤ l p := by
    intro p hp
    rw [← e7, ← e8, ← e3, ← e5, hdivl s7, hdivl s8]
    rcases hCB p hp with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, (hdivl s3).mpr h⟩)
    · exact Or.inr (Or.inr ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (hdivl s5).mpr h⟩)
  have h78 : ∀ p ∈ J78, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p := by
    intro p hp
    obtain ⟨-, δ, hδ, hδp⟩ := Finset.mem_filter.mp hp
    obtain ⟨j, -, hjx, hδj⟩ := hΩ78 hδ
    rw [← e7, ← e8, hdivl s7, hdivl s8]
    exact hch j p hjx δ hδj hδp
  have hinj : Set.InjOn (fun p ↦ hd p + l p) J := injOn_vec_head_add_vec_loc C F hq hqi hsm hdist
  have hA' : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 3 1 → hd p ∈ A := by
    intro p hp hH hl
    rw [← e7] at hl
    have h7 : loc C F p = 7 := vec_injOn hq hqi (hsml p) s7 hl
    exact Finset.mem_filter.mpr ⟨hH, p, Finset.mem_filter.mpr ⟨hp, h7⟩, rfl⟩
  have hB' : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 0 t → hd p ∈ B := by
    intro p hp hH hl
    rw [← e8] at hl
    have h8 : loc C F p = 2 ^ t := vec_injOn hq hqi (hsml p) s8 hl
    exact Finset.mem_filter.mpr ⟨hH, p, Finset.mem_filter.mpr ⟨hp, h8⟩, rfl⟩
  -- Lemma O for `H₀`, `A` and `B`
  have hLO : W (ratio q) (up (H₀ : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * ν := by
    have hHS : HS = (J.image (head C F)).image (vec q) := by
      rw [hHS, Finset.image_image]
      rfl
    rw [hH₀, up_minimals, hHS, hWu, hν, hνsum]
    exact W_up_heads_nonUniv_le C F hq hqi hsm
  have hsubT : ∀ (T : Finset κ) (X : Finset (Fin 4 → ℕ)), (∀ x ∈ X, ∃ j ∈ T, hd j = x) →
      W (ratio q) (up (X : Set (Fin 4 → ℕ))) ≤
        W (ratio q) (up (((T.image (head C F)).image (vec q) : Finset (Fin 4 → ℕ)) :
          Set (Fin 4 → ℕ))) := by
    intro T X hX
    refine W_mono (up_mono fun x hx ↦ ?_)
    obtain ⟨j, hj, rfl⟩ := hX x hx
    rw [Finset.coe_image, Finset.coe_image]
    exact ⟨head C F j, ⟨j, hj, rfl⟩, rfl⟩
  have hLOA : W (ratio q) (up (A : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₇ := by
    rw [hWu]
    exact (hsubT J7 A fun x hx ↦ (Finset.mem_filter.mp hx).2).trans (hLOT J7)
  have hLOB : W (ratio q) (up (B : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₈ := by
    rw [hWu]
    exact (hsubT J8 B fun x hx ↦ (Finset.mem_filter.mp hx).2).trans (hLOT J8)
  exact SevenInstance.seven (t := t) (t₃ := orderOf (3 : ZMod 7)) (t₅ := orderOf (5 : ZMod 7))
    rfl rfl rfl (isAntichain_minimals HS) hH₀ne (Finset.filter_subset _ _) hd l hhd hCB' h78
    hinj hA' hB' ν a₇ a₈ le_rfl ha hLO hLOA hLOB
end Erdos274.SevenJoin
