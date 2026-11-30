-- Prove2me | solution 1 for LefebvreVariations.perfect_code_binary_length_fifteen
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:13:02.167336+00:00
-- url     : https://prove2.me/submissions/8ce35a02-d37d-4aba-8f5e-c2eb110e0144

import Mathlib
open Matrix

/-- parity-check matrix: column `j` is the binary expansion of `j+1` -/
def Hm : Matrix (Fin 4) (Fin 15) (ZMod 2) := ![![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]
/-- systematic generator matrix; information positions `ip k` -/
def Gm : Matrix (Fin 11) (Fin 15) (ZMod 2) := ![![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], ![1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]]
def ip : Fin 11 → Fin 15 := ![2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]

lemma HG : Hm * Gmᵀ = 0 := by decide +kernel
lemma cols_ne_zero : ∀ i : Fin 15, (fun r => Hm r i) ≠ 0 := by decide +kernel
lemma cols_distinct : ∀ i j : Fin 15, i ≠ j → (fun r => Hm r i + Hm r j) ≠ 0 := by decide +kernel
lemma G_sys : ∀ k k' : Fin 11, Gm k' (ip k) = if k' = k then 1 else 0 := by decide +kernel

lemma zmod2_eq_one (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a h; decide

lemma Hm_mulVec (z : Fin 15 → ZMod 2) (r : Fin 4) :
    (Hm *ᵥ z) r = ∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0), Hm r i := by
  rw [mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ z i ≠ 0), Hm r i * z i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_filter, not_not] at hi; rw [hi.2, mul_zero]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [Finset.mem_filter] at hi; rw [zmod2_eq_one _ hi.2, mul_one]

lemma min_weight (z : Fin 15 → ZMod 2) (hz : Hm *ᵥ z = 0) (hne : z ≠ 0) :
    3 ≤ ∑ j, if z j ≠ 0 then 1 else 0 := by
  rw [← Finset.card_filter]
  set S := Finset.univ.filter (fun i => z i ≠ 0)
  by_contra hlt
  push_neg at hlt
  have hS0 : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne; funext i
    by_contra hi
    have : i ∈ S := by simpa [S] using hi
    simp [h] at this
  have hcol : (fun r => ∑ i ∈ S, Hm r i) = 0 := by
    funext r; rw [← Hm_mulVec, hz]
  rcases (show S.card = 1 ∨ S.card = 2 by have := hS0.card_pos; omega) with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    apply cols_ne_zero i
    rw [← hcol, hi]; funext r; simp
  · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.mp h2
    apply cols_distinct i j hij
    rw [← hcol, hi]; funext r; rw [Finset.sum_pair hij]

lemma enc_ker (v : Fin 11 → ZMod 2) : Hm *ᵥ (v ᵥ* Gm) = 0 := by
  rw [← mulVec_transpose, mulVec_mulVec, HG, zero_mulVec]

lemma enc_ip (v : Fin 11 → ZMod 2) (k : Fin 11) : (v ᵥ* Gm) (ip k) = v k := by
  simp only [vecMul, dotProduct, G_sys, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma enc_inj : Function.Injective (fun m : Fin 11 → ZMod 2 => m ᵥ* Gm) := by
  intro m m' h
  funext k
  have := congrFun h (ip k)
  simp only [enc_ip] at this
  exact this

theorem main :
    ∃ (C : Finset (Fin 15 → ZMod 2)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin 15 → ZMod 2)).card ≤ C.card * (1 + 15 * (2 - 1)) := by
  refine ⟨(Finset.univ : Finset (Fin 11 → ZMod 2)).image (fun m => m ᵥ* Gm), ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp hy
    have hz : Hm *ᵥ (m ᵥ* Gm - m' ᵥ* Gm) = 0 := by
      rw [mulVec_sub, enc_ker, enc_ker, sub_zero]
    have hw := min_weight _ hz (sub_ne_zero.mpr hxy)
    convert hw using 2 with i
    simp [sub_ne_zero]
  · rw [Finset.card_image_of_injective _ enc_inj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    norm_num

theorem solution :
    ∃ (C : Finset (Fin 15 → Fin 2)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin 15 → Fin 2)).card ≤ C.card * (1 + 15 * (2 - 1)) := main
