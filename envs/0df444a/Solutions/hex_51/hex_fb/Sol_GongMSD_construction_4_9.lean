-- Prove2me | solution 1 for GongMSD.construction_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T07:10:47.751256+00:00
-- url     : https://prove2.me/submissions/b9dc0f07-8b31-4dbc-8f14-191e901e7f32

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

theorem g49_two : (2 : BinField 3) = 0 := by
  have := CharP.cast_eq_zero (BinField 3) 2
  exact_mod_cast this

theorem g49_one_add_one : (1 : BinField 3) + 1 = 0 := by
  rw [one_add_one_eq_two, g49_two]

theorem g49_neg (x : BinField 3) : -x = x := by
  have h : x + x = 0 := by rw [← two_mul, g49_two, zero_mul]
  linear_combination -h

theorem g49_seven (α : BinField 3) (hα : α ^ 3 = α + 1) : α ^ 7 = 1 := by
  have h2 := g49_two
  linear_combination (α ^ 4 + α ^ 2 + α + 1) * hα + (α ^ 2 + α) * h2

theorem g49_ne0 (α : BinField 3) (hα : α ^ 3 = α + 1) : α ≠ 0 := by
  rintro rfl; simp at hα

/-- `Σ_{t<6} (α^{t+1})^e = 0` if `7 ∣ e`, else `1`. -/
theorem g49_geom (α : BinField 3) (hα : α ^ 3 = α + 1) (e : ℕ) :
    ∑ t ∈ Finset.range 6, (α ^ (t + 1)) ^ e = if 7 ∣ e then 0 else 1 := by
  have h7 := g49_seven α hα
  set β := α ^ e with hβ
  have hb7 : β ^ 7 = 1 := by rw [hβ, ← pow_mul, mul_comm, pow_mul, h7, one_pow]
  have hsum : ∑ t ∈ Finset.range 6, (α ^ (t + 1)) ^ e =
      β + β ^ 2 + β ^ 3 + β ^ 4 + β ^ 5 + β ^ 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul, hβ]
    ring_nf
  rw [hsum]
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : orderOf α = 7 := orderOf_eq_prime h7 (by
    intro h1; rw [h1] at hα; norm_num at hα
    rw [g49_two] at hα; exact one_ne_zero hα)
  have hiff : β = 1 ↔ 7 ∣ e := by rw [hβ, ← hord, orderOf_dvd_iff_pow_eq_one]
  split_ifs with hd
  · rw [hiff.2 hd]
    norm_num
    have : (6 : BinField 3) = 2 * 3 := by norm_num
    rw [this, g49_two, zero_mul]
  · have hne : β - 1 ≠ 0 := sub_ne_zero.2 (fun h => hd (hiff.1 h))
    have key : (β - 1) * (β + β ^ 2 + β ^ 3 + β ^ 4 + β ^ 5 + β ^ 6 + 1) = 0 := by
      linear_combination hb7
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hne
    · linear_combination h - g49_two

/-- The entries of (53) as a function of natural-number indices. -/
def g49E (α : BinField 3) (k a c : ℕ) : BinField 3 :=
  if a = 2 * k then 1
  else if c < 2 then (if c = 0 then 0 else 1)
  else
    let j := a / 2
    let r := a % 2
    let b := (c - 2) / 6
    let t := (c - 2) % 6
    if b < j then 1
    else if b = j then (if r = 0 then α ^ (2 * (t + 1)) else α ^ (t + 1))
    else 0

theorem g49_mat (α : BinField 3) (k : ℕ) (a : Fin (2 * k + 1)) (c : Fin (6 * k + 2)) :
    mat49 α k a c = g49E α k a.val c.val := rfl

/-- Row `a` is nonzero on block `b`. -/
def g49P (k a b : ℕ) : Prop := a = 2 * k ∨ b ≤ a / 2

instance (k a b : ℕ) : Decidable (g49P k a b) := by unfold g49P; infer_instance

/-- The exponent of row `a` on block `b`. -/
def g49w (k a b : ℕ) : ℕ :=
  if a = 2 * k then 0 else if b = a / 2 then (if a % 2 = 0 then 2 else 1) else 0

theorem g49_E0 (α : BinField 3) (k a : ℕ) : g49E α k a 0 = if a = 2 * k then 1 else 0 := by
  unfold g49E; split_ifs <;> simp_all

theorem g49_E1 (α : BinField 3) (k a : ℕ) : g49E α k a 1 = 1 := by
  unfold g49E; split_ifs <;> simp_all

theorem g49_Eblk (α : BinField 3) (k a b t : ℕ) (ht : t < 6) :
    g49E α k a (2 + 6 * b + t) = if g49P k a b then (α ^ (t + 1)) ^ (g49w k a b) else 0 := by
  have h1 : ¬ (2 + 6 * b + t < 2) := by omega
  have h2 : (2 + 6 * b + t - 2) / 6 = b := by omega
  have h3 : (2 + 6 * b + t - 2) % 6 = t := by omega
  unfold g49E g49P g49w
  simp only [h1, h2, h3, if_false]
  split_ifs <;> first | rfl | omega | simp | (rw [← pow_mul, mul_comm])

theorem g49_split (k : ℕ) (f : ℕ → BinField 3) :
    ∑ c : Fin (6 * k + 2), f c.val =
      f 0 + f 1 + ∑ b ∈ Finset.range k, ∑ t ∈ Finset.range 6, f (2 + 6 * b + t) := by
  rw [Fin.sum_univ_eq_sum_range f (6 * k + 2)]
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    rw [show 6 * (k + 1) + 2 = (6 * k + 2) + 6 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun b => ∑ t ∈ Finset.range 6, f (2 + 6 * b + t)) k]
    have : ∀ x, 6 * k + 2 + x = 2 + 6 * k + x := fun x => by ring
    simp only [this]
    ring

/-- The block term of the triple sum. -/
def g49T (k a b c bl : ℕ) : BinField 3 :=
  if g49P k a bl ∧ g49P k b bl ∧ g49P k c bl then
    (if 7 ∣ 4 * g49w k a bl + 2 * g49w k b bl + g49w k c bl then 0 else 1)
  else 0

theorem g49_sum (α : BinField 3) (hα : α ^ 3 = α + 1) (k a b c : ℕ) :
    ∑ i : Fin (6 * k + 2), 1 * g49E α k a i.val ^ 4 * g49E α k b i.val ^ 2 * g49E α k c i.val =
      (if a = 2 * k ∧ b = 2 * k ∧ c = 2 * k then 1 else 0) + 1 +
        ∑ bl ∈ Finset.range k, g49T k a b c bl := by
  rw [g49_split k (fun n => 1 * g49E α k a n ^ 4 * g49E α k b n ^ 2 * g49E α k c n)]
  simp only [g49_E0, g49_E1]
  congr 1
  · congr 1
    · split_ifs <;> simp_all
    · norm_num
  · refine Finset.sum_congr rfl fun bl _ => ?_
    rw [Finset.sum_congr rfl fun t ht => by
      rw [g49_Eblk α k a bl t (Finset.mem_range.1 ht), g49_Eblk α k b bl t (Finset.mem_range.1 ht),
        g49_Eblk α k c bl t (Finset.mem_range.1 ht)]]
    unfold g49T
    by_cases h1 : g49P k a bl <;> by_cases h2 : g49P k b bl <;> by_cases h3 : g49P k c bl <;>
      simp only [h1, h2, h3, if_true, if_false, and_true, and_false,
        zero_pow (by norm_num : (4 : ℕ) ≠ 0), zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        mul_zero, zero_mul, Finset.sum_const_zero]
    rw [← g49_geom α hα]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_mul]
    ring

theorem g49w_cases (k x bl : ℕ) :
    (g49w k x bl = 0 ∧ ¬ (x ≠ 2 * k ∧ bl = x / 2)) ∨
      (x ≠ 2 * k ∧ bl = x / 2 ∧ x % 2 = 0 ∧ g49w k x bl = 2) ∨
      (x ≠ 2 * k ∧ bl = x / 2 ∧ x % 2 = 1 ∧ g49w k x bl = 1) := by
  unfold g49w; split_ifs <;> omega

theorem g49_j (k x : ℕ) : ∃ j, (x = 2 * k ∧ j = k) ∨ (x ≠ 2 * k ∧ j = x / 2) := by
  by_cases h : x = 2 * k
  · exact ⟨k, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨x / 2, Or.inr ⟨h, rfl⟩⟩

theorem g49_val (k : ℕ) (_hk : 1 ≤ k) (a b c : ℕ) (ha : a ≤ 2 * k) (hb : b ≤ 2 * k)
    (hc : c ≤ 2 * k) :
    (if a = 2 * k ∧ b = 2 * k ∧ c = 2 * k then (1 : BinField 3) else 0) + 1 +
        ∑ bl ∈ Finset.range k, g49T k a b c bl =
      if a = b ∧ b = c ∧ a < 2 * k then 1 else 0 := by
  by_cases hall : a = 2 * k ∧ b = 2 * k ∧ c = 2 * k
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    have : ∀ bl ∈ Finset.range k, g49T k (2 * k) (2 * k) (2 * k) bl = 0 := by
      intro bl _
      unfold g49T g49P g49w
      simp
    rw [Finset.sum_eq_zero this, if_pos ⟨rfl, rfl, rfl⟩, if_neg (by omega), add_zero,
      g49_one_add_one]
  · rw [if_neg hall, zero_add]
    obtain ⟨ja, hja⟩ := g49_j k a
    obtain ⟨jb, hjb⟩ := g49_j k b
    obtain ⟨jc, hjc⟩ := g49_j k c
    have hmk : min (min ja jb) jc < k := by omega
    rw [Finset.sum_eq_single (min (min ja jb) jc)]
    · have hP : g49P k a (min (min ja jb) jc) ∧ g49P k b (min (min ja jb) jc) ∧
          g49P k c (min (min ja jb) jc) := by
        unfold g49P; omega
      unfold g49T
      rw [if_pos hP]
      have wa := g49w_cases k a (min (min ja jb) jc)
      have wb := g49w_cases k b (min (min ja jb) jc)
      have wc := g49w_cases k c (min (min ja jb) jc)
      by_cases hd : 7 ∣ 4 * g49w k a (min (min ja jb) jc) + 2 * g49w k b (min (min ja jb) jc) +
          g49w k c (min (min ja jb) jc)
      · rw [if_pos hd, if_pos (by omega), add_zero]
      · rw [if_neg hd, if_neg (by omega), g49_one_add_one]
    · intro bl hbl hne
      have hbk := Finset.mem_range.1 hbl
      unfold g49T
      by_cases hP : g49P k a bl ∧ g49P k b bl ∧ g49P k c bl
      · rw [if_pos hP]
        obtain ⟨pa, pb, pc⟩ := hP
        unfold g49P at pa pb pc
        have hle : bl ≤ ja ∧ bl ≤ jb ∧ bl ≤ jc := by omega
        have hlt : bl < ja ∧ bl < jb ∧ bl < jc := by omega
        have h0a : g49w k a bl = 0 := by have := g49w_cases k a bl; omega
        have h0b : g49w k b bl = 0 := by have := g49w_cases k b bl; omega
        have h0c : g49w k c bl = 0 := by have := g49w_cases k c bl; omega
        rw [h0a, h0b, h0c]
        simp
      · rw [if_neg hP]
    · intro h; exact absurd (Finset.mem_range.2 hmk) h

theorem g49_eq41 (α : BinField 3) (hα : α ^ 3 = α + 1) (k : ℕ) (hk : 1 ≤ k) :
    Eq41 (mat49 α k) (2 * k) := by
  intro a b c
  have hs := g49_sum α hα k a.val b.val c.val
  have hv := g49_val k hk a.val b.val c.val (by omega) (by omega) (by omega)
  simp only [g49_mat]
  rw [hs, hv]
  by_cases h : a = b ∧ b = c ∧ a.val < 2 * k
  · rw [if_pos h, if_pos ⟨by rw [h.1], by rw [h.2.1], h.2.2⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨Fin.ext h1, Fin.ext h2, h3⟩

/-- Column `2 + 6 bl + t` of a combination of the rows of (53). -/
theorem g49_col (α : BinField 3) (k : ℕ) (g : Fin (2 * k + 1) → BinField 3) (bl t : ℕ)
    (hbl : bl < k) (ht : t < 6) :
    ∑ a : Fin (2 * k + 1), g a * g49E α k a.val (2 + 6 * bl + t) =
      (∑ a : Fin (2 * k + 1), if g49P k a.val bl ∧ g49w k a.val bl = 0 then g a else 0) +
        g ⟨2 * bl, by omega⟩ * (α ^ (t + 1)) ^ 2 + g ⟨2 * bl + 1, by omega⟩ * α ^ (t + 1) := by
  have hpt : ∀ a : Fin (2 * k + 1), g a * g49E α k a.val (2 + 6 * bl + t) =
      (if g49P k a.val bl ∧ g49w k a.val bl = 0 then g a else 0) +
        (if a = ⟨2 * bl, by omega⟩ then g a * (α ^ (t + 1)) ^ 2 else 0) +
        (if a = ⟨2 * bl + 1, by omega⟩ then g a * α ^ (t + 1) else 0) := by
    intro a
    rw [g49_Eblk α k a.val bl t ht]
    have wc := g49w_cases k a.val bl
    by_cases h0 : a = ⟨2 * bl, by omega⟩
    · subst h0
      have hP : g49P k (2 * bl) bl := by unfold g49P; omega
      have hw : g49w k (2 * bl) bl = 2 := by simp only at wc; omega
      simp [hP, hw]
    · by_cases h1 : a = ⟨2 * bl + 1, by omega⟩
      · subst h1
        have hP : g49P k (2 * bl + 1) bl := by unfold g49P; omega
        have hw : g49w k (2 * bl + 1) bl = 1 := by simp only at wc; omega
        simp [hP, hw]
      · have hw : g49P k a.val bl → g49w k a.val bl = 0 := by
          intro _
          have h0' : a.val ≠ 2 * bl := fun h => h0 (Fin.ext h)
          have h1' : a.val ≠ 2 * bl + 1 := fun h => h1 (Fin.ext h)
          omega
        rw [if_neg h0, if_neg h1, add_zero, add_zero]
        by_cases hP : g49P k a.val bl
        · rw [if_pos hP, if_pos ⟨hP, hw hP⟩, hw hP, pow_zero, mul_one]
        · rw [if_neg hP, if_neg (fun h => hP h.1), mul_zero]
  rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem g49_vdm (α : BinField 3) (hα : α ^ 3 = α + 1) (C g0 g1 : BinField 3)
    (e1 : C + g0 * (α ^ 1) ^ 2 + g1 * α ^ 1 = 0) (e2 : C + g0 * (α ^ 2) ^ 2 + g1 * α ^ 2 = 0)
    (e3 : C + g0 * (α ^ 3) ^ 2 + g1 * α ^ 3 = 0) : g0 = 0 ∧ g1 = 0 := by
  have h0 := g49_ne0 α hα
  have h1 : 1 - α ≠ 0 := by
    intro h
    have : α = 1 := by linear_combination -h
    rw [this] at hα; norm_num at hα; rw [g49_two] at hα; exact one_ne_zero hα
  have h2 : 1 + α ≠ 0 := by
    intro h
    have : α = 1 := by linear_combination h - g49_two
    rw [this] at hα; norm_num at hα; rw [g49_two] at hα; exact one_ne_zero hα
  have key : g0 * (α * (1 - α)) * (α * (1 - α) * (1 + α)) * (α ^ 2 * (1 - α)) = 0 := by
    linear_combination (α - α ^ 3) * (e1 - e2) - (α - α ^ 2) * (e1 - e3)
  have hg0 : g0 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h (mul_ne_zero h0 h1)
      · exact absurd h (mul_ne_zero (mul_ne_zero h0 h1) h2)
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 h0) h1)
  refine ⟨hg0, ?_⟩
  have : g1 * (α * (1 - α)) = 0 := by linear_combination e1 - e2 - (α ^ 2 - α ^ 4) * hg0
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (mul_ne_zero h0 h1)

theorem g49_xgen (α : BinField 3) (hα : α ^ 3 = α + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat49 α k) (2 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcol : ∀ c : Fin (6 * k + 2), ∑ a, g a * g49E α k a.val c.val = 0 := by
    intro c
    have := congrFun hg c
    simpa [Finset.sum_apply, g49_mat] using this
  have hblk : ∀ bl, ∀ hbl : bl < k, g ⟨2 * bl, by omega⟩ = 0 ∧ g ⟨2 * bl + 1, by omega⟩ = 0 := by
    intro bl hbl
    have e : ∀ t, t < 6 →
        (∑ a : Fin (2 * k + 1), if g49P k a.val bl ∧ g49w k a.val bl = 0 then g a else 0) +
          g ⟨2 * bl, by omega⟩ * (α ^ (t + 1)) ^ 2 + g ⟨2 * bl + 1, by omega⟩ * α ^ (t + 1) = 0 := by
      intro t ht
      rw [← g49_col α k g bl t hbl ht]
      exact hcol ⟨2 + 6 * bl + t, by omega⟩
    exact g49_vdm α hα _ _ _ (by simpa using e 0 (by norm_num)) (by simpa using e 1 (by norm_num))
      (by simpa using e 2 (by norm_num))
  intro a
  by_cases ha : a.val < 2 * k
  · obtain ⟨b0, b1⟩ := hblk (a.val / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one a.val with h | h
    · have : a = ⟨2 * (a.val / 2), by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact b0
    · have : a = ⟨2 * (a.val / 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact b1
  · have hlast : a = ⟨2 * k, by omega⟩ := Fin.ext (by simp; omega)
    have h0 := hcol ⟨0, by omega⟩
    simp only [g49_E0] at h0
    rw [Finset.sum_eq_single ⟨2 * k, by omega⟩] at h0
    · rw [hlast]; simpa using h0
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]
    · simp

theorem g49_orth_span {n : ℕ} (v : Fin n → BinField 3) (s : Set (Fin n → BinField 3))
    (h : ∀ w ∈ s, v ⬝ᵥ w = 0) : IsOrthTo v (Submodule.span (BinField 3) s) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem g49_last (α : BinField 3) (k : ℕ) (c : Fin (6 * k + 2)) :
    mat49 α k ⟨2 * k, by omega⟩ c = 1 := by
  simp [mat49]

theorem g49_stab_mem (α : BinField 3) (k : ℕ) :
    (fun _ : Fin (6 * k + 2) => (1 : BinField 3)) ∈ stabSpace (mat49 α k) (2 * k) := by
  apply Submodule.subset_span
  exact ⟨⟨2 * k, by omega⟩, le_refl _, funext (g49_last α k)⟩

theorem g49_stab_orth (α : BinField 3) (k : ℕ) (v : Fin (6 * k + 2) → BinField 3)
    (hv : ∑ c, v c = 0) : IsOrthTo v (stabSpace (mat49 α k) (2 * k)) := by
  apply g49_orth_span
  rintro w ⟨a, ha, rfl⟩
  have haz : a.val = 2 * k := by have := a.isLt; omega
  have hrow : mat49 α k a = fun _ => 1 := by funext c; simp [mat49, haz]
  rw [hrow]
  simp only [dotProduct, mul_one]
  exact hv

theorem g49_zdist (α : BinField 3) (k : ℕ) (hk : 1 ≤ k) :
    zDistance (mat49 α k) (2 * k) = 2 := by
  unfold zDistance zDistanceOf
  apply le_antisymm
  · let v : Fin (6 * k + 2) → BinField 3 := fun c => if c.val < 2 then 1 else 0
    have hfil : (Finset.univ.filter (fun c : Fin (6 * k + 2) => c.val < 2)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rcases (by omega : c.val = 0 ∨ c.val = 1) with h' | h'
        · left; exact Fin.ext h'
        · right; exact Fin.ext h'
      · rintro (h | h) <;> subst h <;> simp
    have hcard : (Finset.univ.filter (fun c : Fin (6 * k + 2) => c.val < 2)).card = 2 := by
      rw [hfil, Finset.card_pair]; simp
    have hS : IsOrthTo v (stabSpace (mat49 α k) (2 * k)) := by
      apply g49_stab_orth
      simp only [v]
      rw [Finset.sum_boole, hcard]
      exact g49_two
    have hL : ¬ IsOrthTo v (rowSpace (mat49 α k)) := by
      intro h
      have h0 := h (mat49 α k ⟨0, by omega⟩) (Submodule.subset_span ⟨_, rfl⟩)
      rw [dotProduct, Finset.sum_eq_single ⟨1, by omega⟩] at h0
      · simp [v, mat49] at h0
      · intro c _ hc
        simp only [v, mat49]
        have : (0 : ℕ) ≠ 2 * k := by omega
        by_cases h2 : c.val < 2
        · have : c.val = 0 := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
            · omega
            · exact absurd (Fin.ext h) hc
          simp [this]; omega
        · simp [h2]
      · simp
    have hw : hammingNorm v = 2 := by
      calc hammingNorm v = (Finset.univ.filter (fun c : Fin (6 * k + 2) => c.val < 2)).card := by
            unfold hammingNorm; congr 1; ext c; simp [v]
        _ = 2 := hcard
    calc (⨅ (w : Fin (6 * k + 2) → BinField 3) (_ : IsOrthTo w (stabSpace (mat49 α k) (2 * k)))
          (_ : ¬ IsOrthTo w (rowSpace (mat49 α k))), (hammingNorm w : ℕ∞))
        ≤ (hammingNorm v : ℕ∞) := iInf₂_le_of_le v hS (iInf_le_of_le hL le_rfl)
      _ = 2 := by rw [hw]; rfl
  · refine le_iInf fun v => le_iInf fun hS => le_iInf fun hL => ?_
    by_contra hlt
    push Not at hlt
    have hlt' : hammingNorm v < 2 := by exact_mod_cast hlt
    have hsum : ∑ c, v c = 0 := by
      have := hS _ (g49_stab_mem α k)
      simpa [dotProduct] using this
    unfold hammingNorm at hlt'
    set T := Finset.univ.filter (fun c => v c ≠ 0) with hT
    have hsT : ∑ c, v c = ∑ c ∈ T, v c := by
      rw [hT, Finset.sum_filter_ne_zero]
    interval_cases hc : T.card
    · rw [Finset.card_eq_zero] at hc
      apply hL
      have hv0 : v = 0 := by
        funext c
        by_contra hne
        have : c ∈ T := by
          simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
        rw [hc] at this; simp at this
      intro w _
      simp [hv0]
    · obtain ⟨c, hc1⟩ := Finset.card_eq_one.1 hc
      rw [hsT, hc1, Finset.sum_singleton] at hsum
      have : c ∈ T := by rw [hc1]; simp
      simp [hT] at this
      exact this hsum

theorem g49_main (α : BinField 3) (hα : α ^ 3 = α + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat49 α k) (2 * k) ∧ Eq41 (mat49 α k) (2 * k) ∧
      zDistance (mat49 α k) (2 * k) = 2 :=
  ⟨g49_xgen α hα k hk, g49_eq41 α hα k hk, g49_zdist α k hk⟩

end GongMSD

open GongMSD in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat49 α k) (2 * k) ∧ Eq41 (mat49 α k) (2 * k) ∧ zDistance (mat49 α k) (2 * k) = 2 :=
  g49_main α hα k hk
