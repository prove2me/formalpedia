-- Prove2me | solution 1 for Lyu2026GHZDepth.pghz_test
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:36:52.334484+00:00
-- url     : https://prove2.me/submissions/39efe7d7-83b8-4562-b94a-bf93bee315fd

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LyuPG

open Finset Lyu2026GHZDepth Classical

/-- the cut string: `true` on the union of `S` -/
noncomputable def zS {N : ℕ} (S : Finset (Finset (Fin N))) : Str N := fun i => decide (∃ B ∈ S, i ∈ B)

lemma prod_pair {N : ℕ} (π : QPartition N) (φ : (B : Finset (Fin N)) → (B → Bool) → ℂ)
    (S : Finset (Finset (Fin N))) (hS : S ⊆ π.parts) :
    (∏ B ∈ π.parts, φ B (fun i => zS S i)) * ∏ B ∈ π.parts, φ B (fun i => flipStr (zS S) i) =
      (∏ B ∈ π.parts, φ B (fun i => zeroStr N i)) * ∏ B ∈ π.parts, φ B (fun i => oneStr N i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun B hB => ?_
  by_cases hBS : B ∈ S
  · have h1 : (fun i : B => zS S i) = (fun i : B => oneStr N i) := by
      funext i; simp only [zS, oneStr, decide_eq_true_eq]; exact ⟨B, hBS, i.2⟩
    have h2 : (fun i : B => flipStr (zS S) i) = (fun i : B => zeroStr N i) := by
      funext i
      have : zS S i = true := by simp only [zS, decide_eq_true_eq]; exact ⟨B, hBS, i.2⟩
      simp [flipStr, zeroStr, this]
    rw [h1, h2, mul_comm]
  · have hz : ∀ i ∈ B, zS S i = false := by
      intro i hi
      simp only [zS, decide_eq_false_iff_not, not_exists, not_and]
      intro B' hB' hiB'
      have := π.eq_of_mem_parts hB (hS hB') hi hiB'
      exact hBS (this ▸ hB')
    have h1 : (fun i : B => zS S i) = (fun i : B => zeroStr N i) := by
      funext i; rw [hz i i.2]; rfl
    have h2 : (fun i : B => flipStr (zS S) i) = (fun i : B => oneStr N i) := by
      funext i; simp only [flipStr, hz i i.2]; rfl
    rw [h1, h2]

lemma card_parts_ge {N k : ℕ} (hk : 1 ≤ k) (π : QPartition N) (hπ : ∀ B ∈ π.parts, B.card ≤ k) :
    minBlocks N k ≤ π.parts.card := by
  have h1 : N ≤ π.parts.card * k := by
    have := π.sum_card_parts
    rw [Finset.card_univ, Fintype.card_fin] at this
    have h2 : ∑ B ∈ π.parts, B.card ≤ π.parts.card * k := by
      calc ∑ B ∈ π.parts, B.card ≤ ∑ B ∈ π.parts, k := Finset.sum_le_sum hπ
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    omega
  unfold minBlocks
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have := Nat.mul_comm k π.parts.card
  omega

lemma pure_ineq {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (π : QPartition N)
    (hπ : ∀ B ∈ π.parts, B.card ≤ k) (ψ : Vec N) (hψ : IsProductOver π ψ)
    (hn : ∑ z, ‖ψ z‖ ^ 2 = 1) :
    ((2:ℝ) ^ (minBlocks N k - 1) - 1) * (2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖)) ≤
      1 - (‖ψ (zeroStr N)‖ ^ 2 + ‖ψ (oneStr N)‖ ^ 2) := by
  obtain ⟨φ, hφ⟩ := hψ
  set i0 : Fin N := ⟨0, hN⟩
  set B0 := π.part i0
  have hB0 : B0 ∈ π.parts := π.part_mem.2 (Finset.mem_univ _)
  have hi0 : i0 ∈ B0 := π.mem_part_self.2 (Finset.mem_univ _)
  set T := (π.parts.erase B0).powerset.erase ∅
  have hTsub : ∀ S ∈ T, S ⊆ π.parts := by
    intro S hS
    exact ((Finset.mem_powerset.1 (Finset.mem_of_mem_erase hS))).trans (Finset.erase_subset _ _)
  have hTB0 : ∀ S ∈ T, B0 ∉ S := by
    intro S hS h
    have := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hS) h
    simp at this
  have hTne : ∀ S ∈ T, S.Nonempty := by
    intro S hS; exact Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS)
  have hz0 : ∀ S ∈ T, zS S i0 = false := by
    intro S hS
    simp only [zS, decide_eq_false_iff_not, not_exists, not_and]
    intro B hB hiB
    have := π.eq_of_mem_parts hB0 (hTsub S hS hB) hi0 hiB
    exact hTB0 S hS (this ▸ hB)
  have hz1 : ∀ S ∈ T, ∃ i, zS S i = true := by
    intro S hS
    obtain ⟨B, hB⟩ := hTne S hS
    obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts (hTsub S hS hB)
    exact ⟨i, by simp only [zS, decide_eq_true_eq]; exact ⟨B, hB, hi⟩⟩
  have hinj : Set.InjOn zS (T : Set (Finset (Finset (Fin N)))) := by
    intro S hS S' hS' h
    have key : ∀ S S', S ∈ T → S' ∈ T → zS S = zS S' → S ⊆ S' := by
      intro S S' hS hS' h B hB
      obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts (hTsub S hS hB)
      have : zS S i = true := by simp only [zS, decide_eq_true_eq]; exact ⟨B, hB, hi⟩
      rw [h] at this
      simp only [zS, decide_eq_true_eq] at this
      obtain ⟨B', hB', hiB'⟩ := this
      have := π.eq_of_mem_parts (hTsub S hS hB) (hTsub S' hS' hB') hi hiB'
      exact this ▸ hB'
    exact Finset.Subset.antisymm (key S S' hS hS' h) (key S' S hS' hS h.symm)
  have hflipinj : Function.Injective (@flipStr N) := by
    intro a b h; funext i; have := congrFun h i; simpa [flipStr] using this
  set X := T.image zS
  set Y := T.image (fun S => flipStr (zS S))
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hzX
    obtain ⟨S', hS', h⟩ := Finset.mem_image.1 hzY
    have := congrFun h i0
    rw [hz0 S hS] at this
    simp [flipStr, hz0 S' hS'] at this
  have h0X : zeroStr N ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨S, hS, hS0⟩ := Finset.mem_image.1 h
      obtain ⟨i, hi⟩ := hz1 S hS
      have := congrFun hS0 i; rw [hi] at this; simp [zeroStr] at this
    · obtain ⟨S, hS, hS0⟩ := Finset.mem_image.1 h
      have := congrFun hS0 i0; simp [flipStr, hz0 S hS, zeroStr] at this
  have h1X : oneStr N ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨S, hS, hS0⟩ := Finset.mem_image.1 h
      have := congrFun hS0 i0; rw [hz0 S hS] at this; simp [oneStr] at this
    · obtain ⟨S, hS, hS0⟩ := Finset.mem_image.1 h
      obtain ⟨i, hi⟩ := hz1 S hS
      have := congrFun hS0 i; simp [flipStr, hi, oneStr] at this
  have h01 : zeroStr N ≠ oneStr N := by
    intro h; have := congrFun h i0; simp [zeroStr, oneStr] at this
  have hsumle : ‖ψ (zeroStr N)‖ ^ 2 + ‖ψ (oneStr N)‖ ^ 2 + ∑ z ∈ X ∪ Y, ‖ψ z‖ ^ 2 ≤ 1 := by
    rw [← hn]
    have hsub : insert (zeroStr N) (insert (oneStr N) (X ∪ Y)) ⊆ univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      (f := fun z => ‖ψ z‖ ^ 2)
    rw [Finset.sum_insert (by simp [h01, h0X]), Finset.sum_insert h1X] at this
    linarith
  have hXYsum : ∑ z ∈ X ∪ Y, ‖ψ z‖ ^ 2 =
      ∑ S ∈ T, (‖ψ (zS S)‖ ^ 2 + ‖ψ (flipStr (zS S))‖ ^ 2) := by
    rw [Finset.sum_union hXY, Finset.sum_image hinj, Finset.sum_image, Finset.sum_add_distrib]
    intro S hS S' hS' h
    exact hinj hS hS' (hflipinj h)
  have hpair : ∀ S ∈ T, 2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖) ≤
      ‖ψ (zS S)‖ ^ 2 + ‖ψ (flipStr (zS S))‖ ^ 2 := by
    intro S hS
    have e : ψ (zS S) * ψ (flipStr (zS S)) = ψ (zeroStr N) * ψ (oneStr N) := by
      rw [hφ, hφ, hφ, hφ]; exact prod_pair π φ S (hTsub S hS)
    have e' : ‖ψ (zS S)‖ * ‖ψ (flipStr (zS S))‖ = ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ := by
      rw [← norm_mul, ← norm_mul, e]
    nlinarith [sq_nonneg (‖ψ (zS S)‖ - ‖ψ (flipStr (zS S))‖)]
  have hTcard : (2:ℝ) ^ (minBlocks N k - 1) - 1 ≤ T.card := by
    have hc : T.card = 2 ^ (π.parts.card - 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
        Finset.card_erase_of_mem hB0]
    have hge := card_parts_ge hk π hπ
    have hpow : 2 ^ (minBlocks N k - 1) ≤ 2 ^ (π.parts.card - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (minBlocks N k - 1) := Nat.one_le_two_pow
    rw [hc]
    have : ((2 ^ (π.parts.card - 1) - 1 : ℕ) : ℝ) = (2:ℝ) ^ (π.parts.card - 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
    rw [this]
    have : ((2 ^ (minBlocks N k - 1) : ℕ) : ℝ) ≤ ((2 ^ (π.parts.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow
    push_cast at this
    linarith
  have hab : 0 ≤ 2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖) := by positivity
  calc ((2:ℝ) ^ (minBlocks N k - 1) - 1) * (2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖))
      ≤ T.card * (2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖)) :=
        mul_le_mul_of_nonneg_right hTcard hab
    _ = ∑ S ∈ T, 2 * (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ T, (‖ψ (zS S)‖ ^ 2 + ‖ψ (flipStr (zS S))‖ ^ 2) := Finset.sum_le_sum hpair
    _ ≤ _ := by rw [← hXYsum]; linarith

end LyuPG

namespace LyuL6

open Finset Lyu2026GHZDepth Classical Equiv MulAction
open scoped Pointwise

lemma perm_count {N : ℕ} (A T : Finset (Fin N)) :
    (univ.filter (fun g : Perm (Fin N) => g • A = T)).card * N.choose A.card ≤ N.factorial := by
  rcases (univ.filter (fun g : Perm (Fin N) => g • A = T)).eq_empty_or_nonempty with h | ⟨g0, hg0⟩
  · rw [h]; simp
  have hg0' : g0 • A = T := (Finset.mem_filter.1 hg0).2
  have h1 : (univ.filter (fun g : Perm (Fin N) => g • A = T)).card ≤
      (univ.filter (fun g : Perm (Fin N) => g • A = A)).card := by
    apply Finset.card_le_card_of_injOn (fun g => g0⁻¹ * g)
    · intro g hg
      have hg' : g • A = T := (Finset.mem_filter.1 hg).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [mul_smul, hg', ← hg0', inv_smul_smul]
    · intro g _ g' _ h
      exact mul_left_cancel h
  set A' : Set.powersetCard (Fin N) A.card := ⟨A, rfl⟩
  have : IsPretransitive (Perm (Fin N)) (Set.powersetCard (Fin N) A.card) :=
    Set.powersetCard.isPretransitive
  have h2 : (univ.filter (fun g : Perm (Fin N) => g • A = A)).card =
      Nat.card (stabilizer (Perm (Fin N)) A') := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_stabilizer_iff]
    rw [← Subtype.coe_inj, Set.powersetCard.coe_smul]
  have h3 := Subgroup.card_mul_index (stabilizer (Perm (Fin N)) A')
  rw [index_stabilizer_of_transitive, Set.powersetCard.card, Nat.card_fin, Nat.card_perm,
    Nat.card_fin] at h3
  calc _ ≤ (univ.filter (fun g : Perm (Fin N) => g • A = A)).card * N.choose A.card :=
        Nat.mul_le_mul_right _ h1
    _ = _ := by rw [h2, h3]

lemma choose_mono_half {N r t : ℕ} (hrt : r ≤ t) (ht : t ≤ N / 2) : N.choose r ≤ N.choose t := by
  induction t, hrt using Nat.le_induction with
  | base => exact le_rfl
  | succ t hrt ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_le_mid {N s a : ℕ} (hs : s ≤ a) (ha : a ≤ N - s) : N.choose s ≤ N.choose a := by
  rcases le_or_gt a (N / 2) with h | h
  · exact choose_mono_half hs h
  · have haN : a ≤ N := by omega
    rw [← Nat.choose_symm haN]
    exact choose_mono_half (by omega) (by omega)

section Setup

variable {N m k : ℕ}

/-- labelling `i ↦ i mod m` -/
def f0 (hm : 0 < m) (i : Fin N) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩

def fib (hm : 0 < m) (j : Fin m) : Finset (Fin N) := univ.filter (fun i => f0 (N := N) hm i = j)

lemma fib_card_le (hm : 0 < m) (hNk : N ≤ m * k) (j : Fin m) : (fib (N := N) hm j).card ≤ k := by
  have : (fib (N := N) hm j).card ≤ (range k).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin N => i.val / m)
    · intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul hm]
      have := i.2; rw [mul_comm] at hNk; omega
    · intro i hi i' hi' h
      have hi2 : f0 (N := N) hm i = j := by simpa [fib] using hi
      have hi2' : f0 (N := N) hm i' = j := by simpa [fib] using hi'
      have e1 := Nat.div_add_mod i.val m
      have e2 := Nat.div_add_mod i'.val m
      have hv : i.val % m = i'.val % m := by
        have := congrArg Fin.val hi2; have := congrArg Fin.val hi2'; simp only [f0] at *; omega
      apply Fin.ext
      simp only at h
      rw [← e1, ← e2, h, hv]
  simpa using this

lemma fib_card_ge (hm : 0 < m) (j : Fin m) : N / m ≤ (fib (N := N) hm j).card := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · simp [h0]
  have : (range (N / m)).card ≤ (fib (N := N) hm j).card := by
    have hb : ∀ t ∈ range (N / m), j.val + t * m < N := by
      intro t ht
      rw [Finset.mem_range] at ht
      have h1 : (t + 1) * m ≤ N / m * m := Nat.mul_le_mul_right _ ht
      have h2 := Nat.div_mul_le_self N m
      have := j.2
      nlinarith
    apply Finset.card_le_card_of_injOn
      (fun t => if h : j.val + t * m < N then (⟨j.val + t * m, h⟩ : Fin N) else ⟨0, h0⟩)
    · intro t ht
      simp only [fib, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [dif_pos (hb t ht)]
      apply Fin.ext
      simp [f0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    · intro t ht t' ht' h
      simp only at h
      rw [dif_pos (hb t ht), dif_pos (hb t' ht')] at h
      have := congrArg Fin.val h
      simp only at this
      have : t * m = t' * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm this
  simpa using this

/-- the labelled partition `π_g` -/
noncomputable def Φ (hm : 0 < m) (g : Perm (Fin N)) : QPartition N :=
  Finpartition.ofSetoid (Setoid.ker (fun i => f0 (N := N) hm (g i)))

lemma mem_part_Φ (hm : 0 < m) (g : Perm (Fin N)) (a b : Fin N) :
    b ∈ (Φ hm g).part a ↔ f0 hm (g a) = f0 hm (g b) := by
  unfold Φ
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]

lemma part_mem_Φ (hm : 0 < m) (g : Perm (Fin N)) (a : Fin N) : (Φ hm g).part a ∈ (Φ hm g).parts :=
  (Φ hm g).part_mem.2 (Finset.mem_univ _)

lemma parts_Φ (hm : 0 < m) (g : Perm (Fin N)) {B : Finset (Fin N)} (hB : B ∈ (Φ hm g).parts) :
    ∃ a, B = (Φ hm g).part a := by
  obtain ⟨a, ha⟩ := (Φ hm g).nonempty_of_mem_parts hB
  exact ⟨a, (Finpartition.part_eq_of_mem _ hB ha).symm⟩

lemma isK_Φ (hm : 2 ≤ m) (hmN : m ≤ N) (hNk : N ≤ m * k) (g : Perm (Fin N)) :
    IsKPartition k (Φ (by omega : 0 < m) g) := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · set a : Fin N := g⁻¹ ⟨0, by omega⟩
    set b : Fin N := g⁻¹ ⟨1, by omega⟩
    rw [Nat.succ_le_iff, Finset.one_lt_card]
    refine ⟨_, part_mem_Φ hm0 g a, _, part_mem_Φ hm0 g b, fun h => ?_⟩
    have hb : b ∈ (Φ hm0 g).part b := (mem_part_Φ hm0 g b b).2 rfl
    rw [← h, mem_part_Φ] at hb
    simp [a, b, f0, Nat.mod_eq_of_lt (by omega : 1 < m)] at hb
  · intro B hB
    obtain ⟨a, rfl⟩ := parts_Φ hm0 g hB
    refine le_trans ?_ (fib_card_le hm0 hNk (f0 hm0 (g a)))
    apply Finset.card_le_card_of_injOn (fun i => g i)
    · intro i hi
      simp only [Finset.mem_coe, mem_part_Φ] at hi
      simp [fib, hi]
    · intro i _ i' _ h; exact g.injective h

lemma cutIn_Φ (hm : 0 < m) (g : Perm (Fin N)) (A : Finset (Fin N)) (h : CutIn (Φ hm g) A) :
    g • A = univ.filter (fun i => f0 hm i ∈ A.image (fun a => f0 hm (g a))) := by
  ext x
  simp only [Finset.smul_finset_def, Perm.smul_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, hx⟩
    refine ⟨g⁻¹ x, ?_, by simp⟩
    have hi : g⁻¹ x ∈ (Φ hm g).part a := by
      rw [mem_part_Φ]; simpa using hx
    rcases h _ (part_mem_Φ hm g a) with h1 | h1
    · exact h1 hi
    · exact absurd ha (Finset.disjoint_left.1 h1 ((mem_part_Φ hm g a a).2 rfl))

end Setup

end LyuL6

namespace LyuPG

open Finset Lyu2026GHZDepth Classical

lemma entry {N n : ℕ} (w : Fin n → ℝ) (ψ : Fin n → Vec N) (z z' : Str N) :
    (∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) z z' = ∑ j, (w j : ℂ) * (ψ j z * star (ψ j z')) := by
  rw [Matrix.sum_apply]
  rfl

lemma dir1 {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {σ : Op N} (h : IsKProducible k σ) :
    2 * ‖σ (zeroStr N) (oneStr N)‖ * ((2:ℝ) ^ (minBlocks N k - 1) - 1) ≤
      1 - ((σ (zeroStr N) (zeroStr N)).re + (σ (oneStr N) (oneStr N)).re) := by
  obtain ⟨n, w, ψ, π, hw0, hw1, hn, hπ, hprod, rfl⟩ := h
  rw [entry, entry, entry]
  have hre : ∀ z, (∑ j, ((w j : ℝ) : ℂ) * (ψ j z * star (ψ j z))).re = ∑ j, w j * ‖ψ j z‖ ^ 2 := by
    intro z
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hre, hre]
  have hnorm : ‖∑ j, ((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖ ≤
      ∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j), norm_star]
  have hK : 0 ≤ (2:ℝ) ^ (minBlocks N k - 1) - 1 := by
    have : (1:ℝ) ≤ 2 ^ (minBlocks N k - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hpure := fun j => pure_ineq hN hk (π j) (hπ j) (ψ j) (hprod j) (hn j)
  calc 2 * ‖∑ j, ((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖ *
        ((2:ℝ) ^ (minBlocks N k - 1) - 1)
      ≤ 2 * (∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖)) *
        ((2:ℝ) ^ (minBlocks N k - 1) - 1) := by gcongr
    _ = ∑ j, w j * (((2:ℝ) ^ (minBlocks N k - 1) - 1) *
          (2 * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖))) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, w j * (1 - (‖ψ j (zeroStr N)‖ ^ 2 + ‖ψ j (oneStr N)‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpure j) (hw0 j)
    _ = _ := by
        simp only [mul_sub, mul_one, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hw1]

end LyuPG

namespace LyuPG

open Finset Lyu2026GHZDepth Classical LyuL6

section Constr

variable {N m : ℕ}

lemma fib_nonempty (hm : 0 < m) (hmN : m ≤ N) (j : Fin m) : (fib (N := N) hm j).Nonempty := by
  rw [← Finset.card_pos]
  have := fib_card_ge (N := N) hm j
  have : 1 ≤ N / m := (Nat.one_le_div_iff hm).2 hmN
  omega

lemma parts_eq (hm : 0 < m) (hmN : m ≤ N) :
    (Φ (N := N) hm 1).parts = univ.image (fib hm) := by
  have hpart : ∀ a, (Φ (N := N) hm 1).part a = fib hm (f0 hm a) := by
    intro a; ext b
    rw [mem_part_Φ]; simp [fib, eq_comm]
  ext B
  constructor
  · intro hB
    obtain ⟨a, rfl⟩ := parts_Φ hm 1 hB
    exact Finset.mem_image.2 ⟨f0 hm a, Finset.mem_univ _, (hpart a).symm⟩
  · intro hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨a, ha⟩ := fib_nonempty (N := N) hm hmN j
    have : f0 hm a = j := by simpa [fib] using ha
    rw [← this, ← hpart]
    exact part_mem_Φ hm 1 a

lemma card_parts (hm : 0 < m) (hmN : m ≤ N) : (Φ (N := N) hm 1).parts.card = m := by
  rw [parts_eq hm hmN, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j j' h
  obtain ⟨a, ha⟩ := fib_nonempty (N := N) hm hmN j
  have ha' : a ∈ fib hm j' := h ▸ ha
  have e1 : f0 hm a = j := by simpa [fib] using ha
  have e2 : f0 hm a = j' := by simpa [fib] using ha'
  rw [← e1, e2]

/-- block-constant for the fibre partition -/
lemma bc_iff (hm : 0 < m) (hmN : m ≤ N) (z : Str N) :
    (∀ B ∈ (Φ (N := N) hm 1).parts, ∀ i j : B, z i = z j) ↔
      ∃ c : Fin m → Bool, z = fun i => c (f0 hm i) := by
  rw [parts_eq hm hmN]
  constructor
  · intro h
    refine ⟨fun j => z (fib_nonempty (N := N) hm hmN j).choose, ?_⟩
    funext i
    have hi : i ∈ fib hm (f0 hm i) := by simp [fib]
    have hc := (fib_nonempty (N := N) hm hmN (f0 hm i)).choose_spec
    exact h _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) ⟨i, hi⟩ ⟨_, hc⟩
  · rintro ⟨c, rfl⟩ B hB i j
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hB
    have h1 : f0 hm i.1 = l := by simpa [fib] using i.2
    have h2 : f0 hm j.1 = l := by simpa [fib] using j.2
    simp only [h1, h2]

noncomputable def rr : ℝ := (Real.sqrt 2)⁻¹

lemma rr_sq : rr ^ 2 = 1 / 2 := by
  unfold rr; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

noncomputable def φG (B : Finset (Fin N)) (x : B → Bool) : ℂ :=
  if ∀ i j : B, x i = x j then ((rr : ℝ) : ℂ) else 0

noncomputable def ψG (hm : 0 < m) : Vec N :=
  fun z => ∏ B ∈ (Φ (N := N) hm 1).parts, φG B (fun i => z i)

lemma ψG_eq (hm : 0 < m) (hmN : m ≤ N) (z : Str N) :
    ψG (N := N) hm z = if (∃ c : Fin m → Bool, z = fun i => c (f0 hm i)) then ((rr ^ m : ℝ) : ℂ)
      else 0 := by
  unfold ψG φG
  rw [Finset.prod_ite_zero, Finset.prod_const, card_parts hm hmN]
  push_cast
  congr 1
  exact propext (bc_iff hm hmN z)

lemma ψG_norm (hm : 0 < m) (hmN : m ≤ N) : ∑ z, ‖ψG (N := N) hm z‖ ^ 2 = 1 := by
  simp only [ψG_eq hm hmN]
  have : ∀ z : Str N, ‖(if (∃ c : Fin m → Bool, z = fun i => c (f0 hm i)) then ((rr ^ m : ℝ) : ℂ)
      else 0)‖ ^ 2 = if (∃ c : Fin m → Bool, z = fun i => c (f0 hm i)) then (1/2 : ℝ) ^ m else 0 := by
    intro z
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm, pow_mul, rr_sq]
    · simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hset : univ.filter (fun z : Str N => ∃ c : Fin m → Bool, z = fun i => c (f0 hm i)) =
      univ.image (fun c : Fin m → Bool => fun i => c (f0 hm i)) := by
    ext z; simp [eq_comm]
  have hinj : Function.Injective (fun c : Fin m → Bool => fun i : Fin N => c (f0 hm i)) := by
    intro c c' h
    funext j
    obtain ⟨a, ha⟩ := fib_nonempty (N := N) hm hmN j
    have e : f0 hm a = j := by simpa [fib] using ha
    have := congrFun h a
    simpa [e] using this
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← mul_pow]; norm_num

lemma ψG_zero (hm : 0 < m) (hmN : m ≤ N) : ψG (N := N) hm (zeroStr N) = ((rr ^ m : ℝ) : ℂ) := by
  rw [ψG_eq hm hmN, if_pos ⟨fun _ => false, rfl⟩]

lemma ψG_one (hm : 0 < m) (hmN : m ≤ N) : ψG (N := N) hm (oneStr N) = ((rr ^ m : ℝ) : ℂ) := by
  rw [ψG_eq hm hmN, if_pos ⟨fun _ => true, rfl⟩]

lemma ψG_prod (hm : 0 < m) : IsProductOver (Φ (N := N) hm 1) (ψG hm) := ⟨φG, fun _ => rfl⟩

noncomputable def ev (w : Str N) : Vec N := fun z => if z = w then 1 else 0

lemma ev_prod (π : QPartition N) (w : Str N) : IsProductOver π (ev w) := by
  refine ⟨fun B x => if ∀ i : B, x i = w i then 1 else 0, fun z => ?_⟩
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  unfold ev
  congr 1
  apply propext
  constructor
  · rintro rfl B _ i; rfl
  · intro h
    funext i
    obtain ⟨B, hB, hi⟩ := π.exists_mem (Finset.mem_univ i)
    exact h B hB ⟨i, hi⟩

lemma ev_norm (w : Str N) : ∑ z, ‖ev w z‖ ^ 2 = 1 := by
  unfold ev
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end Constr

end LyuPG

namespace LyuPG

open Finset Lyu2026GHZDepth Classical LyuL6

theorem mainPG {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {P C : ℝ} (hC0 : 0 ≤ C)
    (hCP : C ≤ P) (hP1 : P ≤ 1) :
    (∃ σ : Op N, IsKProducible k σ ∧
        (σ (zeroStr N) (zeroStr N)).re + (σ (oneStr N) (oneStr N)).re = P ∧
        2 * ‖σ (zeroStr N) (oneStr N)‖ = C) ↔
      C * (2 ^ (minBlocks N k - 1) - 1) ≤ 1 - P := by
  constructor
  · rintro ⟨σ, hσ, hP, hC⟩
    have := dir1 (by omega) hk1 hσ
    rw [hP] at this; rw [← hC]; exact this
  intro h
  set m := minBlocks N k with hmdef
  have hmN : m ≤ N := by
    rw [hmdef, minBlocks]
    have : N ≤ N * k := Nat.le_mul_of_pos_right N (by omega)
    have h2 : (N + k - 1) / k < N + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [add_mul, one_mul]; omega
    omega
  have hNk : N ≤ m * k := by
    have h1 := Nat.div_add_mod (N + k - 1) k
    have h2 := Nat.mod_lt (N + k - 1) (by omega : 0 < k)
    rw [hmdef, minBlocks, mul_comm]
    generalize k * ((N + k - 1) / k) = q at h1 ⊢
    omega
  have hm2 : 2 ≤ m := by
    rw [hmdef, minBlocks, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hm0 : 0 < m := by omega
  have hpow : (2:ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  set t : ℝ := C * 2 ^ (m - 1)
  set u : ℝ := P - C
  set v : ℝ := 1 - u - t
  have ht : 0 ≤ t := by positivity
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hv : 0 ≤ v := by simp only [v, u, t]; nlinarith
  set w1 : Str N := fun i => decide (i.val = 0)
  have h01 : zeroStr N ≠ oneStr N := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [zeroStr, oneStr] at this
  have hw0 : zeroStr N ≠ w1 := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [zeroStr, w1] at this
  have hw1 : oneStr N ≠ w1 := by
    intro h; have := congrFun h ⟨1, by omega⟩; simp [oneStr, w1] at this
  set W : Fin 3 → ℝ := ![t, u, v]
  set Ψ : Fin 3 → Vec N := ![ψG (N := N) hm0, ev (zeroStr N), ev w1]
  have hrr : rr ^ m * rr ^ m = (1 / 2) ^ m := by rw [← mul_pow, ← sq, rr_sq]
  have htr : t * (1 / 2) ^ m = C / 2 := by
    simp only [t]; rw [div_pow, one_pow, hpow]; field_simp
  refine ⟨∑ j, ((W j : ℝ) : ℂ) • pureOp (Ψ j), ⟨3, W, Ψ, fun _ => Φ hm0 1, ?_, ?_, ?_, ?_, ?_, rfl⟩,
    ?_, ?_⟩
  · intro j; fin_cases j <;> simp [W, ht, hu, hv]
  · rw [Fin.sum_univ_three]; simp only [W, v]; simp; ring
  · intro j; fin_cases j
    · exact ψG_norm hm0 hmN
    · exact ev_norm _
    · exact ev_norm _
  · intro _ B hB; exact (isK_Φ hm2 hmN hNk 1).2 B hB
  · intro j; fin_cases j
    · exact ψG_prod hm0
    · exact ev_prod _ _
    · exact ev_prod _ _
  · rw [entry, entry, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [W, Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ψG_zero hm0 hmN, ψG_one hm0 hmN, ev, if_true,
      if_neg h01, if_neg h01.symm, if_neg hw0, if_neg hw1, Complex.star_def, map_one, map_zero,
      Complex.conj_ofReal, mul_one, mul_zero, add_zero]
    simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrr, htr]; ring
  · rw [entry, Fin.sum_univ_three]
    simp only [W, Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ψG_zero hm0 hmN, ψG_one hm0 hmN, ev, if_true,
      if_neg h01, if_neg h01.symm, if_neg hw0, if_neg hw1, Complex.star_def, map_one, map_zero,
      Complex.conj_ofReal, mul_one, mul_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, hrr, htr,
      Real.norm_of_nonneg (by positivity)]
    ring

end LyuPG

open Lyu2026GHZDepth Finset

theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {P C : ℝ} (hC0 : 0 ≤ C)
    (hCP : C ≤ P) (hP1 : P ≤ 1) :
    (∃ σ : Op N, IsKProducible k σ ∧
        (σ (zeroStr N) (zeroStr N)).re + (σ (oneStr N) (oneStr N)).re = P ∧
        2 * ‖σ (zeroStr N) (oneStr N)‖ = C) ↔
      C * (2 ^ (minBlocks N k - 1) - 1) ≤ 1 - P :=
  LyuPG.mainPG hN hk1 hkN hC0 hCP hP1
