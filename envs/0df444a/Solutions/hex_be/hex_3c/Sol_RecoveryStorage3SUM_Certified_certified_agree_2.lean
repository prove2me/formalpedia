-- Prove2me | solution 2 for RecoveryStorage3SUM.Certified.certified_agree
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:40:45.1567+00:00
-- url     : https://prove2.me/submissions/4a386942-5cc4-4ddd-be45-66089a2fbb45

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified

set_option autoImplicit false
open scoped BigOperators

theorem solution {A : Finset ℤ} {K L K' L' : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (run' : Attempt A K' L') (inv : Fin K → Fin L → ℕ → Option ℕ)
    (inv' : Fin K' → Fin L' → ℕ → Option ℕ) (cap cap' : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hp' : 0 < run'.p)
    (h : Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c)
    (h' : Certified A B run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c)
    (A' B' : Finset ℤ) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
      zValue A' B' run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c := by
  classical
  have discovered_subset {k l : ℕ} (run : Attempt A k l)
      (inv : Fin k → Fin l → ℕ → Option ℕ) (r : ℕ) :
      discovered B R run inv r ⊆ A := by
    intro a ha
    rw [discovered, Finset.mem_biUnion] at ha
    obtain ⟨i, _, ha⟩ := ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨j, _, ha⟩ := ha
    cases hi : inv i j r with
    | none => simp [hi] at ha
    | some x =>
      simp only [hi] at ha
      split at ha
      · cases hx : (partPairs (part (run.π i) j) B)[x]? with
        | none => simp [hx] at ha
        | some pair =>
          have hpair := List.mem_of_getElem? hx
          simp only [partPairs, List.mem_flatMap, List.mem_map, Finset.mem_sort] at hpair
          obtain ⟨z, hz, b, _, hab⟩ := hpair
          have hzA : z ∈ A := by
            obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp hz
            rw [← hz']
            exact z'.property
          simp [hx, ← hab] at ha
          simpa [ha] using hzA
      · simp at ha
  have residue_sum (p : ℕ) (hp : 0 < p) (a b : ℤ)
      (hr : residue p b = residue p ((residue p c : ℤ) - a)) :
      residue p (a + b) = residue p c := by
    let r : ℕ := residue p c
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
    have hleft := Int.emod_nonneg b (ne_of_gt hp0)
    have hright := Int.emod_nonneg ((r : ℤ) - a) (ne_of_gt hp0)
    have hcong : Int.ModEq (p : ℤ) b ((r : ℤ) - a) := by
      change b % p = ((r : ℤ) - a) % p
      change (b % p).toNat = (((r : ℤ) - a) % p).toNat at hr
      omega
    have hsum := hcong.add_left a
    rw [show a + ((r : ℤ) - a) = r by omega] at hsum
    have hrlt : (r : ℤ) < p := by
      have h0 := Int.emod_nonneg c (ne_of_gt hp0)
      have h1 := Int.emod_lt_of_pos c hp0
      change (((c % p).toNat : ℕ) : ℤ) < p
      omega
    change ((a + b) % p).toNat = r
    change (a + b) % p = (r : ℤ) % p at hsum
    rw [hsum, Int.emod_eq_of_lt (Int.natCast_nonneg r) hrlt, Int.toNat_natCast]
  have recover_subset {k l : ℕ} (run : Attempt A k l)
      (inv : Fin k → Fin l → ℕ → Option ℕ) (cap : ℕ) (hp : 0 < run.p) :
      recoverOutput B R run inv cap (residue run.p c) ⊆
        resClass A B run.p (residue run.p c) := by
    intro x hx
    have ht : x ∈ (expansion B R run inv (residue run.p c)).take cap :=
      List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
    have he := List.mem_of_mem_take ht
    simp only [expansion, List.mem_flatMap, List.mem_map, Finset.mem_sort, bucket,
      Finset.mem_filter] at he
    obtain ⟨a, ha, b, ⟨hb, hres⟩, rfl⟩ := he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨discovered_subset run inv _ ha, hb⟩,
      residue_sum run.p hp a b hres⟩
  have count_of_cert (p : ℕ) (out : Finset (ℤ × ℤ))
      (ho : out ⊆ resClass A B p (residue p c)) (hc : Certified A B p out c) :
      zValue A' B' p out c =
        (((A' ×ˢ B').filter fun x => x.1 + x.2 = c).card : ℤ) := by
    let whole := resClass A B p (residue p c)
    let square := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2
    have hcert : (∑ x ∈ whole, square x) = ∑ x ∈ out, square x := hc
    have hin : out ⊆ whole := ho
    have htotal := Finset.sum_sdiff (f := square) hin
    have hzero : (∑ x ∈ whole \ out, square x) = 0 := by omega
    have hexact {x : ℤ × ℤ} (hx : x ∈ whole) (hneq : x.1 + x.2 ≠ c) : x ∈ out := by
      by_contra hn
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => sq_nonneg (y.1 + y.2 - c))).mp hzero x (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
      change (x.1 + x.2 - c) ^ 2 = 0 at hs
      rw [pow_two] at hs
      exact hneq (sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id))
    let exactPairs := (A' ×ˢ B').filter fun x => x.1 + x.2 = c
    let congr := (A' ×ˢ B').filter fun x => residue p (x.1 + x.2) = residue p c
    have hsub : exactPairs ⊆ congr := by
      intro x hx
      obtain ⟨hxAB, hs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxAB, by rw [hs]⟩
    have herr : (out.filter fun x => x ∈ A' ×ˢ B' ∧ x.1 + x.2 ≠ c) =
        congr \ exactPairs := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxo, hxAB, hneq⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hxAB, (Finset.mem_filter.mp (ho hxo)).2⟩,
            fun hm => hneq (Finset.mem_filter.mp hm).2⟩
      · intro hx
        obtain ⟨hxc, hnot⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxAB, hr⟩ := Finset.mem_filter.mp hxc
        obtain ⟨hxa, hxb⟩ := Finset.mem_product.mp hxAB
        have hneq : x.1 + x.2 ≠ c := fun he => hnot (Finset.mem_filter.mpr ⟨hxAB, he⟩)
        exact Finset.mem_filter.mpr ⟨hexact (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hA hxa, hB hxb⟩, hr⟩) hneq, hxAB, hneq⟩
    change (congr.card : ℤ) -
      ((out.filter fun x => x ∈ A' ×ˢ B' ∧ x.1 + x.2 ≠ c).card : ℤ) = exactPairs.card
    rw [herr, Finset.card_sdiff_of_subset hsub]
    have hcard := Finset.card_le_card hsub
    omega
  rw [count_of_cert run.p _ (recover_subset run inv cap hp) h,
    count_of_cert run'.p _ (recover_subset run' inv' cap' hp') h']


