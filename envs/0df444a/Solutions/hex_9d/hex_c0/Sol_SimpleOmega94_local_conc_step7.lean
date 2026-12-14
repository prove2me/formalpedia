-- Prove2me | solution 1 for SimpleOmega94.local_conc_step7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T21:14:57.316189+00:00
-- url     : https://prove2.me/submissions/5129670b-4bba-479c-8a9b-0b515c7e55eb

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_ca.hex_79.Thm_SimpleOmega94_local_conc_step2
import Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
import Theorems.hex_92.hex_52.Thm_SimpleOmega94_local_conc_step4
import Theorems.hex_53.hex_ec.Thm_SimpleOmega94_local_conc_step5
import Theorems.hex_d1.hex_b9.Thm_SimpleOmega94_local_conc_step6
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep7

/-! ### Section 1 (Part 7a): Concrete `8 * q^2` bit-coding & Input Network Padding -/

private def bitPair (b : Bool) (i : ℕ) : Finset ℕ :=
  if b then {4 * i + 1, 4 * i + 2} else {4 * i, 4 * i + 3}

private lemma bitPair_sum (b : Bool) (i : ℕ) :
    (∑ m ∈ bitPair b i, (2 * m + 1)) = 16 * i + 8 := by
  cases b <;> simp only [bitPair, Bool.false_eq_true, ite_true, ite_false]
  · rw [Finset.sum_pair (by omega)]; omega
  · rw [Finset.sum_pair (by omega)]; omega

private lemma bitPair_disj {b₁ b₂ : Bool} {i j : ℕ} (h : i ≠ j) :
    Disjoint (bitPair b₁ i) (bitPair b₂ j) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  cases b₁ <;> cases b₂ <;> simp only [bitPair, Bool.false_eq_true, ite_true, ite_false,
    Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂ <;> omega

private lemma sum_16_add_8 (q : ℕ) : (∑ i : Fin q, (16 * i.1 + 8)) = 8 * q ^ 2 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private def encOfQ_fun (q : ℕ) (bits : Fin q → Bool) : StrictPart (8 * q ^ 2) :=
  ⟨Finset.univ.biUnion (fun i : Fin q => bitPair (bits i) i.1), by
    rw [Finset.sum_biUnion (fun i _ j _ hij => bitPair_disj (Fin.val_ne_of_ne hij))]
    have h1 : (∑ i : Fin q, ∑ m ∈ bitPair (bits i) i.1, (2 * m + 1)) =
        ∑ i : Fin q, (16 * i.1 + 8) :=
      Finset.sum_congr rfl fun i _ => bitPair_sum (bits i) i.1
    rw [h1, sum_16_add_8]⟩

private lemma encOfQ_mem_iff (q : ℕ) (bits : Fin q → Bool) (i : Fin q) :
    4 * i.1 + 1 ∈ (encOfQ_fun q bits).1 ↔ bits i = true := by
  simp only [encOfQ_fun, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hij : j = i := by
      apply Fin.ext
      cases hbj : bits j <;> simp only [hbj, bitPair, Bool.false_eq_true, ite_true, ite_false,
        Finset.mem_insert, Finset.mem_singleton] at hj <;> omega
    subst hij
    cases hbi : bits j
    · simp only [hbi, bitPair, Bool.false_eq_true, ite_false, Finset.mem_insert,
        Finset.mem_singleton] at hj; omega
    · rfl
  · intro hbi
    exact ⟨i, by simp [bitPair, hbi]⟩

private def encOfQ (q : ℕ) : (Fin q → Bool) ↪ StrictPart (8 * q ^ 2) :=
  ⟨encOfQ_fun q, fun a b h => funext fun i => by
    have hiff : a i = true ↔ b i = true := by
      rw [← encOfQ_mem_iff q a i, ← encOfQ_mem_iff q b i, h]
    cases ha : a i <;> cases hb : b i <;> simp_all⟩

private lemma encOfQ_even (q : ℕ) : (8 * q ^ 2) % 2 = 0 := by omega

private lemma encOfQ_sqrt (q : ℕ) : Nat.sqrt (8 * q ^ 2) ≤ 3 * q := by
  by_contra h; push Not at h
  have h1 := Nat.sqrt_le' (8 * q ^ 2)
  nlinarith

/-! #### Local padding table wrapper (`padTable`) -/

private def p7_padW (R w : ℕ) : ℕ := ((w + R - 1) / R) * R

private lemma p7_padW_zero (R : ℕ) (hR : 1 ≤ R) : p7_padW R 0 = 0 := by
  unfold p7_padW
  have h1 : 0 + R - 1 = R - 1 := by omega
  rw [h1, Nat.div_eq_of_lt (by omega), zero_mul]

private lemma p7_le_padW (R w : ℕ) (hR : 1 ≤ R) : w ≤ p7_padW R w := by
  unfold p7_padW
  by_cases hw : w = 0
  · subst hw; exact Nat.zero_le _
  · have hdiv := Nat.div_add_mod (w + R - 1) R
    have hmod : (w + R - 1) % R < R := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega

private lemma p7_padW_div (R w : ℕ) (hR : 1 ≤ R) : p7_padW R w / R = (w + R - 1) / R := by
  unfold p7_padW; exact Nat.mul_div_cancel _ (by omega)

private lemma p7_padW_mod (R w : ℕ) : p7_padW R w % R = 0 := by
  unfold p7_padW; exact Nat.mul_mod_left _ _

private lemma p7_padW_pos_iff (R w : ℕ) (hR : 1 ≤ R) : 0 < p7_padW R w ↔ 0 < w := by
  constructor
  · intro h; by_contra h0; push Not at h0
    have hw : w = 0 := Nat.le_zero.mp h0; rw [hw, p7_padW_zero R hR] at h; omega
  · intro h; exact lt_of_lt_of_le h (p7_le_padW R w hR)

private lemma p7_padW_div_le (R w : ℕ) (hR : 1 ≤ R) : (w + R - 1) / R ≤ w / R + 1 := by
  have h1 : w + R - 1 ≤ w + R := by omega
  calc (w + R - 1) / R ≤ (w + R) / R := Nat.div_le_div_right h1
    _ = w / R + 1 := Nat.add_div_right w (by omega)

private lemma p7_padW_le_add (R w : ℕ) (hR : 1 ≤ R) : p7_padW R w ≤ w + R := by
  unfold p7_padW
  have h1 : (w + R - 1) / R * R ≤ w + R - 1 := Nat.div_mul_le_self _ _
  omega

private def p7_prefBW {D numCols : ℕ} (bw : Fin numCols → Fin (100 * D) → ℕ)
    (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
  ∑ cs ∈ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
    cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1), bw cs.1 cs.2

private lemma p7_pref_add_le {D numCols : ℕ} (bw : Fin numCols → Fin (100 * D) → ℕ)
    (c' : Fin numCols) (j : Fin (100 * D)) :
    p7_prefBW bw c' j + bw c' j ≤ ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k := by
  unfold p7_prefBW
  have hnot : (c', j) ∉ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
      cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1) := by simp
  have hsub : insert (c', j) (Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
      cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1)) ⊆ Finset.univ := Finset.subset_univ _
  calc (∑ cs ∈ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1), bw cs.1 cs.2) + bw c' j
      = ∑ cs ∈ insert (c', j) (Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1)), bw cs.1 cs.2 := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ cs : Fin numCols × Fin (100 * D), bw cs.1 cs.2 :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k := by
        rw [Fintype.sum_prod_type]

private lemma p7_find_slot {D numCols : ℕ} (hD : 1 ≤ D) (bw : Fin numCols → Fin (100 * D) → ℕ)
    (p : ℕ) (hp : p < ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k) :
    ∃ (c' : Fin numCols) (j : Fin (100 * D)),
      p7_prefBW bw c' j ≤ p ∧ p < p7_prefBW bw c' j + bw c' j := by
  let S := Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
    p < p7_prefBW bw cs.1 cs.2 + bw cs.1 cs.2)
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ cs : Fin numCols × Fin (100 * D), p7_prefBW bw cs.1 cs.2 + bw cs.1 cs.2 ≤ p := by
      intro cs
      by_contra hlt; push Not at hlt
      have hmem : cs ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hne] at hmem; exact Finset.notMem_empty _ hmem
    have hpos : 0 < ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k := Nat.zero_lt_of_lt hp
    have hnc : 0 < numCols := by
      by_contra h0; push Not at h0
      have hnc0 : numCols = 0 := Nat.le_zero.mp h0
      subst hnc0; simp at hpos
    let last : Fin numCols × Fin (100 * D) := (⟨numCols - 1, by omega⟩, ⟨100 * D - 1, by omega⟩)
    have hlast_eq : p7_prefBW bw last.1 last.2 + bw last.1 last.2 =
        ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k := by
      have hfilt : insert last (Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < last.1.1 * (100 * D) + last.2.1)) = Finset.univ := by
        ext cs; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases heq : cs = last
        · exact Or.inl heq
        · right
          have hlt1 : cs.1.1 ≤ numCols - 1 := by have := cs.1.2; omega
          have hlt2 : cs.2.1 ≤ 100 * D - 1 := by have := cs.2.2; omega
          have hne_pair : cs.1.1 ≠ numCols - 1 ∨ cs.2.1 ≠ 100 * D - 1 := by
            by_contra hboth; push Not at hboth
            exact heq (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
          dsimp only [last]
          rcases hne_pair with h1 | h2
          · have h1' : cs.1.1 + 1 ≤ numCols - 1 := by omega
            have hmul : (cs.1.1 + 1) * (100 * D) ≤ (numCols - 1) * (100 * D) :=
              Nat.mul_le_mul_right _ h1'
            have hcs2 := cs.2.2
            nlinarith
          · have hmul : cs.1.1 * (100 * D) ≤ (numCols - 1) * (100 * D) :=
              Nat.mul_le_mul_right _ hlt1
            omega
      have hnot : last ∉ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < last.1.1 * (100 * D) + last.2.1) := by simp
      calc p7_prefBW bw last.1 last.2 + bw last.1 last.2
          = ∑ cs ∈ insert last (Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
              cs.1.1 * (100 * D) + cs.2.1 < last.1.1 * (100 * D) + last.2.1)), bw cs.1 cs.2 := by
            unfold p7_prefBW; rw [Finset.sum_insert hnot, add_comm]
        _ = ∑ cs : Fin numCols × Fin (100 * D), bw cs.1 cs.2 := by rw [hfilt]
        _ = ∑ c : Fin numCols, ∑ k : Fin (100 * D), bw c k := Fintype.sum_prod_type _
    have := hall last; omega
  let key : Fin numCols × Fin (100 * D) → ℕ := fun cs => cs.1.1 * (100 * D) + cs.2.1
  have hkey_inj : Function.Injective key := by
    intro a b hab
    have ha := a.2.2; have hb := b.2.2
    have h1 : a.1.1 = b.1.1 := by
      have := congrArg (· / (100 * D)) hab
      simp only [key] at this
      rw [mul_comm a.1.1 (100 * D), mul_comm b.1.1 (100 * D),
        Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at this; omega
    have h2 : a.2.1 = b.2.1 := by simp only [key, h1] at hab; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  obtain ⟨cs, hcs_mem, hcs_min⟩ := Finset.exists_min_image S key hS_ne
  refine ⟨cs.1, cs.2, ?_, (Finset.mem_filter.mp hcs_mem).2⟩
  by_contra hlt; push Not at hlt
  -- `p < p7_prefBW bw cs.1 cs.2`: find the largest element before `cs`!
  let B := Finset.univ.filter (fun x : Fin numCols × Fin (100 * D) => key x < key cs)
  have hB_ne : B.Nonempty := by
    by_contra hbe; rw [Finset.not_nonempty_iff_eq_empty] at hbe
    have : p7_prefBW bw cs.1 cs.2 = 0 := by unfold p7_prefBW; change ∑ x ∈ B, _ = 0; rw [hbe]; simp
    omega
  obtain ⟨prev, hprev_B, hprev_max⟩ := Finset.exists_max_image B key hB_ne
  have hprev_lt : key prev < key cs := (Finset.mem_filter.mp hprev_B).2
  have hprev_notS : prev ∉ S := fun hps => by have := hcs_min prev hps; omega
  have hprev_le : p7_prefBW bw prev.1 prev.2 + bw prev.1 prev.2 ≤ p := by
    by_contra hgt; push Not at hgt
    exact hprev_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hB_eq : B = insert prev (Finset.univ.filter (fun x => key x < key prev)) := by
    ext x; simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hle := hprev_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (hkey_inj heq)
      · exact Or.inr hlt'
    · rintro (rfl | hx)
      · exact hprev_lt
      · exact lt_trans hx hprev_lt
  have hnot_prev : prev ∉ Finset.univ.filter (fun x => key x < key prev) := by simp
  have hsum_eq : p7_prefBW bw cs.1 cs.2 = p7_prefBW bw prev.1 prev.2 + bw prev.1 prev.2 := by
    unfold p7_prefBW
    change (∑ x ∈ B, bw x.1 x.2) = _
    rw [hB_eq, Finset.sum_insert hnot_prev, add_comm]
  omega

private lemma p7_find_slot_unique {D numCols : ℕ} (bw : Fin numCols → Fin (100 * D) → ℕ)
    (c₁ c₂ : Fin numCols) (j₁ j₂ : Fin (100 * D)) (p : ℕ)
    (h1a : p7_prefBW bw c₁ j₁ ≤ p) (h1b : p < p7_prefBW bw c₁ j₁ + bw c₁ j₁)
    (h2a : p7_prefBW bw c₂ j₂ ≤ p) (h2b : p < p7_prefBW bw c₂ j₂ + bw c₂ j₂) :
    c₁ = c₂ ∧ j₁ = j₂ := by
  let key : Fin numCols × Fin (100 * D) → ℕ := fun cs => cs.1.1 * (100 * D) + cs.2.1
  have hlt_imp : ∀ a b : Fin numCols × Fin (100 * D), key a < key b →
      p7_prefBW bw a.1 a.2 + bw a.1 a.2 ≤ p7_prefBW bw b.1 b.2 := by
    intro a b hab
    unfold p7_prefBW
    have hnot : a ∉ Finset.univ.filter (fun cs => key cs < key a) := by simp
    have hsub : insert a (Finset.univ.filter (fun cs => key cs < key a)) ⊆
        Finset.univ.filter (fun cs => key cs < key b) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      · exact hab
      · exact lt_trans hx hab
    calc (∑ cs ∈ Finset.univ.filter (fun cs => key cs < key a), bw cs.1 cs.2) + bw a.1 a.2
        = ∑ cs ∈ insert a (Finset.univ.filter (fun cs => key cs < key a)), bw cs.1 cs.2 := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ cs ∈ Finset.univ.filter (fun cs => key cs < key b), bw cs.1 cs.2 :=
          Finset.sum_le_sum_of_subset hsub
  rcases lt_trichotomy (key (c₁, j₁)) (key (c₂, j₂)) with hlt | heq | hgt
  · have h := hlt_imp (c₁, j₁) (c₂, j₂) hlt; dsimp only at h; omega
  · have hDpos : 0 < 100 * D := lt_of_le_of_lt (Nat.zero_le _) j₁.2
    have hc : c₁.1 = c₂.1 := by
      have := congrArg (· / (100 * D)) heq
      simp only [key] at this
      rw [mul_comm c₁.1 (100 * D), mul_comm c₂.1 (100 * D),
        Nat.mul_add_div hDpos, Nat.mul_add_div hDpos,
        Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at this; omega
    have hj : j₁.1 = j₂.1 := by simp only [key, hc] at heq; omega
    exact ⟨Fin.ext hc, Fin.ext hj⟩
  · have h := hlt_imp (c₂, j₂) (c₁, j₁) hgt; dsimp only at h; omega

private noncomputable def p7_padTable (D numCols : ℕ) (hD : 1 ≤ D)
    (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
    (myBW : Fin numCols → Fin (100 * D) → ℕ)
    (tab : (Fin myDeg → Bool) → K)
    (bits : Fin (myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
      ((myBW c' j + R - 1) / R) * R) → Bool) : K :=
  let padBW : Fin numCols → Fin (100 * D) → ℕ := fun c' j => ((myBW c' j + R - 1) / R) * R
  if hok : myDeg = myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j ∧
      (∀ (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ) (hk : k < padBW c' j),
        myBW c' j ≤ k →
        bits ⟨myExtDeg + p7_prefBW padBW c' j + k, by
          have h1 := p7_pref_add_le padBW c' j
          dsimp only [padBW] at h1 hk ⊢; omega⟩ = false) ∧
      (∀ c' j, myBW c' j ≤ padBW c' j) then
    tab (fun p =>
      if hp : p.1 < myExtDeg then
        bits ⟨p.1, by omega⟩
      else
        let q := p.1 - myExtDeg
        have hq : q < ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j := by
          have := p.2; omega
        let hex := p7_find_slot hD myBW q hq
        let c' := Classical.choose hex
        let j := Classical.choose (Classical.choose_spec hex)
        have hspec : p7_prefBW myBW c' j ≤ q ∧ q < p7_prefBW myBW c' j + myBW c' j :=
          Classical.choose_spec (Classical.choose_spec hex)
        let k := q - p7_prefBW myBW c' j
        bits ⟨myExtDeg + p7_prefBW padBW c' j + k, by
          have h1 := p7_pref_add_le padBW c' j
          have h2 := hok.2.2 c' j
          have h3 : k < myBW c' j := by dsimp only [k]; omega
          dsimp only [padBW] at h1 h2 ⊢; omega⟩)
  else 0

private lemma p7_padTable_eval {D numCols : ℕ} (hD : 1 ≤ D)
    (K : Type) [Field K] (R myDeg myExtDeg : ℕ) (hR : 1 ≤ R)
    (myBW : Fin numCols → Fin (100 * D) → ℕ)
    (hDeg : myDeg = myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j)
    (tab : (Fin myDeg → Bool) → K)
    (bits : Fin (myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
      ((myBW c' j + R - 1) / R) * R) → Bool)
    (origBits : Fin myDeg → Bool)
    (hExtAgree : ∀ (p : Fin myDeg) (hp : p.1 < myExtDeg),
      bits ⟨p.1, by omega⟩ = origBits p)
    (hIntAgree : ∀ (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ) (hk : k < myBW c' j),
      bits ⟨myExtDeg + p7_prefBW (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j + k, by
        have h1 := p7_pref_add_le (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j
        have h2 := p7_le_padW R (myBW c' j) hR
        unfold p7_padW at h2; omega⟩ =
      origBits ⟨myExtDeg + p7_prefBW myBW c' j + k, by
        have h1 := p7_pref_add_le myBW c' j; omega⟩) :
    p7_padTable D numCols hD K R myDeg myExtDeg myBW tab bits =
      if ∀ (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ) (hk : k < ((myBW c' j + R - 1) / R) * R),
          myBW c' j ≤ k →
          bits ⟨myExtDeg + p7_prefBW (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j + k, by
            have := p7_pref_add_le (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j; omega⟩ = false
      then tab origBits else 0 := by
  unfold p7_padTable
  have hle : ∀ c' j, myBW c' j ≤ ((myBW c' j + R - 1) / R) * R := fun c' j => p7_le_padW R (myBW c' j) hR
  by_cases hpad : ∀ (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ) (hk : k < ((myBW c' j + R - 1) / R) * R),
      myBW c' j ≤ k →
      bits ⟨myExtDeg + p7_prefBW (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j + k, by
        have := p7_pref_add_le (fun c'' j'' => ((myBW c'' j'' + R - 1) / R) * R) c' j; omega⟩ = false
  · rw [dif_pos ⟨hDeg, hpad, hle⟩, if_pos hpad]
    congr 1; funext p
    by_cases hp : p.1 < myExtDeg
    · rw [dif_pos hp]; exact hExtAgree p hp
    · rw [dif_neg hp]
      dsimp only
      let q := p.1 - myExtDeg
      have hq : q < ∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j := by have := p.2; omega
      let hex := p7_find_slot hD myBW q hq
      let c' := Classical.choose hex
      let j := Classical.choose (Classical.choose_spec hex)
      have hspec : p7_prefBW myBW c' j ≤ q ∧ q < p7_prefBW myBW c' j + myBW c' j :=
        Classical.choose_spec (Classical.choose_spec hex)
      let k := q - p7_prefBW myBW c' j
      have hk : k < myBW c' j := by dsimp only [k]; omega
      have h1 := hIntAgree c' j k hk
      have hp_eq : (⟨myExtDeg + p7_prefBW myBW c' j + k, by
          have := p7_pref_add_le myBW c' j; omega⟩ : Fin myDeg) = p := by
        apply Fin.ext; dsimp only [k, q]; omega
      rw [hp_eq] at h1
      exact h1
  · rw [dif_neg (fun h => hpad h.2.1), if_neg hpad]

/-! #### Padding network construction + initial energy bounds (`part7a_pad`) -/

private lemma p7_sum_bwLoc_eq' {D numCols numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (v : Fin numVerts) (P : Fin numCols × Fin (100 * D) → Prop) :
    (∑ cs ∈ Finset.univ.filter P,
      f (match (@dite _ (∃ h' : Fin numHost, (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = cs.1)
          (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
        | none => 0
        | some h' => match (@dite _ (∃ w : Fin numVerts, hostOf w = h' ∧ locIdx w = cs.2)
            (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
          | none => 0
          | some u => inBundleW v u)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin numVerts => P (col (hostOf u), locIdx u)),
        f (inBundleW v u) := by
  let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
    @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
      (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
  let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
    @dite _ (∃ w : Fin numVerts, hostOf w = h ∧ locIdx w = i)
      (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)
  let bwLoc (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
    match nbrOf (hostOf v) c' with
    | none => 0
    | some h' => match vertAt h' j with
      | none => 0
      | some u => inBundleW v u
  change (∑ cs ∈ Finset.univ.filter P, f (bwLoc cs.1 cs.2)) = _
  have hnbr_uniq : ∀ (h h₁ h₂ : Fin numHost),
      (h₁ = h ∨ adj h h₁ = true) → (h₂ = h ∨ adj h h₂ = true) → col h₁ = col h₂ → h₁ = h₂ := by
    intro h h₁ h₂ hh₁ hh₂ hc
    by_contra hne
    apply hcol h₁ h₂ hne _ hc
    rcases hh₁ with rfl | h1
    · rcases hh₂ with rfl | h2; exact (hne rfl).elim; exact Or.inl h2
    · rcases hh₂ with rfl | h2; exact Or.inl (hadj_symm _ _ ▸ h1); exact Or.inr ⟨h, hadj_symm _ _ ▸ h1, h2⟩
  have hnbr_eq : ∀ u, (hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true) →
      nbrOf (hostOf v) (col (hostOf u)) = some (hostOf u) := by
    intro u hu
    have hex : ∃ h', (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = col (hostOf u) := ⟨hostOf u, hu, rfl⟩
    dsimp only [nbrOf]; rw [dif_pos hex]; congr 1
    exact hnbr_uniq (hostOf v) _ (hostOf u) (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
  have hvert_eq : ∀ u, vertAt (hostOf u) (locIdx u) = some u := by
    intro u
    have hex : ∃ w, hostOf w = hostOf u ∧ locIdx w = locIdx u := ⟨u, rfl, rfl⟩
    dsimp only [vertAt]; rw [dif_pos hex]; congr 1
    exact hloc_inj _ u (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  have hL : (∑ cs ∈ Finset.univ.filter P, f (bwLoc cs.1 cs.2)) =
      ∑ cs ∈ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) => P cs ∧ 0 < bwLoc cs.1 cs.2),
        f (bwLoc cs.1 cs.2) := by
    symm; refine Finset.sum_subset (fun x hx => by simp_all) fun x hx hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
    have h0 : bwLoc x.1 x.2 = 0 := Nat.eq_zero_of_not_pos (fun hpos => hnot ⟨hx, hpos⟩)
    rw [h0, hf0]
  have hR : (∑ u ∈ Finset.univ.filter (fun u : Fin numVerts => P (col (hostOf u), locIdx u)),
        f (inBundleW v u)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin numVerts => P (col (hostOf u), locIdx u) ∧ 0 < inBundleW v u),
        f (inBundleW v u) := by
    symm; refine Finset.sum_subset (fun x hx => by simp_all) fun x hx hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
    have h0 : inBundleW v x = 0 := Nat.eq_zero_of_not_pos (fun hpos => hnot ⟨hx, hpos⟩)
    rw [h0, hf0]
  rw [hL, hR]
  symm
  refine Finset.sum_nbij (fun u => (col (hostOf u), locIdx u)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hu.2 with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2
    refine ⟨hu.1, ?_⟩
    dsimp only [bwLoc]; rw [hnbr_eq u hadj_u]; dsimp only; rw [hvert_eq u]; exact hu.2
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have h1 : hostOf u₁ = hostOf v ∨ adj (hostOf v) (hostOf u₁) = true := by
      rcases hbw_adj v u₁ hu₁.2 with h | h; exact Or.inl h.symm; exact Or.inr h
    have h2 : hostOf u₂ = hostOf v ∨ adj (hostOf v) (hostOf u₂) = true := by
      rcases hbw_adj v u₂ hu₂.2 with h | h; exact Or.inl h.symm; exact Or.inr h
    have hc : col (hostOf u₁) = col (hostOf u₂) := congrArg Prod.fst heq
    have hl : locIdx u₁ = locIdx u₂ := congrArg Prod.snd heq
    exact hloc_inj u₁ u₂ (hnbr_uniq (hostOf v) _ _ h1 h2 hc) hl
  · intro cs hcs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    have hbw_pos := hcs.2
    dsimp only [bwLoc] at hbw_pos
    cases hn : nbrOf (hostOf v) cs.1 with
    | none => simp only [hn] at hbw_pos; omega
    | some h' =>
      simp only [hn] at hbw_pos
      cases hv' : vertAt h' cs.2 with
      | none => simp only [hv'] at hbw_pos; omega
      | some u =>
        simp only [hv'] at hbw_pos
        dsimp only [nbrOf] at hn; split_ifs at hn with hex1
        · have hh' := Option.some.inj hn; subst hh'
          have hs1 := Classical.choose_spec hex1
          dsimp only [vertAt] at hv'; split_ifs at hv' with hex2
          have hu := Option.some.inj hv'; subst hu
          have hs2 := Classical.choose_spec hex2
          refine ⟨Classical.choose hex2, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbw_pos⟩),
            Prod.ext (by dsimp only; rw [hs2.1, hs1.2]) hs2.2⟩
          rw [hs2.1, hs1.2, hs2.2]; exact hcs.1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hadj_u : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hu.2 with h1 | h2; exact Or.inl h1.symm; exact Or.inr h2
    dsimp only [bwLoc]; rw [hnbr_eq u hadj_u]; dsimp only; rw [hvert_eq u]

private lemma p7_sum_bwLoc_pref {D numCols numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool) (hadj_symm : ∀ u v, adj u v = adj v u)
    (col : Fin numHost → Fin numCols)
    (hcol : ∀ u v, u ≠ v → (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hostOf : Fin numVerts → Fin numHost) (locIdx : Fin numVerts → Fin (100 * D))
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hloc_inj : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) :
    p7_prefBW (fun c'' j'' =>
      f (match (@dite _ (∃ h' : Fin numHost, (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = c'')
          (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
        | none => 0
        | some h' => match (@dite _ (∃ w : Fin numVerts, hostOf w = h' ∧ locIdx w = j'')
            (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
          | none => 0
          | some u => inBundleW v u)) c' j =
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin numVerts =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < c'.1 * (100 * D) + j.1),
        f (inBundleW v u') := by
  have h := p7_sum_bwLoc_eq' adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
    f hf0 v (fun cs => cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1)
  let g : Fin numCols → Fin (100 * D) → ℕ := fun c'' j'' =>
    f (match (@dite _ (∃ h' : Fin numHost, (h' = hostOf v ∨ adj (hostOf v) h' = true) ∧ col h' = c'')
        (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
      | none => 0
      | some h' => match (@dite _ (∃ w : Fin numVerts, hostOf w = h' ∧ locIdx w = j'')
          (Classical.propDecidable _) (fun hex => some (Classical.choose hex)) (fun _ => none)) with
        | none => 0
        | some u => inBundleW v u)
  calc p7_prefBW g c' j
      = ∑ cs ∈ Finset.univ.filter (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1), g cs.1 cs.2 :=
          Finset.sum_congr (by ext cs; simp) fun cs _ => rfl
    _ = ∑ cs ∈ @Finset.filter _ (fun cs : Fin numCols × Fin (100 * D) =>
          cs.1.1 * (100 * D) + cs.2.1 < c'.1 * (100 * D) + j.1) (Classical.decPred _) Finset.univ,
          g cs.1 cs.2 :=
          Finset.sum_congr (by ext cs; simp) fun cs _ => rfl
    _ = ∑ u' ∈ @Finset.filter _ (fun u' : Fin numVerts =>
          (col (hostOf u'), locIdx u').1.1 * (100 * D) + (col (hostOf u'), locIdx u').2.1 <
            c'.1 * (100 * D) + j.1) (Classical.decPred _) Finset.univ, f (inBundleW v u') := h
    _ = ∑ u' ∈ Finset.univ.filter (fun u' : Fin numVerts =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < c'.1 * (100 * D) + j.1),
          f (inBundleW v u') :=
          Finset.sum_congr (by ext u'; simp) fun u' _ => rfl

private lemma p7_energy_bounds {D g numHost numVerts R W T a_sc : ℕ}
    (hD : 1 ≤ D) (hg : 1 ≤ g) (hR : 1 ≤ R) (_hW : 1 ≤ W) (hT : 1 ≤ T) (ha : 1 ≤ a_sc)
    (hTR : T ≤ 2 * R * a_sc) (hRT : R * a_sc ≤ T) (ha_ge : 10000 * (g + 1) * D ≤ a_sc)
    (adj : Fin numHost → Fin numHost → Bool)
    (hadj_symm : ∀ u v, adj u v = adj v u)
    (hadj_deg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (deg : Fin numVerts → ℕ) (hostOf : Fin numVerts → Fin numHost)
    (extDeg : Fin numVerts → ℕ) (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (_hbw_symm : ∀ u v, inBundleW u v = inBundleW v u)
    (hbw_adj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (hdeg_eq : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (hocc : (Finset.univ.image hostOf).card ≤ W / (D * T))
    (hcell_card : ∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D)
    (hcell_deg : ∀ h : Fin numHost, (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T)
    (hsum_sq : (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T) :
    let inBundleW' : Fin numVerts → Fin numVerts → ℕ := fun u v => p7_padW R (inBundleW u v)
    let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
    let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    (∀ v : Fin numVerts,
      qV' v ≤ deg v / R + 100 * (g + 1) * D ∧
      qV' v ≤ 201 * D * a_sc ∧
      8 * (qV' v) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2)) ∧
    (∀ e : SeamIdx,
      qSeam' e ≤ 201 * D * a_sc ∧
      8 * (qSeam' e) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2) ∧
      8 * R * (qSeam' e) ^ 2 ≤ 650000 * D ^ 2 * (R * a_sc ^ 2)) ∧
    (∀ (h : Fin numHost),
      (∀ v : Fin numVerts, hostOf v ≠ h) →
      ∀ e : SeamIdx, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0) ∧
    (∀ (h : Fin numHost),
      (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) +
      (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h),
        3 * qSeam' e) ≤ 1000 * (g + 1) * D * a_sc) ∧
    (T * (∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2) ≤ 65 * W * (R * a_sc ^ 2)) ∧
    (∑ e : SeamIdx, R * qSeam' e ≤ 11 * W) := by
  intro inBundleW' SeamIdx qV' qSeam'
  have hsum_div_le : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ),
      (∑ i ∈ s, f i / R) ≤ (∑ i ∈ s, f i) / R := by
    intro ι s f
    rw [Nat.le_div_iff_mul_le (by omega), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (f i) R
  have hnbr_verts : ∀ h : Fin numHost,
      (Finset.univ.filter fun u : Fin numVerts => hostOf u = h ∨ adj h (hostOf u) = true).card ≤
        100 * (g + 1) * D := by
    intro h
    let H := insert h (Finset.univ.filter fun h' => adj h h' = true)
    have hH : H.card ≤ g + 1 := by
      calc H.card ≤ (Finset.univ.filter fun h' => adj h h' = true).card + 1 := Finset.card_insert_le _ _
        _ ≤ g + 1 := Nat.add_le_add_right (hadj_deg h) 1
    have hsub : (Finset.univ.filter fun u : Fin numVerts => hostOf u = h ∨ adj h (hostOf u) = true) ⊆
        H.biUnion (fun h' => Finset.univ.filter fun u => hostOf u = h') := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, H, Finset.mem_insert] at hu ⊢
      exact ⟨hostOf u, hu, rfl⟩
    calc (Finset.univ.filter fun u : Fin numVerts => hostOf u = h ∨ adj h (hostOf u) = true).card
        ≤ (H.biUnion (fun h' => Finset.univ.filter fun u => hostOf u = h')).card := Finset.card_le_card hsub
      _ ≤ ∑ h' ∈ H, (Finset.univ.filter fun u => hostOf u = h').card := Finset.card_biUnion_le
      _ ≤ ∑ _h' ∈ H, (100 * D) := Finset.sum_le_sum fun h' _ => hcell_card h'
      _ = H.card * (100 * D) := by simp
      _ ≤ (g + 1) * (100 * D) := Nat.mul_le_mul_right _ hH
      _ = 100 * (g + 1) * D := by ring
  have hqV_bd : ∀ v : Fin numVerts, qV' v ≤ deg v / R + 100 * (g + 1) * D := by
    intro v
    let S := Finset.univ.filter fun u : Fin numVerts => 0 < inBundleW v u
    have hq_eq : qV' v = ∑ u ∈ S, (inBundleW v u + R - 1) / R := by
      dsimp only [qV', inBundleW']
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun u _ => p7_padW_div R _ hR
      · intro u _ hnot
        have h0 : inBundleW v u = 0 := by simp [S] at hnot; omega
        rw [h0, p7_padW_zero R hR, Nat.zero_div]
    have hS_card : S.card ≤ 100 * (g + 1) * D := by
      refine le_trans (Finset.card_le_card ?_) (hnbr_verts (hostOf v))
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hbw_adj v u hu with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2
    calc qV' v = ∑ u ∈ S, (inBundleW v u + R - 1) / R := hq_eq
      _ ≤ ∑ u ∈ S, (inBundleW v u / R + 1) := Finset.sum_le_sum fun u _ => p7_padW_div_le R _ hR
      _ = (∑ u ∈ S, inBundleW v u / R) + S.card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ u ∈ S, inBundleW v u) / R + 100 * (g + 1) * D := Nat.add_le_add (hsum_div_le S _) hS_card
      _ ≤ deg v / R + 100 * (g + 1) * D := by
          refine Nat.add_le_add_right (Nat.div_le_div_right ?_) _
          rw [hdeg_eq v]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) (Nat.le_add_left _ _)
  have hdeg_max : ∀ v : Fin numVerts, deg v ≤ 100 * D * T := fun v => by
    have hmem : v ∈ Finset.univ.filter (fun w => hostOf w = hostOf v) := by simp
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (hcell_deg (hostOf v))
  have hDT_div : ∀ n : ℕ, n ≤ 100 * D * T → n / R ≤ 200 * D * a_sc := fun n hn => by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h1 : 100 * D * T ≤ 100 * D * (2 * R * a_sc) := Nat.mul_le_mul_left _ hTR
    nlinarith
  have hqV_max : ∀ v : Fin numVerts, qV' v ≤ 201 * D * a_sc := fun v => by
    have h1 := hqV_bd v
    have h2 := hDT_div (deg v) (hdeg_max v)
    nlinarith
  have hqSeam_bd : ∀ e : SeamIdx,
      qSeam' e ≤ (∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1), deg v) / R +
        (100 * D) * (100 * D) := by
    intro e
    let V1 := Finset.univ.filter (fun v : Fin numVerts => hostOf v = e.1.1)
    let V2 := Finset.univ.filter (fun u : Fin numVerts => hostOf u = e.1.2)
    have h1 : qSeam' e = ∑ v ∈ V1, ∑ u ∈ V2, (inBundleW v u + R - 1) / R := by
      dsimp only [qSeam', inBundleW', V1, V2]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => p7_padW_div R _ hR
    have h2 : (∑ v ∈ V1, ∑ u ∈ V2, (inBundleW v u + R - 1) / R) ≤
        (∑ v ∈ V1, ∑ u ∈ V2, (inBundleW v u / R + 1)) :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => p7_padW_div_le R _ hR
    have h3 : (∑ v ∈ V1, ∑ u ∈ V2, (inBundleW v u / R + 1)) =
        (∑ v ∈ V1, ∑ u ∈ V2, inBundleW v u / R) + V1.card * V2.card := by
      simp [Finset.sum_add_distrib]
    have h4 : (∑ v ∈ V1, ∑ u ∈ V2, inBundleW v u / R) ≤
        (∑ v ∈ V1, ∑ u ∈ V2, inBundleW v u) / R := by
      rw [← Finset.sum_product']
      calc (∑ p ∈ V1 ×ˢ V2, inBundleW p.1 p.2 / R) ≤ (∑ p ∈ V1 ×ˢ V2, inBundleW p.1 p.2) / R :=
            hsum_div_le (V1 ×ˢ V2) _
        _ = (∑ v ∈ V1, ∑ u ∈ V2, inBundleW v u) / R := by rw [Finset.sum_product']
    have h5 : (∑ v ∈ V1, ∑ u ∈ V2, inBundleW v u) ≤ ∑ v ∈ V1, deg v := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdeg_eq v]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ V2)) (Nat.le_add_left _ _)
    have h6 : V1.card * V2.card ≤ (100 * D) * (100 * D) :=
      Nat.mul_le_mul (hcell_card e.1.1) (hcell_card e.1.2)
    calc qSeam' e ≤ (∑ v ∈ V1, deg v) / R + V1.card * V2.card := by
          rw [h1]; exact le_trans h2 (by rw [h3]; exact Nat.add_le_add_right (le_trans h4 (Nat.div_le_div_right h5)) _)
      _ ≤ (∑ v ∈ V1, deg v) / R + (100 * D) * (100 * D) := Nat.add_le_add_left h6 _
  have hqSeam_max : ∀ e : SeamIdx, qSeam' e ≤ 201 * D * a_sc := fun e => by
    have h1 := hqSeam_bd e
    have h2 := hDT_div _ (hcell_deg e.1.1)
    nlinarith
  have hnumV : numVerts ≤ 100 * D * (W / (D * T)) := by
    let H := Finset.univ.image hostOf
    have hsub : (Finset.univ : Finset (Fin numVerts)) ⊆
        H.biUnion (fun h => Finset.univ.filter fun v => hostOf v = h) := by
      intro v _; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, H, Finset.mem_image]
      exact ⟨hostOf v, ⟨v, rfl⟩, rfl⟩
    calc numVerts = (Finset.univ : Finset (Fin numVerts)).card := by simp
      _ ≤ (H.biUnion (fun h => Finset.univ.filter fun v => hostOf v = h)).card := Finset.card_le_card hsub
      _ ≤ ∑ h ∈ H, (Finset.univ.filter fun v => hostOf v = h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, (100 * D) := Finset.sum_le_sum fun h _ => hcell_card h
      _ = H.card * (100 * D) := by simp
      _ ≤ (W / (D * T)) * (100 * D) := Nat.mul_le_mul_right _ hocc
      _ = 100 * D * (W / (D * T)) := by ring
  have hT_numV : T * numVerts ≤ 100 * W := by
    calc T * numVerts ≤ T * (100 * D * (W / (D * T))) := Nat.mul_le_mul_left _ hnumV
      _ = 100 * ((D * T) * (W / (D * T))) := by ring
      _ ≤ 100 * W := Nat.mul_le_mul_left _ (Nat.mul_div_le W (D * T))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hm := hqV_max v
    refine ⟨hqV_bd v, hm, ?_⟩
    have hsq : (qV' v) ^ 2 ≤ (201 * D * a_sc) ^ 2 := Nat.pow_le_pow_left hm 2
    have hD2 : 1 ≤ D ^ 2 * a_sc ^ 2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc 8 * (qV' v) ^ 2 ≤ 8 * (201 * D * a_sc) ^ 2 := Nat.mul_le_mul_left 8 hsq
      _ = 323208 * (D ^ 2 * a_sc ^ 2) := by ring
      _ < 800000 * (D ^ 2 * a_sc ^ 2) := by omega
      _ = 2 * (400000 * D ^ 2 * a_sc ^ 2) := by ring
  · intro e
    have hm := hqSeam_max e
    have hsq : (qSeam' e) ^ 2 ≤ (201 * D * a_sc) ^ 2 := Nat.pow_le_pow_left hm 2
    have hD2 : 1 ≤ D ^ 2 * a_sc ^ 2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have h8lt : 8 * (qSeam' e) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2) := by
      calc 8 * (qSeam' e) ^ 2 ≤ 8 * (201 * D * a_sc) ^ 2 := Nat.mul_le_mul_left 8 hsq
        _ = 323208 * (D ^ 2 * a_sc ^ 2) := by ring
        _ < 800000 * (D ^ 2 * a_sc ^ 2) := by omega
        _ = 2 * (400000 * D ^ 2 * a_sc ^ 2) := by ring
    refine ⟨hm, h8lt, ?_⟩
    have h8 : 8 * (qSeam' e) ^ 2 ≤ 650000 * D ^ 2 * a_sc ^ 2 := by
      calc 8 * (qSeam' e) ^ 2 ≤ 8 * (201 * D * a_sc) ^ 2 := Nat.mul_le_mul_left 8 hsq
        _ = 323208 * (D ^ 2 * a_sc ^ 2) := by ring
        _ ≤ 650000 * (D ^ 2 * a_sc ^ 2) := by omega
        _ = 650000 * D ^ 2 * a_sc ^ 2 := by ring
    calc 8 * R * (qSeam' e) ^ 2 = R * (8 * (qSeam' e) ^ 2) := by ring
      _ ≤ R * (650000 * D ^ 2 * a_sc ^ 2) := Nat.mul_le_mul_left R h8
      _ = 650000 * D ^ 2 * (R * a_sc ^ 2) := by ring
  · intro h hemp e he
    dsimp only [qSeam', inBundleW']
    rcases he with h1 | h2
    · have hfilt : (Finset.univ.filter fun v : Fin numVerts => hostOf v = e.1.1) = ∅ := by
        ext v; simp [h1, hemp v]
      rw [hfilt, Finset.sum_empty]
    · have hfilt : (Finset.univ.filter fun u : Fin numVerts => hostOf u = e.1.2) = ∅ := by
        ext u; simp [h2, hemp u]
      simp [hfilt]
  · intro h
    have hV_sum : (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) ≤
        3 * (200 * D * a_sc + (100 * D) * (100 * (g + 1) * D)) := by
      let Vh := Finset.univ.filter (fun v : Fin numVerts => hostOf v = h)
      have h1 : (∑ v ∈ Vh, qV' v) ≤ ∑ v ∈ Vh, (deg v / R + 100 * (g + 1) * D) :=
        Finset.sum_le_sum fun v _ => hqV_bd v
      have h2 : (∑ v ∈ Vh, (deg v / R + 100 * (g + 1) * D)) ≤
          (∑ v ∈ Vh, deg v) / R + Vh.card * (100 * (g + 1) * D) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        exact Nat.add_le_add_right (hsum_div_le Vh deg) _
      have h3 := hDT_div _ (hcell_deg h)
      have h4 := hcell_card h
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 3 (le_trans (le_trans h1 h2) (Nat.add_le_add h3 (Nat.mul_le_mul_right _ h4)))
    have hE_card : (Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h)).card ≤ g := by
      let f : SeamIdx → Fin numHost := fun e => if e.1.1 = h then e.1.2 else e.1.1
      have hinj : Set.InjOn f ↑(Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h)) := by
        intro e₁ he₁ e₂ he₂ hf
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        dsimp only [f] at hf
        have hlt1 := e₁.2.1; have hlt2 := e₂.2.1
        rcases he₁ with h1a | h1b <;> rcases he₂ with h2a | h2b
        · rw [if_pos h1a, if_pos h2a] at hf; exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) hf)
        · rw [if_pos h1a, if_neg (by omega)] at hf; omega
        · rw [if_neg (by omega), if_pos h2a] at hf; omega
        · rw [if_neg (by omega), if_neg (by omega)] at hf; exact Subtype.ext (Prod.ext hf (h1b.trans h2b.symm))
      have hmaps : Set.MapsTo f ↑(Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h))
          ↑(Finset.univ.filter fun h' => adj h h' = true) := by
        intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        dsimp only [f]
        rcases he with h1 | h2
        · rw [if_pos h1, ← h1]; exact e.2.2
        · have hne : e.1.1 ≠ h := by have := e.2.1; omega
          rw [if_neg hne, ← h2, hadj_symm]; exact e.2.2
      exact le_trans (Finset.card_le_card_of_injOn f hmaps hinj) (hadj_deg h)
    have hE_sum : (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h), 3 * qSeam' e) ≤
        g * (3 * (201 * D * a_sc)) := by
      calc (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h), 3 * qSeam' e)
          ≤ ∑ _e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h), (3 * (201 * D * a_sc)) :=
            Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left 3 (hqSeam_max e)
        _ = (Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h)).card * (3 * (201 * D * a_sc)) := by simp
        _ ≤ g * (3 * (201 * D * a_sc)) := Nat.mul_le_mul_right _ hE_card
    have hsmall : (100 * D) * (100 * (g + 1) * D) ≤ D * a_sc := by
      calc (100 * D) * (100 * (g + 1) * D) = D * (10000 * (g + 1) * D) := by ring
        _ ≤ D * a_sc := Nat.mul_le_mul_left D ha_ge
    calc (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) +
          (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h), 3 * qSeam' e)
        ≤ 3 * (200 * D * a_sc + D * a_sc) + g * (3 * (201 * D * a_sc)) :=
          Nat.add_le_add (le_trans hV_sum (Nat.mul_le_mul_left 3 (Nat.add_le_add_left hsmall _))) hE_sum
      _ = 603 * (g + 1) * D * a_sc := by ring
      _ ≤ 1000 * (g + 1) * D * a_sc := by
          have : 603 ≤ 1000 := by omega
          exact Nat.mul_le_mul_right a_sc (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (g + 1) this))
  · -- `T * ∑ v, 8 * R * (qV' v)^2 ≤ 65 * W * (R * a_sc^2)`
    have hpt : ∀ v : Fin numVerts, 8 * R * (qV' v) ^ 2 ≤
        16 * R * (deg v / R) ^ 2 + 16 * R * (100 * (g + 1) * D) ^ 2 := fun v => by
      have h1 := hqV_bd v
      have hsq : (qV' v) ^ 2 ≤ 2 * (deg v / R) ^ 2 + 2 * (100 * (g + 1) * D) ^ 2 := by
        have ha1 : (deg v / R + 100 * (g + 1) * D) ^ 2 ≤
            2 * (deg v / R) ^ 2 + 2 * (100 * (g + 1) * D) ^ 2 := by
          have : (deg v / R : ℤ) ^ 2 + (100 * (g + 1) * D : ℤ) ^ 2 ≥ 2 * (deg v / R : ℤ) * (100 * (g + 1) * D : ℤ) := by
            nlinarith [sq_nonneg ((deg v / R : ℤ) - (100 * (g + 1) * D : ℤ))]
          zify; linarith
        exact le_trans (Nat.pow_le_pow_left h1 2) ha1
      calc 8 * R * (qV' v) ^ 2 ≤ 8 * R * (2 * (deg v / R) ^ 2 + 2 * (100 * (g + 1) * D) ^ 2) :=
            Nat.mul_le_mul_left _ hsq
        _ = 16 * R * (deg v / R) ^ 2 + 16 * R * (100 * (g + 1) * D) ^ 2 := by ring
    have hsum1 : T * (∑ v : Fin numVerts, 16 * R * (deg v / R) ^ 2) ≤ 64 * W * (R * a_sc ^ 2) := by
      have hmulR : R * (T * ∑ v : Fin numVerts, 16 * R * (deg v / R) ^ 2) ≤
          R * (64 * W * (R * a_sc ^ 2)) := by
        have hstep : ∑ v : Fin numVerts, R * (16 * R * (deg v / R) ^ 2) ≤ ∑ v : Fin numVerts, 16 * (deg v) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hdiv : (deg v / R) * R ≤ deg v := Nat.div_mul_le_self _ _
          have hsq : ((deg v / R) * R) ^ 2 ≤ (deg v) ^ 2 := Nat.pow_le_pow_left hdiv 2
          calc R * (16 * R * (deg v / R) ^ 2) = 16 * ((deg v / R) * R) ^ 2 := by ring
            _ ≤ 16 * (deg v) ^ 2 := Nat.mul_le_mul_left 16 hsq
        calc R * (T * ∑ v : Fin numVerts, 16 * R * (deg v / R) ^ 2)
            = T * (R * ∑ v : Fin numVerts, 16 * R * (deg v / R) ^ 2) := by ring
          _ = T * ∑ v : Fin numVerts, R * (16 * R * (deg v / R) ^ 2) := by rw [Finset.mul_sum]
          _ ≤ T * ∑ v : Fin numVerts, 16 * (deg v) ^ 2 := Nat.mul_le_mul_left T hstep
          _ = 16 * T * ∑ v : Fin numVerts, (deg v) ^ 2 := by rw [← Finset.mul_sum]; ring
          _ ≤ 16 * T * (W * T) := Nat.mul_le_mul_left _ hsum_sq
          _ = 16 * W * T ^ 2 := by ring
          _ ≤ 16 * W * (2 * R * a_sc) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2)
          _ = R * (64 * W * (R * a_sc ^ 2)) := by ring
      exact Nat.le_of_mul_le_mul_left hmulR (by omega)
    have hsum2 : T * (∑ _v : Fin numVerts, 16 * R * (100 * (g + 1) * D) ^ 2) ≤ W * (R * a_sc ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsq : 1600 * (100 * (g + 1) * D) ^ 2 ≤ a_sc ^ 2 := by
        have h1 : (10000 * (g + 1) * D) ^ 2 ≤ a_sc ^ 2 := Nat.pow_le_pow_left ha_ge 2
        have h2 : 1600 * (100 * (g + 1) * D) ^ 2 ≤ (10000 * (g + 1) * D) ^ 2 := by
          have hc : 1600 * 100 ^ 2 ≤ 10000 ^ 2 := by norm_num
          calc 1600 * (100 * (g + 1) * D) ^ 2 = (1600 * 100 ^ 2) * ((g + 1) * D) ^ 2 := by ring
            _ ≤ 10000 ^ 2 * ((g + 1) * D) ^ 2 := Nat.mul_le_mul_right _ hc
            _ = (10000 * (g + 1) * D) ^ 2 := by ring
        exact le_trans h2 h1
      calc T * (numVerts * (16 * R * (100 * (g + 1) * D) ^ 2))
          = (T * numVerts) * (16 * R * (100 * (g + 1) * D) ^ 2) := by ring
        _ ≤ (100 * W) * (16 * R * (100 * (g + 1) * D) ^ 2) := Nat.mul_le_mul_right _ hT_numV
        _ = W * R * (1600 * (100 * (g + 1) * D) ^ 2) := by ring
        _ ≤ W * R * a_sc ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = W * (R * a_sc ^ 2) := by ring
    calc T * (∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2)
        ≤ T * (∑ v : Fin numVerts, (16 * R * (deg v / R) ^ 2 + 16 * R * (100 * (g + 1) * D) ^ 2)) :=
          Nat.mul_le_mul_left T (Finset.sum_le_sum fun v _ => hpt v)
      _ = T * (∑ v : Fin numVerts, 16 * R * (deg v / R) ^ 2) +
          T * (∑ _v : Fin numVerts, 16 * R * (100 * (g + 1) * D) ^ 2) := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ 64 * W * (R * a_sc ^ 2) + W * (R * a_sc ^ 2) := Nat.add_le_add hsum1 hsum2
      _ = 65 * W * (R * a_sc ^ 2) := by ring
  · -- `∑ e : SeamIdx, R * qSeam' e ≤ 11 * W`
    have hsum_deg : (∑ v : Fin numVerts, deg v) ≤ 10 * W := by
      have hcs := local_conc_step5.2.2.2.1 (Finset.univ : Finset (Fin numVerts)) deg
      have hsq : (∑ v : Fin numVerts, deg v) ^ 2 ≤ (10 * W) ^ 2 := by
        have h1 : T * (∑ v : Fin numVerts, deg v) ^ 2 ≤ T * (10 * W) ^ 2 := by
          calc T * (∑ v : Fin numVerts, deg v) ^ 2
              ≤ T * (numVerts * ∑ v : Fin numVerts, (deg v) ^ 2) := by
                simpa using Nat.mul_le_mul_left T hcs
            _ = (T * numVerts) * ∑ v : Fin numVerts, (deg v) ^ 2 := by ring
            _ ≤ (100 * W) * (W * T) := Nat.mul_le_mul hT_numV hsum_sq
            _ = T * (10 * W) ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      nlinarith
    have hterm1 : (∑ e : SeamIdx, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u) ≤
        ∑ v : Fin numVerts, deg v := by
      -- Every `(v, u)` with `hostOf v < hostOf u` and `adj` appears at most once across `e : SeamIdx`!
      have hpair : (∑ e : SeamIdx, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
          ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u) ≤
          ∑ v : Fin numVerts, ∑ u : Fin numVerts, inBundleW v u := by
        trans (∑ v : Fin numVerts, ∑ u : Fin numVerts,
            if (hostOf v).1 < (hostOf u).1 ∧ adj (hostOf v) (hostOf u) = true then inBundleW v u else 0)
        · refine le_of_eq ?_
          trans (∑ e : SeamIdx, ∑ v : Fin numVerts, ∑ u : Fin numVerts,
              if hostOf v = e.1.1 ∧ hostOf u = e.1.2 then inBundleW v u else 0)
          · refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : hostOf v = e.1.1
            · rw [if_pos hv, Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => by simp [hv]
            · rw [if_neg hv]; symm; exact Finset.sum_eq_zero fun u _ => by simp [hv]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hcond : (hostOf v).1 < (hostOf u).1 ∧ adj (hostOf v) (hostOf u) = true
            · rw [if_pos hcond]
              let e₀ : SeamIdx := ⟨(hostOf v, hostOf u), hcond⟩
              rw [Finset.sum_eq_single e₀]
              · simp [e₀]
              · intro e _ hne
                rw [if_neg]; rintro ⟨h1, h2⟩; exact hne (Subtype.ext (Prod.ext h1.symm h2.symm))
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [if_neg hcond]
              exact Finset.sum_eq_zero fun e _ => if_neg fun ⟨h1, h2⟩ => hcond (by rw [h1, h2]; exact e.2)
        · refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => by split_ifs <;> omega
      exact le_trans hpair (Finset.sum_le_sum fun v _ => by rw [hdeg_eq v]; omega)
    have hocc_seams : (Finset.univ.filter (fun e : SeamIdx =>
        (Finset.univ.filter fun v : Fin numVerts => hostOf v = e.1.1).Nonempty)).card ≤
        g * (W / (D * T)) := by
      let H := Finset.univ.image hostOf
      have hsub : Finset.univ.filter (fun e : SeamIdx =>
            (Finset.univ.filter fun v : Fin numVerts => hostOf v = e.1.1).Nonempty) ⊆
          H.biUnion (fun h => Finset.univ.filter fun e : SeamIdx => e.1.1 = h) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, H, Finset.mem_image] at he ⊢
        obtain ⟨v, hv⟩ := he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨e.1.1, ⟨v, hv⟩, rfl⟩
      have hperH : ∀ h : Fin numHost, (Finset.univ.filter fun e : SeamIdx => e.1.1 = h).card ≤ g := by
        intro h
        refine le_trans (Finset.card_le_card_of_injOn (fun e : SeamIdx => e.1.2) ?_ ?_) (hadj_deg h)
        · intro e he; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rw [← he]; exact e.2.2
        · intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) heq)
      calc _ ≤ (H.biUnion (fun h => Finset.univ.filter fun e : SeamIdx => e.1.1 = h)).card := Finset.card_le_card hsub
        _ ≤ ∑ h ∈ H, (Finset.univ.filter fun e : SeamIdx => e.1.1 = h).card := Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ H, g := Finset.sum_le_sum fun h _ => hperH h
        _ = H.card * g := by simp
        _ ≤ (W / (D * T)) * g := Nat.mul_le_mul_right g hocc
        _ = g * (W / (D * T)) := by ring
    have hterm2 : (∑ e : SeamIdx, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R) ≤ W := by
      let SeamsOcc := Finset.univ.filter (fun e : SeamIdx =>
        (Finset.univ.filter fun v : Fin numVerts => hostOf v = e.1.1).Nonempty)
      have hsub_eq : (∑ e : SeamIdx, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
          ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R) =
          ∑ e ∈ SeamsOcc, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
            ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
        have hemp : (Finset.univ.filter fun v : Fin numVerts => hostOf v = e.1.1) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (by simpa [SeamsOcc] using hnot)
        rw [hemp, Finset.sum_empty]
      rw [hsub_eq]
      have hper : ∀ e : SeamIdx, (∑ _v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
          ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R) ≤ 10000 * D ^ 2 * R := by
        intro e
        simp only [Finset.sum_const, smul_eq_mul]
        have h1 := hcell_card e.1.1; have h2 := hcell_card e.1.2
        calc _ ≤ (100 * D) * ((100 * D) * R) := Nat.mul_le_mul h1 (Nat.mul_le_mul_right R h2)
          _ = 10000 * D ^ 2 * R := by ring
      calc (∑ e ∈ SeamsOcc, ∑ _v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
            ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R)
          ≤ ∑ _e ∈ SeamsOcc, (10000 * D ^ 2 * R) := Finset.sum_le_sum fun e _ => hper e
        _ = SeamsOcc.card * (10000 * D ^ 2 * R) := by simp
        _ ≤ (g * (W / (D * T))) * (10000 * D ^ 2 * R) := Nat.mul_le_mul_right _ hocc_seams
        _ = (10000 * g * D) * (D * R * (W / (D * T))) := by ring
        _ ≤ a_sc * (D * R * (W / (D * T))) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = D * (R * a_sc) * (W / (D * T)) := by ring
        _ ≤ D * T * (W / (D * T)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hRT)
        _ ≤ W := Nat.mul_div_le W (D * T)
    have hsplit : ∀ e : SeamIdx, R * qSeam' e ≤
        (∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
          ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u) +
        (∑ _v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
          ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R) := by
      intro e
      dsimp only [qSeam', inBundleW']
      rw [Finset.mul_sum]
      calc (∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
            R * ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), p7_padW R (inBundleW v u) / R)
          = ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), p7_padW R (inBundleW v u) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [p7_padW_div R _ hR]; unfold p7_padW; ring
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), (inBundleW v u + R) :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => p7_padW_le_add R _ hR
        _ = _ := by simp [Finset.sum_add_distrib]
    calc ∑ e : SeamIdx, R * qSeam' e
        ≤ ∑ e : SeamIdx, ((∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u) +
            (∑ _v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R)) :=
          Finset.sum_le_sum fun e _ => hsplit e
      _ = (∑ e : SeamIdx, ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW v u) +
          (∑ e : SeamIdx, ∑ _v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ _u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), R) := Finset.sum_add_distrib
      _ ≤ 10 * W + W := Nat.add_le_add (le_trans hterm1 hsum_deg) hterm2
      _ = 11 * W := by ring

private lemma part7a_pad (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ padTable :
        ∀ (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
          (myBW : Fin numCols → Fin (100 * D) → ℕ),
          ((Fin myDeg → Bool) → K) →
          (Fin (myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
            ((myBW c' j + R - 1) / R) * R) → Bool) → K,
      ∀ (K : Type) [Field K] (R W T a_sc numHost nExt : ℕ),
        1 ≤ R → 1 ≤ W → 1 ≤ T → 1 ≤ a_sc →
        T ≤ 2 * R * a_sc → R * a_sc ≤ T → 10000 * (g + 1) * D ≤ a_sc →
        ∀ (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          ∀ (col : Fin numHost → Fin numCols),
            (∀ u v, u ≠ v →
              (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
            ∀ (numVerts numIntEdges : ℕ)
              (deg : Fin numVerts → ℕ)
              (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
              (hInt : ∀ e : Fin numIntEdges,
                (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                  wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
              (_hIntPos : ∀ e : Fin numIntEdges,
                1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                  wire vp.1 vp.2 = Sum.inl e).card)
              (hExt : ∀ b : Fin nExt,
                (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                  wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
              (hostOf : Fin numVerts → Fin numHost)
              (locIdx : Fin numVerts → Fin (100 * D))
              (isAnchor : Fin numVerts → Bool)
              (extDeg : Fin numVerts → ℕ)
              (inBundleW : Fin numVerts → Fin numVerts → ℕ),
              (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) →
              (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) →
              (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) →
              (∀ v, isAnchor v = false → extDeg v = 0) →
              (∀ u v, inBundleW u v = inBundleW v u) →
              (∀ u, inBundleW u u = 0) →
              (∀ u v, 0 < inBundleW u v →
                hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) →
              (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) →
              (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) →
              (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                  pv.1 = extDeg v +
                    (∑ u' ∈ Finset.univ.filter (fun u' =>
                      (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                      (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                      inBundleW v u') + j ∧
                  pu.1 = extDeg u +
                    (∑ v' ∈ Finset.univ.filter (fun v' =>
                      (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                      (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                      inBundleW u v') + j ∧
                  wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) →
              (Finset.univ.image hostOf).card ≤ W / (D * T) →
              (∀ h : Fin numHost,
                (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D) →
              (∀ h : Fin numHost,
                (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T) →
              (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T →
              let inBundleW' : Fin numVerts → Fin numVerts → ℕ :=
                fun u v => ((inBundleW u v + R - 1) / R) * R
              let deg' : Fin numVerts → ℕ :=
                fun v => extDeg v + ∑ u : Fin numVerts, inBundleW' v u
              let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                  (Classical.propDecidable _)
                  (fun hex => some (Classical.choose hex)) (fun _ => none)
              let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
                @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
                  (Classical.propDecidable _)
                  (fun hex => some (Classical.choose hex)) (fun _ => none)
              let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
                match nbrOf (hostOf v) c' with
                | none => 0
                | some h' => match vertAt h' j with
                  | none => 0
                  | some u => inBundleW v u
              let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
              let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
              let qSeam' (e : SeamIdx) : ℕ :=
                ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
                  ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
                    inBundleW' v u / R
              ∃ (numIntEdges' : ℕ)
                (wire' : ∀ v : Fin numVerts, Fin (deg' v) → Fin numIntEdges' ⊕ Fin nExt)
                (hInt' : ∀ e : Fin numIntEdges',
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                    wire' vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (_hIntPos' : ∀ e : Fin numIntEdges',
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                    wire' vp.1 vp.2 = Sum.inl e).card)
                (hExt' : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                    wire' vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hDegEq : ∀ v : Fin numVerts,
                  deg' v = extDeg v + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
                    ((bwLoc v c' j + R - 1) / R) * R),
                (∀ u v, inBundleW' u v = inBundleW' v u) ∧
                (∀ u, inBundleW' u u = 0) ∧
                (∀ u v, inBundleW' u v % R = 0) ∧
                (∀ u v, 0 < inBundleW' u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                (∀ v p b, wire' v p = Sum.inr b → isAnchor v = true) ∧
                (∀ v (p : Fin (deg' v)), p.1 < extDeg v ↔ ∃ b, wire' v p = Sum.inr b) ∧
                (∀ v (p : Fin (deg' v)) (q : Fin (deg v)) (b : Fin nExt),
                  p.1 = q.1 → p.1 < extDeg v →
                  (wire' v p = Sum.inr b ↔ wire v q = Sum.inr b)) ∧
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW' v u →
                  ∃ (e : Fin numIntEdges') (pv : Fin (deg' v)) (pu : Fin (deg' u)),
                    pv.1 = extDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                        (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                        inBundleW' v u') + j ∧
                    pu.1 = extDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                        (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                        inBundleW' u v') + j ∧
                    wire' v pv = Sum.inl e ∧ wire' u pu = Sum.inl e) ∧
                (∀ v : Fin numVerts,
                  qV' v ≤ deg v / R + 100 * (g + 1) * D ∧
                  qV' v ≤ 201 * D * a_sc ∧
                  8 * (qV' v) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2)) ∧
                (∀ e : SeamIdx,
                  qSeam' e ≤ 201 * D * a_sc ∧
                  8 * (qSeam' e) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2) ∧
                  8 * R * (qSeam' e) ^ 2 ≤ 650000 * D ^ 2 * (R * a_sc ^ 2)) ∧
                (∀ (h : Fin numHost),
                  (∀ v : Fin numVerts, hostOf v ≠ h) →
                  ∀ e : SeamIdx, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0) ∧
                (∀ (h : Fin numHost),
                  (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) +
                  (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h),
                    3 * qSeam' e) ≤ 1000 * (g + 1) * D * a_sc) ∧
                (T * (∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2) ≤ 65 * W * (R * a_sc ^ 2)) ∧
                (∑ e : SeamIdx, R * qSeam' e ≤ 11 * W) ∧
                (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
                  let 𝒩 : TensorNet K nExt :=
                    { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
                      wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
                      table := tables }
                  let 𝒩' : TensorNet K nExt :=
                    { numVerts := numVerts, numIntEdges := numIntEdges', deg := deg',
                      wire := wire', int_deg_le_two := hInt', ext_deg_le_one := hExt',
                      table := fun v bits =>
                        padTable K R (deg v) (extDeg v) (bwLoc v) (tables v)
                          (fun p => bits ⟨p.1, (hDegEq v).symm ▸ p.2⟩) }
                  𝒩'.eval x = 𝒩.eval x) := by
  refine ⟨p7_padTable D numCols hD, ?_⟩
  intro K _ R W T a_sc numHost nExt hR hW hT ha hTR hRT ha_ge
    adj hadj_symm hadj_irrefl hadj_deg col hcol
    numVerts numIntEdges deg wire hInt hIntPos hExt hostOf locIdx isAnchor extDeg inBundleW
    hloc_inj hwire_anc hanc_uniq hnonanc_ext hbw_symm hbw_irrefl hbw_adj hdeg_eq hExtPort hCan
    hocc hcell_card hcell_deg hsum_sq inBundleW' deg' nbrOf vertAt bwLoc SeamIdx qV' qSeam'
  have hvert_eq : ∀ v : Fin numVerts, vertAt (hostOf v) (locIdx v) = some v := by
    intro v
    have hex : ∃ w, hostOf w = hostOf v ∧ locIdx w = locIdx v := ⟨v, rfl, rfl⟩
    dsimp only [vertAt]; rw [dif_pos hex]; congr 1
    exact hloc_inj _ v (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  have hvert_some : ∀ h i v, vertAt h i = some v → hostOf v = h ∧ locIdx v = i := by
    intro h i v hv; dsimp only [vertAt] at hv; split_ifs at hv with hex
    have := Option.some.inj hv; subst this; exact Classical.choose_spec hex
  have hnbr_uniq : ∀ (h h₁ h₂ : Fin numHost),
      (h₁ = h ∨ adj h h₁ = true) → (h₂ = h ∨ adj h h₂ = true) → col h₁ = col h₂ → h₁ = h₂ := by
    intro h h₁ h₂ hh₁ hh₂ hc
    by_contra hne; apply hcol h₁ h₂ hne _ hc
    rcases hh₁ with rfl | h1
    · rcases hh₂ with rfl | h2; exact (hne rfl).elim; exact Or.inl h2
    · rcases hh₂ with rfl | h2; exact Or.inl (hadj_symm _ _ ▸ h1); exact Or.inr ⟨h, hadj_symm _ _ ▸ h1, h2⟩
  have hnbr_eq : ∀ h h', (h' = h ∨ adj h h' = true) → nbrOf h (col h') = some h' := by
    intro h h' hh
    have hex : ∃ x, (x = h ∨ adj h x = true) ∧ col x = col h' := ⟨h', hh, rfl⟩
    dsimp only [nbrOf]; rw [dif_pos hex]; congr 1
    exact hnbr_uniq h _ h' (Classical.choose_spec hex).1 hh (Classical.choose_spec hex).2
  have hnbr_some : ∀ h c h', nbrOf h c = some h' → (h' = h ∨ adj h h' = true) ∧ col h' = c := by
    intro h c h' hn; dsimp only [nbrOf] at hn; split_ifs at hn with hex
    have := Option.some.inj hn; subst this; exact Classical.choose_spec hex
  -- Extract external bit map `vExtBit` from `hExtPort`
  have hvExt_ex : ∀ (v : Fin numVerts) (p : Fin (extDeg v)),
      ∃ b : Fin nExt, wire v ⟨p.1, by rw [hdeg_eq v]; omega⟩ = Sum.inr b :=
    fun v p => (hExtPort v ⟨p.1, by rw [hdeg_eq v]; omega⟩).mp p.2
  let vExtBit (v : Fin numVerts) (p : Fin (extDeg v)) : Fin nExt := Classical.choose (hvExt_ex v p)
  have hvExtBit_spec : ∀ v p, wire v ⟨p.1, by rw [hdeg_eq v]; omega⟩ = Sum.inr (vExtBit v p) :=
    fun v p => Classical.choose_spec (hvExt_ex v p)
  -- Build padded network via `local_conc_step4.2.1` (`part4b_canonical_net`) on `D_c = 100 * D`
  let occ (h : Fin numHost) (s : Fin (100 * D)) : Bool := (vertAt h s).isSome
  let isFrz (h : Fin numHost) (s : Fin (100 * D)) : Bool :=
    match vertAt h s with | none => false | some v => isAnchor v
  let extCnt (h : Fin numHost) (s : Fin (100 * D)) : ℕ :=
    match vertAt h s with | none => 0 | some v => extDeg v
  let extBit (h : Fin numHost) (s : Fin (100 * D)) (p : Fin (extCnt h s)) : Fin nExt :=
    match hv : vertAt h s with
    | none => (by
        have hval : extCnt h s = 0 := by simp [extCnt, hv]
        exact (p.cast hval).elim0)
    | some v =>
        let hval : extCnt h s = extDeg v := by simp [extCnt, hv]
        vExtBit v (p.cast hval)
  let nbrBW (h : Fin numHost) (s : Fin (100 * D)) (cs : Fin numCols × Fin (100 * D)) : ℕ :=
    match vertAt h s with | none => 0 | some v => p7_padW R (bwLoc v cs.1 cs.2)
  have hExtBit_inj : ∀ h₁ s₁ p₁ h₂ s₂ p₂, occ h₁ s₁ = true → occ h₂ s₂ = true →
      extBit h₁ s₁ p₁ = extBit h₂ s₂ p₂ → h₁ = h₂ ∧ s₁ = s₂ ∧ p₁.1 = p₂.1 := by
    intro h₁ s₁ p₁ h₂ s₂ p₂ ho1 ho2 heq
    cases hv1 : vertAt h₁ s₁ with
    | none => simp [occ, hv1] at ho1
    | some v₁ =>
      cases hv2 : vertAt h₂ s₂ with
      | none => simp [occ, hv2] at ho2
      | some v₂ =>
        have hs1 := hvert_some h₁ s₁ v₁ hv1; have hs2 := hvert_some h₂ s₂ v₂ hv2
        have hval1 : extCnt h₁ s₁ = extDeg v₁ := by simp [extCnt, hv1]
        have hval2 : extCnt h₂ s₂ = extDeg v₂ := by simp [extCnt, hv2]
        have hp1 : p₁.1 < extDeg v₁ := (p₁.cast hval1).2
        have hp2 : p₂.1 < extDeg v₂ := (p₂.cast hval2).2
        have hb1 : wire v₁ ⟨p₁.1, by rw [hdeg_eq v₁]; omega⟩ =
            Sum.inr (extBit h₁ s₁ p₁) := by
          dsimp only [extBit]; split
          · rename_i h'; rw [hv1] at h'; cases h'
          · rename_i v' h'; rw [hv1] at h'; have := Option.some.inj h'; subst this
            exact hvExtBit_spec v₁ (p₁.cast (by simp [extCnt, hv1]))
        have hb2 : wire v₂ ⟨p₂.1, by rw [hdeg_eq v₂]; omega⟩ =
            Sum.inr (extBit h₁ s₁ p₁) := by
          rw [heq]; dsimp only [extBit]; split
          · rename_i h'; rw [hv2] at h'; cases h'
          · rename_i v' h'; rw [hv2] at h'; have := Option.some.inj h'; subst this
            exact hvExtBit_spec v₂ (p₂.cast (by simp [extCnt, hv2]))
        let S := Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inr (extBit h₁ s₁ p₁)
        have hmem1 : (⟨v₁, ⟨p₁.1, _⟩⟩ : Σ v, Fin (deg v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩
        have hmem2 : (⟨v₂, ⟨p₂.1, _⟩⟩ : Σ v, Fin (deg v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩
        have hcard := hExt (extBit h₁ s₁ p₁)
        have hvpeq : (⟨v₁, ⟨p₁.1, _⟩⟩ : Σ v, Fin (deg v)) = ⟨v₂, ⟨p₂.1, _⟩⟩ :=
          Finset.card_le_one.mp hcard _ hmem1 _ hmem2
        have hv12 : v₁ = v₂ := congrArg Sigma.fst hvpeq
        have hp12 : p₁.1 = p₂.1 := by
          have := congrArg (fun x : Σ v, Fin (deg v) => x.2.1) hvpeq; simpa using this
        exact ⟨by rw [← hs1.1, ← hs2.1, hv12], by rw [← hs1.2, ← hs2.2, hv12], hp12⟩
  have hnbr_self : ∀ h s, occ h s = true → nbrBW h s (col h, s) = 0 := by
    intro h s ho
    cases hv : vertAt h s with
    | none => simp [occ, hv] at ho
    | some v =>
      have hs := hvert_some h s v hv
      dsimp only [nbrBW, bwLoc]; rw [hv]; dsimp only
      rw [hs.1, hnbr_eq h h (Or.inl rfl)]; dsimp only
      rw [hv]; dsimp only; rw [hbw_irrefl, p7_padW_zero R hR]
  have hnbr_symm : ∀ h s c' s', occ h s = true → 0 < nbrBW h s (c', s') →
      ∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c' ∧
        occ h' s' = true ∧ nbrBW h' s' (col h, s) = nbrBW h s (c', s') := by
    intro h s c' s' ho hpos
    cases hv : vertAt h s with
    | none => simp [occ, hv] at ho
    | some v =>
      have hs := hvert_some h s v hv
      dsimp only [nbrBW] at hpos; simp only [hv] at hpos
      have hbw_pos : 0 < bwLoc v c' s' := (p7_padW_pos_iff R _ hR).mp hpos
      dsimp only [bwLoc] at hbw_pos
      cases hn : nbrOf (hostOf v) c' with
      | none => simp only [hn] at hbw_pos; omega
      | some h' =>
        simp only [hn] at hbw_pos
        cases hu : vertAt h' s' with
        | none => simp only [hu] at hbw_pos; omega
        | some u =>
          simp only [hu] at hbw_pos
          have hh' := hnbr_some (hostOf v) c' h' hn
          have hu' := hvert_some h' s' u hu
          have hadj_sym : h = h' ∨ adj h' h = true := by
            rw [hs.1] at hh'
            rcases hh'.1 with rfl | h1; exact Or.inl rfl; exact Or.inr (hadj_symm _ _ ▸ h1)
          refine ⟨h', hs.1 ▸ hh'.1, hh'.2, by simp [occ, hu], ?_⟩
          dsimp only [nbrBW, bwLoc]
          simp only [hu, hv, hu'.1, hnbr_eq h' h hadj_sym, hn, hbw_symm]
  obtain ⟨outNV, numIntEdges', _outNB, outDeg, outWire, outInt, outExt, outSlot, _outFrz, _outBnd,
    edgeEquiv, hSlot_inj, hSlot_none, hSlot_some, hPair, _hWire_adj, _hWire_ne, _, _⟩ :=
    local_conc_step4.2.1 numHost numCols (100 * D) nExt (by omega) adj hadj_symm hadj_irrefl
      col hcol occ isFrz extCnt extBit nbrBW hExtBit_inj hnbr_self hnbr_symm
  -- Bijection `vEquiv : Fin numVerts ≃ Fin outNV` via `outSlot`
  have hv_ex : ∀ v : Fin numVerts, ∃ w : Fin outNV, outSlot w = (hostOf v, locIdx v) := fun v => by
    have ho : occ (hostOf v) (locIdx v) = true := by simp [occ, hvert_eq v]
    obtain ⟨w, hw, _⟩ := hSlot_some (hostOf v) (locIdx v) ho
    exact ⟨w, hw⟩
  have hw_ex : ∀ w : Fin outNV, ∃ v : Fin numVerts, hostOf v = (outSlot w).1 ∧ locIdx v = (outSlot w).2 := by
    intro w
    have ho : occ (outSlot w).1 (outSlot w).2 = true := by
      by_contra hne
      have hf : occ (outSlot w).1 (outSlot w).2 = false := Bool.eq_false_iff.mpr hne
      exact hSlot_none _ _ hf w rfl
    cases hv : vertAt (outSlot w).1 (outSlot w).2 with
    | none => simp [occ, hv] at ho
    | some v => exact ⟨v, hvert_some _ _ v hv⟩
  let vEquiv : Fin numVerts ≃ Fin outNV :=
    { toFun := fun v => Classical.choose (hv_ex v)
      invFun := fun w => Classical.choose (hw_ex w)
      left_inv := fun v => by
        have h1 := Classical.choose_spec (hv_ex v)
        have h2 := Classical.choose_spec (hw_ex (Classical.choose (hv_ex v)))
        have h2a : hostOf (Classical.choose (hw_ex (Classical.choose (hv_ex v)))) = hostOf v :=
          h2.1.trans (congrArg Prod.fst h1)
        have h2b : locIdx (Classical.choose (hw_ex (Classical.choose (hv_ex v)))) = locIdx v :=
          h2.2.trans (congrArg Prod.snd h1)
        exact hloc_inj _ v h2a h2b
      right_inv := fun w => by
        have h2 := Classical.choose_spec (hw_ex w)
        have h1 := Classical.choose_spec (hv_ex (Classical.choose (hw_ex w)))
        apply hSlot_inj; rw [h1, h2.1, h2.2] }
  have hvSlot : ∀ v : Fin numVerts, outSlot (vEquiv v) = (hostOf v, locIdx v) :=
    fun v => Classical.choose_spec (hv_ex v)
  have hDegEq : ∀ v : Fin numVerts,
      deg' v = extDeg v + ∑ c' : Fin numCols, ∑ j : Fin (100 * D), ((bwLoc v c' j + R - 1) / R) * R := by
    intro v
    dsimp only [deg', inBundleW']
    congr 1
    have h1 := p7_sum_bwLoc_eq' adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
      (p7_padW R) (p7_padW_zero R hR) v (fun _ => True)
    simp only [Finset.filter_true] at h1
    rw [Fintype.sum_prod_type] at h1
    exact h1.symm
  have houtDeg_eq : ∀ v : Fin numVerts, outDeg (vEquiv v) = deg' v := by
    intro v
    have ho : occ (hostOf v) (locIdx v) = true := by simp [occ, hvert_eq v]
    obtain ⟨w, hw, _, hdw, _, _⟩ := hSlot_some (hostOf v) (locIdx v) ho
    have hweq : w = vEquiv v := hSlot_inj (hw.trans (hvSlot v).symm)
    rw [← hweq, hdw, hDegEq v]
    dsimp only [extCnt, nbrBW]; rw [hvert_eq v, Fintype.sum_prod_type]; rfl
  let wire' : ∀ v : Fin numVerts, Fin (deg' v) → Fin numIntEdges' ⊕ Fin nExt :=
    fun v p => outWire (vEquiv v) (p.cast (houtDeg_eq v).symm)
  -- Transport `outInt` and `outExt` along `vEquiv`
  let vpEquiv : (Σ v : Fin numVerts, Fin (deg' v)) ≃ (Σ w : Fin outNV, Fin (outDeg w)) :=
    { toFun := fun vp => ⟨vEquiv vp.1, vp.2.cast (houtDeg_eq vp.1).symm⟩
      invFun := fun wp => ⟨vEquiv.symm wp.1, wp.2.cast (by rw [← houtDeg_eq (vEquiv.symm wp.1), vEquiv.apply_symm_apply])⟩
      left_inv := fun vp => Sigma.ext (vEquiv.symm_apply_apply vp.1)
        ((Fin.heq_ext_iff (by dsimp only; rw [vEquiv.symm_apply_apply])).mpr (by simp))
      right_inv := fun wp => Sigma.ext (vEquiv.apply_symm_apply wp.1)
        ((Fin.heq_ext_iff (by dsimp only; rw [vEquiv.apply_symm_apply])).mpr (by simp)) }
  have hInt' : ∀ e : Fin numIntEdges',
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
        wire' vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    have hcard_eq : (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
        wire' vp.1 vp.2 = Sum.inl e).card =
        (Finset.univ.filter fun wp : Σ w : Fin outNV, Fin (outDeg w) =>
          outWire wp.1 wp.2 = Sum.inl e).card :=
      Finset.card_nbij vpEquiv (fun vp h => by simp [vpEquiv, wire'] at h ⊢; exact h)
        (fun a _ b _ h => vpEquiv.injective h)
        (fun wp h => ⟨vpEquiv.symm wp, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have h1 : vpEquiv (vpEquiv.symm wp) = wp := vpEquiv.apply_symm_apply wp
          change outWire (vpEquiv (vpEquiv.symm wp)).1 (vpEquiv (vpEquiv.symm wp)).2 = Sum.inl e
          rw [h1]; exact h, vpEquiv.apply_symm_apply wp⟩)
    rw [hcard_eq]; exact outInt e
  have hExt' : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
        wire' vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    have hcard_eq : (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
        wire' vp.1 vp.2 = Sum.inr b).card =
        (Finset.univ.filter fun wp : Σ w : Fin outNV, Fin (outDeg w) =>
          outWire wp.1 wp.2 = Sum.inr b).card :=
      Finset.card_nbij vpEquiv (fun vp h => by simp [vpEquiv, wire'] at h ⊢; exact h)
        (fun a _ b _ h => vpEquiv.injective h)
        (fun wp h => ⟨vpEquiv.symm wp, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have h1 : vpEquiv (vpEquiv.symm wp) = wp := vpEquiv.apply_symm_apply wp
          change outWire (vpEquiv (vpEquiv.symm wp)).1 (vpEquiv (vpEquiv.symm wp)).2 = Sum.inr b
          rw [h1]; exact h, vpEquiv.apply_symm_apply wp⟩)
    rw [hcard_eq]; exact outExt b
  have hIntPos' : ∀ e : Fin numIntEdges',
      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
        wire' vp.1 vp.2 = Sum.inl e).card := by
    intro e
    let p := edgeEquiv e
    have hpos : 0 < (if p.1.1.1 < p.1.2.1 ∧
        ((outSlot p.1.1).1 = (outSlot p.1.2).1 ∨ adj (outSlot p.1.1).1 (outSlot p.1.2).1 = true)
        then nbrBW (outSlot p.1.1).1 (outSlot p.1.1).2 (col (outSlot p.1.2).1, (outSlot p.1.2).2) else 0) :=
      Nat.zero_lt_of_lt p.2.2
    by_cases hcond : p.1.1.1 < p.1.2.1 ∧
        ((outSlot p.1.1).1 = (outSlot p.1.2).1 ∨ adj (outSlot p.1.1).1 (outSlot p.1.2).1 = true)
    · have hne : p.1.2 ≠ p.1.1 := fun h => by rw [h] at hcond; exact lt_irrefl _ hcond.1
      have hp2 : p.2.1 < nbrBW (outSlot p.1.1).1 (outSlot p.1.1).2 (col (outSlot p.1.2).1, (outSlot p.1.2).2) :=
        Nat.lt_of_lt_of_eq p.2.2 (if_pos hcond)
      obtain ⟨e', pv, _, _, _, he_w, _, hlt_eq, _⟩ :=
        (hPair (outSlot p.1.1).1 (outSlot p.1.1).2 p.1.1 (col (outSlot p.1.2).1) (outSlot p.1.2).2
          (outSlot p.1.2).1 p.1.2 rfl (hcond.2.imp Eq.symm id) rfl rfl hne).2 p.2.1 hp2
      have hee' : e' = e := edgeEquiv.injective (by
        have h1 : (edgeEquiv e').1 = (edgeEquiv e).1 := (hlt_eq hcond.1).1
        have h2 : (edgeEquiv e').2.1 = (edgeEquiv e).2.1 := (hlt_eq hcond.1).2
        rcases he1 : edgeEquiv e' with ⟨x₁, y₁⟩
        rcases he2 : edgeEquiv e with ⟨x₂, y₂⟩
        rw [he1, he2] at h1 h2; dsimp only at h1 h2
        subst h1; exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
      subst hee'
      refine Finset.card_pos.mpr ⟨vpEquiv.symm ⟨p.1.1, pv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change outWire (vpEquiv (vpEquiv.symm ⟨p.1.1, pv⟩)).1 (vpEquiv (vpEquiv.symm ⟨p.1.1, pv⟩)).2 = Sum.inl e'
      rw [vpEquiv.apply_symm_apply]; exact he_w
    · rw [if_neg hcond] at hpos; omega
  -- Canonical wire pairing for `wire'`
  have hCan' : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW' v u →
      ∃ (e : Fin numIntEdges') (pv : Fin (deg' v)) (pu : Fin (deg' u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW' v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW' u v') + j ∧
        wire' v pv = Sum.inl e ∧ wire' u pu = Sum.inl e := by
    intro v u j hj
    have hpos_vu : 0 < inBundleW v u := (p7_padW_pos_iff R _ hR).mp (lt_of_le_of_lt (Nat.zero_le _) hj)
    have hne_vu : u ≠ v := fun h => by subst h; rw [hbw_irrefl] at hpos_vu; omega
    have hadj_vu : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hpos_vu with h1 | h2; exact Or.inl h1.symm; exact Or.inr h2
    have hbw_eq : nbrBW (hostOf v) (locIdx v) (col (hostOf u), locIdx u) = inBundleW' v u := by
      dsimp only [nbrBW, bwLoc, inBundleW']; simp only [hvert_eq v, hnbr_eq (hostOf v) (hostOf u) hadj_vu, hvert_eq u]; rfl
    obtain ⟨e, pv0, pu0, hpv0, hpu0, hwe1, hwe2, _, _⟩ :=
      (hPair (hostOf v) (locIdx v) (vEquiv v) (col (hostOf u)) (locIdx u) (hostOf u) (vEquiv u)
        (hvSlot v) hadj_vu rfl (hvSlot u) (fun h => hne_vu (vEquiv.injective h))).2 j (hbw_eq.symm ▸ hj)
    have hpref_v : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin (100 * D) =>
          cs'.1.1 * (100 * D) + cs'.2.1 < (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
          nbrBW (hostOf v) (locIdx v) cs') =
        ∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW' v u' := by
      have h2 : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin (100 * D) =>
            cs'.1.1 * (100 * D) + cs'.2.1 < (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            nbrBW (hostOf v) (locIdx v) cs') =
          p7_prefBW (fun c'' j'' => p7_padW R (bwLoc v c'' j'')) (col (hostOf u)) (locIdx u) :=
        Finset.sum_congr rfl fun cs' _ => by dsimp only [nbrBW]; simp only [hvert_eq v]
      rw [h2]
      exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
        (p7_padW R) (p7_padW_zero R hR) v (col (hostOf u)) (locIdx u)
    have hpref_u : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin (100 * D) =>
          cs'.1.1 * (100 * D) + cs'.2.1 < (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
          nbrBW (hostOf u) (locIdx u) cs') =
        ∑ v' ∈ Finset.univ.filter (fun v' =>
          (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
          (col (hostOf v)).1 * (100 * D) + (locIdx v).1), inBundleW' u v' := by
      have h2 : (∑ cs' ∈ Finset.univ.filter (fun cs' : Fin numCols × Fin (100 * D) =>
            cs'.1.1 * (100 * D) + cs'.2.1 < (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            nbrBW (hostOf u) (locIdx u) cs') =
          p7_prefBW (fun c'' j'' => p7_padW R (bwLoc u c'' j'')) (col (hostOf v)) (locIdx v) :=
        Finset.sum_congr rfl fun cs' _ => by dsimp only [nbrBW]; simp only [hvert_eq u]
      rw [h2]
      exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
        (p7_padW R) (p7_padW_zero R hR) u (col (hostOf v)) (locIdx v)
    refine ⟨e, pv0.cast (houtDeg_eq v), pu0.cast (houtDeg_eq u), ?_, ?_, ?_, ?_⟩
    · simp only [Fin.val_cast, hpv0, hpref_v, extCnt, hvert_eq v]
    · simp only [Fin.val_cast, hpu0, hpref_u, extCnt, hvert_eq u]
    · dsimp only [wire']; simpa using hwe1
    · dsimp only [wire']; simpa using hwe2
  -- External port agreement for `wire'`
  have hExtAgree : ∀ v (p : Fin (deg' v)),
      (p.1 < extDeg v ↔ ∃ b, wire' v p = Sum.inr b) ∧
      (∀ hp : p.1 < extDeg v, wire' v p = Sum.inr (vExtBit v ⟨p.1, hp⟩)) := by
    intro v p
    have ho : occ (hostOf v) (locIdx v) = true := by simp [occ, hvert_eq v]
    obtain ⟨w, hw, _, _, hiff, hval⟩ := hSlot_some (hostOf v) (locIdx v) ho
    have hweq : w = vEquiv v := hSlot_inj (hw.trans (hvSlot v).symm)
    subst hweq
    have hextc : extCnt (hostOf v) (locIdx v) = extDeg v := by simp [extCnt, hvert_eq v]
    constructor
    · have := hiff (p.cast (houtDeg_eq v).symm); simpa [wire', hextc] using this
    · intro hp
      have := hval (p.cast (houtDeg_eq v).symm) (by simpa [hextc] using hp)
      dsimp only [wire']; rw [this]; congr 1
      dsimp only [extBit]; split
      · rename_i h'; rw [hvert_eq v] at h'; cases h'
      · rename_i v' h'; rw [hvert_eq v] at h'; have := Option.some.inj h'; subst this; rfl
  -- Energy bounds from `p7_energy_bounds`
  have hEn := p7_energy_bounds hD hg hR hW hT ha hTR hRT ha_ge adj hadj_symm hadj_deg
    deg hostOf extDeg inBundleW hbw_symm hbw_adj hdeg_eq hocc hcell_card hcell_deg hsum_sq
  refine ⟨numIntEdges', wire', hInt', hIntPos', hExt', hDegEq,
    fun u v => by simp [inBundleW', hbw_symm u v],
    fun u => by dsimp only [inBundleW']; rw [hbw_irrefl u]; exact p7_padW_zero R hR,
    fun u v => p7_padW_mod R _,
    fun u v h => hbw_adj u v ((p7_padW_pos_iff R _ hR).mp h),
    fun v p b h => by
      have hp := (hExtAgree v p).1.mpr ⟨b, h⟩
      have h1 := (hExtAgree v p).2 hp
      rw [h] at h1
      have h2 := hvExtBit_spec v ⟨p.1, hp⟩
      rw [← Sum.inr.inj h1] at h2
      exact hwire_anc v _ b h2,
    fun v p => (hExtAgree v p).1,
    fun v p q b hpq hp => by
      rw [(hExtAgree v p).2 hp]
      have hq : q = ⟨p.1, by rw [hdeg_eq v]; omega⟩ := Fin.ext hpq.symm
      rw [hq, hvExtBit_spec v ⟨p.1, hp⟩]
      simp,
    hCan', hEn.1, hEn.2.1, hEn.2.2.1, hEn.2.2.2.1, hEn.2.2.2.2.1, hEn.2.2.2.2.2, ?_⟩
  -- Finally prove `𝒩'.eval x = 𝒩.eval x`!
  intro tables x 𝒩 𝒩'
  -- Build edge equivalence between `Fin numIntEdges` (original) and the non-padding edges of `Fin numIntEdges'`!
  let OrigSlot := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 }, Fin (inBundleW p.1.1 p.1.2)
  let PadSlot := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
    Fin (inBundleW' p.1.1 p.1.2 - inBundleW p.1.1 p.1.2)
  -- Helper: unique edge of `wire` for `(v, u, j)` (`j < inBundleW v u`)
  have hOrig_uniq : ∀ (v u : Fin numVerts) (j : ℕ) (hj : j < inBundleW v u) (e₁ e₂ : Fin numIntEdges)
      (pv₁ pv₂ : Fin (deg v)),
      pv₁.1 = extDeg v + (∑ u' ∈ Finset.univ.filter (fun u' =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
        inBundleW v u') + j →
      pv₂.1 = extDeg v + (∑ u' ∈ Finset.univ.filter (fun u' =>
        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
        inBundleW v u') + j →
      wire v pv₁ = Sum.inl e₁ → wire v pv₂ = Sum.inl e₂ → e₁ = e₂ := by
    intro v u j _ e₁ e₂ pv₁ pv₂ h1 h2 hw1 hw2
    have hpeq : pv₁ = pv₂ := Fin.ext (h1.trans h2.symm)
    rw [hpeq, hw2] at hw1; exact (Sum.inl.inj hw1).symm
  -- Bijection `eOrig : OrigSlot ≃ Fin numIntEdges`
  let fOrig : OrigSlot → Fin numIntEdges := fun s =>
    Classical.choose (hCan s.1.1.1 s.1.1.2 s.2.1 s.2.2)
  have hfOrig_spec : ∀ s : OrigSlot,
      ∃ (pv : Fin (deg s.1.1.1)) (pu : Fin (deg s.1.1.2)),
        pv.1 = extDeg s.1.1.1 + (∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < (col (hostOf s.1.1.2)).1 * (100 * D) + (locIdx s.1.1.2).1),
          inBundleW s.1.1.1 u') + s.2.1 ∧
        pu.1 = extDeg s.1.1.2 + (∑ v' ∈ Finset.univ.filter (fun v' =>
          (col (hostOf v')).1 * (100 * D) + (locIdx v').1 < (col (hostOf s.1.1.1)).1 * (100 * D) + (locIdx s.1.1.1).1),
          inBundleW s.1.1.2 v') + s.2.1 ∧
        wire s.1.1.1 pv = Sum.inl (fOrig s) ∧ wire s.1.1.2 pu = Sum.inl (fOrig s) :=
    fun s => Classical.choose_spec (hCan s.1.1.1 s.1.1.2 s.2.1 s.2.2)
  have hfOrig_inj : Function.Injective fOrig := by
    intro s₁ s₂ heq
    obtain ⟨pv₁, pu₁, hpv1, hpu1, hw1a, hw1b⟩ := hfOrig_spec s₁
    obtain ⟨pv₂, pu₂, hpv2, hpu2, hw2a, hw2b⟩ := hfOrig_spec s₂
    rw [heq] at hw1a hw1b
    have hne1 : (⟨s₁.1.1.1, pv₁⟩ : Σ v, Fin (deg v)) ≠ ⟨s₁.1.1.2, pu₁⟩ := by
      intro h; have := congrArg Sigma.fst h; exact ne_of_lt s₁.1.2 (congrArg Fin.val this)
    let S := Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl (fOrig s₂)
    have hcard := hInt (fOrig s₂)
    have hsub : ({⟨s₁.1.1.1, pv₁⟩, ⟨s₁.1.1.2, pu₁⟩} : Finset (Σ v, Fin (deg v))) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hS_eq : S = {⟨s₁.1.1.1, pv₁⟩, ⟨s₁.1.1.2, pu₁⟩} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1]; exact hcard)).symm
    have hmem2a : (⟨s₂.1.1.1, pv₂⟩ : Σ v, Fin (deg v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2a⟩
    have hmem2b : (⟨s₂.1.1.2, pu₂⟩ : Σ v, Fin (deg v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2b⟩
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hmem2a hmem2b
    have hne2 : (⟨s₂.1.1.1, pv₂⟩ : Σ v, Fin (deg v)) ≠ ⟨s₂.1.1.2, pu₂⟩ := by
      intro h; have := congrArg Sigma.fst h; exact ne_of_lt s₂.1.2 (congrArg Fin.val this)
    have hpair_eq : s₁.1 = s₂.1 ∧ pv₁.1 = pv₂.1 := by
      rcases hmem2a with h2a | h2a <;> rcases hmem2b with h2b | h2b
      · exact (hne2 (h2a.trans h2b.symm)).elim
      · have hv1 : s₂.1.1.1 = s₁.1.1.1 := congrArg Sigma.fst h2a
        have hv2 : s₂.1.1.2 = s₁.1.1.2 := congrArg Sigma.fst h2b
        have hp : pv₂.1 = pv₁.1 := by have := congrArg (fun x : Σ v, Fin (deg v) => x.2.1) h2a; simpa using this
        exact ⟨Subtype.ext (Prod.ext hv1.symm hv2.symm), hp.symm⟩
      · have hv1 : s₂.1.1.1 = s₁.1.1.2 := congrArg Sigma.fst h2a
        have hv2 : s₂.1.1.2 = s₁.1.1.1 := congrArg Sigma.fst h2b
        have hv1' : s₂.1.1.1.1 = s₁.1.1.2.1 := congrArg Fin.val hv1
        have hv2' : s₂.1.1.2.1 = s₁.1.1.1.1 := congrArg Fin.val hv2
        have h1 := s₁.1.2; have h2 := s₂.1.2; omega
      · exact (hne2 (h2a.trans h2b.symm)).elim
    rcases s₁ with ⟨p₁, j₁⟩; rcases s₂ with ⟨p₂, j₂⟩
    dsimp only at hpair_eq hpv1 hpv2
    rcases hpair_eq with ⟨rfl, hpv_eq⟩
    rw [hpv1, hpv2] at hpv_eq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hpv_eq)))
  have hfOrig_surj : Function.Surjective fOrig := by
    intro e
    obtain ⟨⟨v, p⟩, hvp⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hIntPos e))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
    have hp_ge : extDeg v ≤ p.1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨b, hb⟩ := (hExtPort v p).mp hlt; rw [hvp] at hb; cases hb
    have hq_lt : p.1 - extDeg v < ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c' j := by
      have h1 := p7_sum_bwLoc_eq' adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
        id rfl v (fun _ => True)
      simp only [Finset.filter_true, id_eq] at h1
      rw [Fintype.sum_prod_type] at h1
      have h1' : (∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c' j) = ∑ u : Fin numVerts, inBundleW v u := by
        convert h1
      have h2 := hdeg_eq v; have h3 := p.2; omega
    obtain ⟨c', j, hpa, hpb⟩ := p7_find_slot hD (bwLoc v) (p.1 - extDeg v) hq_lt
    have hbw_pos : 0 < bwLoc v c' j := by omega
    dsimp only [bwLoc] at hbw_pos
    cases hn : nbrOf (hostOf v) c' with
    | none => simp only [hn] at hbw_pos; omega
    | some h' =>
      simp only [hn] at hbw_pos
      cases hu : vertAt h' j with
      | none => simp only [hu] at hbw_pos; omega
      | some u =>
        simp only [hu] at hbw_pos
        have hh' := hnbr_some (hostOf v) c' h' hn
        have hu' := hvert_some h' j u hu
        have hc' : col (hostOf u) = c' := by rw [hu'.1]; exact hh'.2
        have hj' : locIdx u = j := hu'.2
        have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hbw_pos; omega
        have hpref_eq : p7_prefBW (bwLoc v) c' j =
            ∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
              (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u' := by
          rw [hc', hj']
          exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
            id rfl v c' j
        let k := (p.1 - extDeg v) - p7_prefBW (bwLoc v) c' j
        have hk : k < inBundleW v u := by
          have hbw_eq : bwLoc v c' j = inBundleW v u := by dsimp only [bwLoc]; simp only [hn, hu]
          dsimp only [k]; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
        · let s : OrigSlot := ⟨⟨(v, u), hvu⟩, ⟨k, hk⟩⟩
          obtain ⟨pv, _, hpv, _, hwv, _⟩ := hfOrig_spec s
          have hp_eq : pv = p := Fin.ext (by dsimp only [s, k] at hpv ⊢; rw [← hpref_eq] at hpv; omega)
          rw [hp_eq, hvp] at hwv
          exact ⟨s, (Sum.inl.inj hwv).symm⟩
        · let s : OrigSlot := ⟨⟨(u, v), huv⟩, ⟨k, hbw_symm v u ▸ hk⟩⟩
          obtain ⟨_, pu, _, hpu, _, hwu⟩ := hfOrig_spec s
          have hp_eq : pu = p := Fin.ext (by
            dsimp only [s, k] at hpu ⊢; rw [← hpref_eq] at hpu; omega)
          rw [hp_eq, hvp] at hwu
          exact ⟨s, (Sum.inl.inj hwu).symm⟩
  let eOrig : OrigSlot ≃ Fin numIntEdges := Equiv.ofBijective fOrig ⟨hfOrig_inj, hfOrig_surj⟩
  -- Bijection `eSplit : OrigSlot ⊕ PadSlot ≃ Fin numIntEdges'`
  let fSplit : OrigSlot ⊕ PadSlot → Fin numIntEdges' := fun x =>
    match x with
    | Sum.inl s => Classical.choose (hCan' s.1.1.1 s.1.1.2 s.2.1 (lt_of_lt_of_le s.2.2 (p7_le_padW R _ hR)))
    | Sum.inr s => Classical.choose (hCan' s.1.1.1 s.1.1.2 (inBundleW s.1.1.1 s.1.1.2 + s.2.1) (by
        have h1 := s.2.2; have h2 := p7_le_padW R (inBundleW s.1.1.1 s.1.1.2) hR
        unfold p7_padW at h2; dsimp only [inBundleW'] at h1 ⊢; omega))
  have hfSplit_spec : ∀ (v u : Fin numVerts) (hvu : v.1 < u.1) (k : ℕ) (hk : k < inBundleW' v u),
      let e' := if hlt : k < inBundleW v u then fSplit (Sum.inl ⟨⟨(v, u), hvu⟩, ⟨k, hlt⟩⟩)
                else fSplit (Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, by
                  dsimp only [inBundleW'] at hk ⊢; omega⟩⟩)
      ∃ (pv : Fin (deg' v)) (pu : Fin (deg' u)),
        pv.1 = extDeg v + (∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
          inBundleW' v u') + k ∧
        pu.1 = extDeg u + (∑ v' ∈ Finset.univ.filter (fun v' =>
          (col (hostOf v')).1 * (100 * D) + (locIdx v').1 < (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
          inBundleW' u v') + k ∧
        wire' v pv = Sum.inl e' ∧ wire' u pu = Sum.inl e' := by
    intro v u hvu k hk
    by_cases hlt : k < inBundleW v u
    · simp only [dif_pos hlt, fSplit]; exact Classical.choose_spec (hCan' v u k hk)
    · simp only [dif_neg hlt, fSplit]
      have hadd : inBundleW v u + (k - inBundleW v u) = k := by omega
      have hsp := Classical.choose_spec (hCan' v u (inBundleW v u + (k - inBundleW v u)) (by rw [hadd]; exact hk))
      simpa only [hadd] using hsp
  have hfSplit_inj : Function.Injective fSplit := by
    have hget : ∀ x : OrigSlot ⊕ PadSlot,
        ∃ (p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 }) (k : ℕ) (hk : k < inBundleW' p.1.1 p.1.2)
          (pv : Fin (deg' p.1.1)) (pu : Fin (deg' p.1.2)),
          pv.1 = extDeg p.1.1 + (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 < (col (hostOf p.1.2)).1 * (100 * D) + (locIdx p.1.2).1),
            inBundleW' p.1.1 u') + k ∧
          wire' p.1.1 pv = Sum.inl (fSplit x) ∧ wire' p.1.2 pu = Sum.inl (fSplit x) ∧
          (match x with
           | Sum.inl s => p = s.1 ∧ k = s.2.1
           | Sum.inr s => p = s.1 ∧ k = inBundleW s.1.1.1 s.1.1.2 + s.2.1) := by
      rintro (s | s)
      · obtain ⟨pv, pu, hpv, _, hw1, hw2⟩ := Classical.choose_spec (hCan' s.1.1.1 s.1.1.2 s.2.1 (lt_of_lt_of_le s.2.2 (p7_le_padW R _ hR)))
        exact ⟨s.1, s.2.1, lt_of_lt_of_le s.2.2 (p7_le_padW R _ hR), pv, pu, hpv, hw1, hw2, rfl, rfl⟩
      · have hks : inBundleW s.1.1.1 s.1.1.2 + s.2.1 < inBundleW' s.1.1.1 s.1.1.2 := by
          have h1 := s.2.2; have h2 := p7_le_padW R (inBundleW s.1.1.1 s.1.1.2) hR
          unfold p7_padW at h2; dsimp only [inBundleW'] at h1 ⊢; omega
        obtain ⟨pv, pu, hpv, _, hw1, hw2⟩ := Classical.choose_spec (hCan' s.1.1.1 s.1.1.2 (inBundleW s.1.1.1 s.1.1.2 + s.2.1) hks)
        exact ⟨s.1, inBundleW s.1.1.1 s.1.1.2 + s.2.1, hks, pv, pu, hpv, hw1, hw2, rfl, rfl⟩
    intro x₁ x₂ heq
    obtain ⟨p₁, k₁, _, pv₁, pu₁, hpv1, hw1a, hw1b, hx1⟩ := hget x₁
    obtain ⟨p₂, k₂, _, pv₂, pu₂, hpv2, hw2a, hw2b, hx2⟩ := hget x₂
    rw [heq] at hw1a hw1b
    have hne1 : (⟨p₁.1.1, pv₁⟩ : Σ v, Fin (deg' v)) ≠ ⟨p₁.1.2, pu₁⟩ := fun h =>
      ne_of_lt p₁.2 (congrArg Fin.val (congrArg Sigma.fst h))
    let S := Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) => wire' vp.1 vp.2 = Sum.inl (fSplit x₂)
    have hsub : ({⟨p₁.1.1, pv₁⟩, ⟨p₁.1.2, pu₁⟩} : Finset (Σ v, Fin (deg' v))) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hS_eq : S = {⟨p₁.1.1, pv₁⟩, ⟨p₁.1.2, pu₁⟩} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1]; exact hInt' (fSplit x₂))).symm
    have hmem2a : (⟨p₂.1.1, pv₂⟩ : Σ v, Fin (deg' v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2a⟩
    have hmem2b : (⟨p₂.1.2, pu₂⟩ : Σ v, Fin (deg' v)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2b⟩
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hmem2a hmem2b
    have hne2 : (⟨p₂.1.1, pv₂⟩ : Σ v, Fin (deg' v)) ≠ ⟨p₂.1.2, pu₂⟩ := fun h =>
      ne_of_lt p₂.2 (congrArg Fin.val (congrArg Sigma.fst h))
    have hpk : p₁ = p₂ ∧ k₁ = k₂ := by
      rcases hmem2a with h2a | h2a <;> rcases hmem2b with h2b | h2b
      · exact (hne2 (h2a.trans h2b.symm)).elim
      · have hv1 : p₂.1.1 = p₁.1.1 := congrArg Sigma.fst h2a
        have hv2 : p₂.1.2 = p₁.1.2 := congrArg Sigma.fst h2b
        have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hv1.symm hv2.symm)
        subst hp_eq
        have hpv : pv₂.1 = pv₁.1 := by have := congrArg (fun x : Σ v, Fin (deg' v) => x.2.1) h2a; simpa using this
        exact ⟨rfl, by omega⟩
      · have hv1 : p₂.1.1 = p₁.1.2 := congrArg Sigma.fst h2a
        have hv2 : p₂.1.2 = p₁.1.1 := congrArg Sigma.fst h2b
        have hv1' : p₂.1.1.1 = p₁.1.2.1 := congrArg Fin.val hv1
        have hv2' : p₂.1.2.1 = p₁.1.1.1 := congrArg Fin.val hv2
        have h1 := p₁.2; have h2 := p₂.2; omega
      · exact (hne2 (h2a.trans h2b.symm)).elim
    rcases x₁ with s₁ | s₁ <;> rcases x₂ with s₂ | s₂ <;> dsimp only at hx1 hx2
    · rcases hx1 with ⟨rfl, rfl⟩; rcases hx2 with ⟨h1, h2⟩; rcases hpk with ⟨h1', h2'⟩
      rcases s₁ with ⟨q₁, j₁⟩; rcases s₂ with ⟨q₂, j₂⟩; dsimp only at h1 h1' h2 h2'
      have hq : q₁ = q₂ := h1'.trans h1; subst hq
      exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (h2'.trans h2))))
    · rcases hx1 with ⟨rfl, rfl⟩; rcases hx2 with ⟨h1, h2⟩; rcases hpk with ⟨h1', h2'⟩
      rcases s₁ with ⟨q₁, j₁⟩; rcases s₂ with ⟨q₂, j₂⟩; dsimp only at h1 h1' h2 h2'
      have hq : q₁ = q₂ := h1'.trans h1; subst hq
      have hlt := j₁.2; omega
    · rcases hx1 with ⟨rfl, rfl⟩; rcases hx2 with ⟨h1, h2⟩; rcases hpk with ⟨h1', h2'⟩
      rcases s₁ with ⟨q₁, j₁⟩; rcases s₂ with ⟨q₂, j₂⟩; dsimp only at h1 h1' h2 h2'
      have hq : q₁ = q₂ := h1'.trans h1; subst hq
      have hlt := j₂.2; omega
    · rcases hx1 with ⟨rfl, rfl⟩; rcases hx2 with ⟨h1, h2⟩; rcases hpk with ⟨h1', h2'⟩
      rcases s₁ with ⟨q₁, j₁⟩; rcases s₂ with ⟨q₂, j₂⟩; dsimp only at h1 h1' h2 h2'
      have hq : q₁ = q₂ := h1'.trans h1; subst hq
      have h2'' : inBundleW q₁.1.1 q₁.1.2 + j₁.1 = inBundleW q₁.1.1 q₁.1.2 + j₂.1 := h2'.trans h2
      have hj_eq : j₁.1 = j₂.1 := Nat.add_left_cancel h2''
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq)))
  have hfSplit_surj : Function.Surjective fSplit := by
    intro e'
    obtain ⟨⟨v, p⟩, hvp⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hIntPos' e'))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
    have hp_ge : extDeg v ≤ p.1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨b, hb⟩ := (hExtAgree v p).1.mp hlt; rw [hvp] at hb; cases hb
    let padBW : Fin numCols → Fin (100 * D) → ℕ := fun c' j => p7_padW R (bwLoc v c' j)
    have hq_lt : p.1 - extDeg v < ∑ c' : Fin numCols, ∑ j : Fin (100 * D), padBW c' j := by
      have := hDegEq v; have := p.2; dsimp only [padBW, p7_padW]; omega
    obtain ⟨c', j, hpa, hpb⟩ := p7_find_slot hD padBW (p.1 - extDeg v) hq_lt
    have hpad_pos : 0 < p7_padW R (bwLoc v c' j) := by
      change 0 < padBW c' j; omega
    have hbw_pos : 0 < bwLoc v c' j := (p7_padW_pos_iff R _ hR).mp hpad_pos
    dsimp only [bwLoc] at hbw_pos
    cases hn : nbrOf (hostOf v) c' with
    | none => simp only [hn] at hbw_pos; omega
    | some h' =>
      simp only [hn] at hbw_pos
      cases hu : vertAt h' j with
      | none => simp only [hu] at hbw_pos; omega
      | some u =>
        simp only [hu] at hbw_pos
        have hh' := hnbr_some (hostOf v) c' h' hn
        have hu' := hvert_some h' j u hu
        have hc' : col (hostOf u) = c' := by rw [hu'.1]; exact hh'.2
        have hj' : locIdx u = j := hu'.2
        have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hbw_pos; omega
        have hpref_eq : p7_prefBW padBW c' j =
            ∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
              (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW' v u' := by
          rw [hc', hj']
          exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
            (p7_padW R) (p7_padW_zero R hR) v c' j
        let k := (p.1 - extDeg v) - p7_prefBW padBW c' j
        have hk : k < inBundleW' v u := by
          have hbw_eq : padBW c' j = inBundleW' v u := by
            dsimp only [padBW, bwLoc, inBundleW', p7_padW]; simp only [hn, hu]
          dsimp only [k]; omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
        · obtain ⟨pv, _, hpv, _, hwv, _⟩ := hfSplit_spec v u hvu k hk
          have hp_eq : pv = p := Fin.ext (by rw [← hpref_eq] at hpv; dsimp only [k] at hpv ⊢; omega)
          rw [hp_eq, hvp] at hwv
          by_cases hlt : k < inBundleW v u
          · rw [dif_pos hlt] at hwv; exact ⟨Sum.inl ⟨⟨(v, u), hvu⟩, ⟨k, hlt⟩⟩, (Sum.inl.inj hwv).symm⟩
          · rw [dif_neg hlt] at hwv
            exact ⟨Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, by dsimp only [inBundleW'] at hk ⊢; omega⟩⟩,
              (Sum.inl.inj hwv).symm⟩
        · have hk' : k < inBundleW' u v := by dsimp only [inBundleW']; rw [hbw_symm]; exact hk
          obtain ⟨_, pu, _, hpu, _, hwu⟩ := hfSplit_spec u v huv k hk'
          have hp_eq : pu = p := Fin.ext (by rw [← hpref_eq] at hpu; dsimp only [k] at hpu ⊢; omega)
          rw [hp_eq, hvp] at hwu
          by_cases hlt : k < inBundleW u v
          · rw [dif_pos hlt] at hwu; exact ⟨Sum.inl ⟨⟨(u, v), huv⟩, ⟨k, hlt⟩⟩, (Sum.inl.inj hwu).symm⟩
          · rw [dif_neg hlt] at hwu
            exact ⟨Sum.inr ⟨⟨(u, v), huv⟩, ⟨k - inBundleW u v, by dsimp only [inBundleW'] at hk' ⊢; omega⟩⟩,
              (Sum.inl.inj hwu).symm⟩
  let eSplit : OrigSlot ⊕ PadSlot ≃ Fin numIntEdges' := Equiv.ofBijective fSplit ⟨hfSplit_inj, hfSplit_surj⟩
  -- Now reindex `∑ assign' : Fin numIntEdges' → Bool` into `∑ assign : Fin numIntEdges → Bool, ∑ assignPad : PadSlot → Bool`!
  let assignEquiv : (Fin numIntEdges' → Bool) ≃ (Fin numIntEdges → Bool) × (PadSlot → Bool) :=
    { toFun := fun f => (fun e => f (eSplit (Sum.inl (eOrig.symm e))), fun s => f (eSplit (Sum.inr s)))
      invFun := fun fg e' => match eSplit.symm e' with
        | Sum.inl s => fg.1 (eOrig s)
        | Sum.inr s => fg.2 s
      left_inv := fun f => funext fun e' => by
        dsimp only
        cases h : eSplit.symm e' with
        | inl s =>
          have h1 : e' = eSplit (Sum.inl s) := (Equiv.symm_apply_eq eSplit).mp h
          simp only [eOrig.symm_apply_apply, ← h1]
        | inr s =>
          have h1 : e' = eSplit (Sum.inr s) := (Equiv.symm_apply_eq eSplit).mp h
          simp only [← h1]
      right_inv := fun ⟨f, g⟩ => Prod.ext
        (funext fun e => by simp [Equiv.symm_apply_apply])
        (funext fun s => by simp [Equiv.symm_apply_apply]) }
  dsimp only [TensorNet.eval, 𝒩, 𝒩']
  rw [← Equiv.sum_comp assignEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [Finset.sum_eq_single (fun _ : PadSlot => false)]
  · -- When all padding edges are `false`, every vertex's `padTable` equals `tables v`!
    refine Finset.prod_congr rfl fun v _ => ?_
    have hDeg_v : deg v = extDeg v + ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc v c' j := by
      have h1 := p7_sum_bwLoc_eq' adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
        id rfl v (fun _ => True)
      simp only [Finset.filter_true, id_eq] at h1
      rw [Fintype.sum_prod_type] at h1
      rw [hdeg_eq v, h1]
    have hExtA : ∀ (p : Fin (deg v)) (hp : p.1 < extDeg v),
        Sum.elim (assignEquiv.symm (assign, fun _ => false)) x (wire' v ⟨p.1, by have := hDegEq v; omega⟩) =
        Sum.elim assign x (wire v p) := by
      intro p hp
      have h1 := (hExtAgree v ⟨p.1, by have := hDegEq v; omega⟩).2 hp
      have h2 := hvExtBit_spec v ⟨p.1, hp⟩
      have heq : wire v ⟨p.1, by have := hdeg_eq v; omega⟩ = wire v p := congrArg (wire v) (Fin.ext rfl)
      rw [heq] at h2; rw [h1, h2]; rfl
    have hIntA : ∀ (c' : Fin numCols) (j : Fin (100 * D)) (k : ℕ) (hk : k < bwLoc v c' j),
        Sum.elim (assignEquiv.symm (assign, fun _ => false)) x
          (wire' v ⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j + k, by
            rw [hDegEq v]; have h1 := p7_pref_add_le (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j
            have h2 := p7_le_padW R (bwLoc v c' j) hR; unfold p7_padW at h2; omega⟩) =
        Sum.elim assign x (wire v ⟨extDeg v + p7_prefBW (bwLoc v) c' j + k, by
          rw [hDeg_v]; have := p7_pref_add_le (bwLoc v) c' j; omega⟩) := by
      intro c' j k hk
      have hbw_pos : 0 < bwLoc v c' j := lt_of_le_of_lt (Nat.zero_le _) hk
      dsimp only [bwLoc] at hbw_pos
      cases hn : nbrOf (hostOf v) c' with
      | none => simp only [hn] at hbw_pos; omega
      | some h' =>
        simp only [hn] at hbw_pos
        cases hu : vertAt h' j with
        | none => simp only [hu] at hbw_pos; omega
        | some u =>
          simp only [hu] at hbw_pos
          have hh' := hnbr_some (hostOf v) c' h' hn
          have hu' := hvert_some h' j u hu
          have hc' : col (hostOf u) = c' := by rw [hu'.1]; exact hh'.2
          have hj' : locIdx u = j := hu'.2
          have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hbw_pos; omega
          have hk_vu : k < inBundleW v u := by dsimp only [bwLoc] at hk; simp only [hn, hu] at hk; exact hk
          have hpref1 : p7_prefBW (bwLoc v) c' j =
              ∑ u' ∈ Finset.univ.filter (fun u' =>
                (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v u' := by
            rw [hc', hj']
            exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
              id rfl v c' j
          have hpref2 : p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j =
              ∑ u' ∈ Finset.univ.filter (fun u' =>
                (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW' v u' := by
            rw [hc', hj']
            exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
              (p7_padW R) (p7_padW_zero R hR) v c' j
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
          · let s : OrigSlot := ⟨⟨(v, u), hvu⟩, ⟨k, hk_vu⟩⟩
            obtain ⟨pv, _, hpv, _, hwv, _⟩ := hfOrig_spec s
            obtain ⟨pv', _, hpv', _, hwv', _⟩ := hfSplit_spec v u hvu k (lt_of_lt_of_le hk_vu (p7_le_padW R _ hR))
            rw [dif_pos hk_vu] at hwv'
            have h1 : (⟨extDeg v + p7_prefBW (bwLoc v) c' j + k,
                by rw [hpref1]; dsimp only [s] at hpv; rw [← hpv]; exact pv.2⟩ : Fin (deg v)) = pv :=
              Fin.ext (by dsimp only [s] at hpv ⊢; rw [hpv, hpref1])
            have h2 : (⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j + k,
                by rw [hpref2, ← hpv']; exact pv'.2⟩ : Fin (deg' v)) = pv' :=
              Fin.ext (by dsimp only; rw [hpv', hpref2])
            rw [h1, h2, hwv, hwv']
            have hsp : eSplit.symm (fSplit (Sum.inl s)) = Sum.inl s := eSplit.symm_apply_apply (Sum.inl s)
            simp only [Sum.elim_inl, assignEquiv, Equiv.coe_fn_symm_mk]
            change (match eSplit.symm (fSplit (Sum.inl s)) with | Sum.inl s => assign (eOrig s) | Sum.inr _ => false) =
              assign (fOrig s)
            rw [hsp]; rfl
          · let s : OrigSlot := ⟨⟨(u, v), huv⟩, ⟨k, hbw_symm v u ▸ hk_vu⟩⟩
            obtain ⟨_, pu, _, hpu, _, hwu⟩ := hfOrig_spec s
            obtain ⟨_, pu', _, hpu', _, hwu'⟩ := hfSplit_spec u v huv k (lt_of_lt_of_le (hbw_symm v u ▸ hk_vu) (p7_le_padW R _ hR))
            rw [dif_pos (hbw_symm v u ▸ hk_vu)] at hwu'
            have h1 : (⟨extDeg v + p7_prefBW (bwLoc v) c' j + k,
                by rw [hpref1]; dsimp only [s] at hpu; rw [← hpu]; exact pu.2⟩ : Fin (deg v)) = pu :=
              Fin.ext (by dsimp only [s] at hpu ⊢; rw [hpu, hpref1])
            have h2 : (⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j + k,
                by rw [hpref2, ← hpu']; exact pu'.2⟩ : Fin (deg' v)) = pu' :=
              Fin.ext (by dsimp only; rw [hpu', hpref2])
            rw [h1, h2, hwu, hwu']
            have hsp : eSplit.symm (fSplit (Sum.inl s)) = Sum.inl s := eSplit.symm_apply_apply (Sum.inl s)
            simp only [Sum.elim_inl, assignEquiv, Equiv.coe_fn_symm_mk]
            change (match eSplit.symm (fSplit (Sum.inl s)) with | Sum.inl s => assign (eOrig s) | Sum.inr _ => false) =
              assign (fOrig s)
            rw [hsp]; rfl
    rw [p7_padTable_eval hD K R (deg v) (extDeg v) hR (bwLoc v) hDeg_v (tables v) _ _ hExtA hIntA]
    rw [if_pos]
    intro c' j k hk hkge
    have hbw_pos : 0 < bwLoc v c' j := (p7_padW_pos_iff R _ hR).mp (lt_of_le_of_lt (Nat.zero_le _) hk)
    dsimp only [bwLoc] at hbw_pos
    cases hn : nbrOf (hostOf v) c' with
    | none => simp only [hn] at hbw_pos; omega
    | some h' =>
      simp only [hn] at hbw_pos
      cases hu : vertAt h' j with
      | none => simp only [hu] at hbw_pos; omega
      | some u =>
        simp only [hu] at hbw_pos
        have hh' := hnbr_some (hostOf v) c' h' hn
        have hu' := hvert_some h' j u hu
        have hc' : col (hostOf u) = c' := by rw [hu'.1]; exact hh'.2
        have hj' : locIdx u = j := hu'.2
        have hne_vu : v ≠ u := fun h => by subst h; rw [hbw_irrefl] at hbw_pos; omega
        have hk_vu : k < inBundleW' v u := by dsimp only [bwLoc] at hk; simp only [hn, hu] at hk; exact hk
        have hge_vu : ¬ k < inBundleW v u := by dsimp only [bwLoc] at hkge; simp only [hn, hu] at hkge; omega
        have hpref2 : p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j =
            ∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
              (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW' v u' := by
          rw [hc', hj']
          exact p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
            (p7_padW R) (p7_padW_zero R hR) v c' j
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_vu) with hvu | huv
        · obtain ⟨pv', _, hpv', _, hwv', _⟩ := hfSplit_spec v u hvu k hk_vu
          rw [dif_neg hge_vu] at hwv'
          have h2 : (⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j + k,
              by rw [hpref2, ← hpv']; exact pv'.2⟩ : Fin (deg' v)) = pv' :=
            Fin.ext (by dsimp only; rw [hpv', hpref2])
          rw [h2, hwv']
          have hsp : eSplit.symm (fSplit (Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, by dsimp only [inBundleW'] at hk_vu ⊢; omega⟩⟩)) =
              Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, by dsimp only [inBundleW'] at hk_vu ⊢; omega⟩⟩ :=
            eSplit.symm_apply_apply (Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, by dsimp only [inBundleW'] at hk_vu ⊢; omega⟩⟩)
          simp only [Sum.elim_inl, assignEquiv, Equiv.coe_fn_symm_mk]
          change (match eSplit.symm (fSplit (Sum.inr ⟨⟨(v, u), hvu⟩, ⟨k - inBundleW v u, _⟩⟩)) with
            | Sum.inl s => assign (eOrig s) | Sum.inr _ => false) = false
          rw [hsp]
        · have hk_uv : k < inBundleW' u v := by dsimp only [inBundleW']; rw [hbw_symm]; exact hk_vu
          have hge_uv : ¬ k < inBundleW u v := by rw [hbw_symm]; exact hge_vu
          obtain ⟨_, pu', _, hpu', _, hwu'⟩ := hfSplit_spec u v huv k hk_uv
          rw [dif_neg hge_uv] at hwu'
          have h2 : (⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) c' j + k,
              by rw [hpref2, ← hpu']; exact pu'.2⟩ : Fin (deg' v)) = pu' :=
            Fin.ext (by dsimp only; rw [hpu', hpref2])
          rw [h2, hwu']
          have hsp : eSplit.symm (fSplit (Sum.inr ⟨⟨(u, v), huv⟩, ⟨k - inBundleW u v, by dsimp only [inBundleW'] at hk_uv ⊢; omega⟩⟩)) =
              Sum.inr ⟨⟨(u, v), huv⟩, ⟨k - inBundleW u v, by dsimp only [inBundleW'] at hk_uv ⊢; omega⟩⟩ :=
            eSplit.symm_apply_apply (Sum.inr ⟨⟨(u, v), huv⟩, ⟨k - inBundleW u v, by dsimp only [inBundleW'] at hk_uv ⊢; omega⟩⟩)
          simp only [Sum.elim_inl, assignEquiv, Equiv.coe_fn_symm_mk]
          change (match eSplit.symm (fSplit (Sum.inr ⟨⟨(u, v), huv⟩, ⟨k - inBundleW u v, _⟩⟩)) with
            | Sum.inl s => assign (eOrig s) | Sum.inr _ => false) = false
          rw [hsp]
  · -- When some padding edge `s` has `assignPad s = true`, the product vanishes at `v = s.1.1.1`!
    intro assignPad _ hne
    have hex : ∃ s : PadSlot, assignPad s = true := by
      by_contra hall; push Not at hall
      apply hne; funext s; exact Bool.eq_false_iff.mpr (hall s)
    obtain ⟨s, hs_true⟩ := hex
    let v := s.1.1.1; let u := s.1.1.2
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hpos_vu : 0 < inBundleW v u := by
      have h1 : 0 < inBundleW' v u := by have h2 := s.2.2; dsimp only [v, u]; omega
      exact (p7_padW_pos_iff R _ hR).mp h1
    have hadj_vu : hostOf u = hostOf v ∨ adj (hostOf v) (hostOf u) = true := by
      rcases hbw_adj v u hpos_vu with h1 | h2; exact Or.inl h1.symm; exact Or.inr h2
    have hbw_uv : bwLoc v (col (hostOf u)) (locIdx u) = inBundleW v u := by
      dsimp only [bwLoc]; simp only [hnbr_eq (hostOf v) (hostOf u) hadj_vu, hvert_eq u]
    let k := inBundleW v u + s.2.1
    have hk_lt : k < inBundleW' v u := by
      have h1 := s.2.2; have h2 := p7_le_padW R (inBundleW v u) hR
      unfold p7_padW at h2; dsimp only [inBundleW', k, v, u] at h1 ⊢; omega
    obtain ⟨pv', _, hpv', _, hwv', _⟩ := hfSplit_spec v u s.1.2 k hk_lt
    rw [dif_neg (by dsimp only [k]; omega)] at hwv'
    have hpref2 : p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) (col (hostOf u)) (locIdx u) =
        ∑ u' ∈ Finset.univ.filter (fun u' =>
          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
          (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW' v u' :=
      p7_sum_bwLoc_pref adj hadj_symm col hcol hostOf locIdx inBundleW hloc_inj hbw_adj
        (p7_padW R) (p7_padW_zero R hR) v (col (hostOf u)) (locIdx u)
    unfold p7_padTable
    rw [dif_neg]
    rintro ⟨_, hpad, _⟩
    have hfalse := hpad (col (hostOf u)) (locIdx u) k (by dsimp only; rw [hbw_uv]; exact hk_lt) (by rw [hbw_uv]; dsimp only [k]; omega)
    have h2 : (⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) (col (hostOf u)) (locIdx u) + k,
        by rw [hpref2, ← hpv']; exact pv'.2⟩ : Fin (deg' v)) = pv' :=
      Fin.ext (by dsimp only; rw [hpv', hpref2])
    have hval_true : Sum.elim (assignEquiv.symm (assign, assignPad)) x (wire' v pv') = true := by
      rw [hwv']; simp only [Sum.elim_inl, assignEquiv, Equiv.coe_fn_symm_mk]
      have hs_eq : (⟨s.1, ⟨k - inBundleW v u, by dsimp only [inBundleW', k, v, u] at hk_lt ⊢; omega⟩⟩ : PadSlot) = s :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only [k]; omega)))
      have hsp : eSplit.symm (fSplit (Sum.inr ⟨s.1, ⟨k - inBundleW v u, by dsimp only [inBundleW', k, v, u] at hk_lt ⊢; omega⟩⟩)) =
          Sum.inr ⟨s.1, ⟨k - inBundleW v u, by dsimp only [inBundleW', k, v, u] at hk_lt ⊢; omega⟩⟩ :=
        eSplit.symm_apply_apply (Sum.inr ⟨s.1, ⟨k - inBundleW v u, by dsimp only [inBundleW', k, v, u] at hk_lt ⊢; omega⟩⟩)
      change (match eSplit.symm (fSplit (Sum.inr ⟨s.1, ⟨k - inBundleW v u, _⟩⟩)) with
        | Sum.inl s' => assign (eOrig s') | Sum.inr s' => assignPad s') = true
      rw [hsp]; dsimp only; rw [hs_eq]; exact hs_true
    have hfalse' : Sum.elim (assignEquiv.symm (assign, assignPad)) x
        (wire' v ⟨extDeg v + p7_prefBW (fun c'' j'' => ((bwLoc v c'' j'' + R - 1) / R) * R) (col (hostOf u)) (locIdx u) + k,
          by rw [hpref2, ← hpv']; exact pv'.2⟩) = false := hfalse
    rw [h2, hval_true] at hfalse'; cases hfalse'
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Section 2 (Part 7b): Unified Sphere-`B` Seam Elimination & Potential Inequalities -/

private lemma p7_twoPt_twin_of_prod_ne_zero {K : Type} [Field K] {R' m_B E'_B : ℕ}
    (w_B : StrictPartPow (2 * R') m_B)
    (htwin_w : ∀ r : Fin R',
      (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2)
    (F_B : StrictPartPow (2 * R') E'_B)
    (hnot : ¬ ∀ r : Fin R',
      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    (∏ sp' : Fin (2 * R'),
      (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
        (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0 ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) = 0 := by
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  have hw := htwin_w r
  have hodd : ((∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) + 0) % 2 = 1 ∨
      ((∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) + 0) % 2 = 1 := by omega
  rcases hodd with h1 | h2
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨2 * r.1, by omega⟩ : Fin (2 * R'))) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h1, Int.cast_zero]
  · refine Finset.prod_eq_zero (Finset.mem_univ (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * R'))) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h2, Int.cast_zero]

private lemma p7_twoPt_prod_zero_of_odd {K : Type} [Field K] {R' m_B E'_B : ℕ}
    (w_B : StrictPartPow (2 * R') m_B) (F_B : StrictPartPow (2 * R') E'_B)
    (hodd : (E'_B + m_B) % 2 = 1) :
    (∏ sp' : Fin (2 * R'),
      (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
        (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0 ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) = 0 := by
  have hsum : (∑ sp' : Fin (2 * R'),
      ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1)))) = E'_B + m_B := by
    rw [Finset.sum_add_distrib, F_B.2, w_B.2]
  have hex : ∃ sp' : Fin (2 * R'),
      ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1)) + 0) % 2 = 1 := by
    by_contra hall; push Not at hall
    have hev : (∑ sp' : Fin (2 * R'),
        ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1)))) % 2 = 0 := by
      have : ∀ sp' : Fin (2 * R'), 2 ∣ ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) :=
        fun sp' => Nat.dvd_of_mod_eq_zero (by have := hall sp'; omega)
      exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun sp' _ => this sp')
    rw [hsum] at hev; omega
  obtain ⟨sp', hsp'⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ sp') ?_
  rw [local_conc_step3.2.1 _ _ _ _ _ _ hsp', Int.cast_zero]

private lemma list_map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (L : List α) (k : ℕ), (L.map f).eraseIdx k = (L.eraseIdx k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: t, k + 1 => by simp [list_map_eraseIdx f t k]

private lemma pfaffianList_map_clean {K : Type} [Field K] {α β : Type} (f : α → β)
    (A : β → β → K) : ∀ (n : ℕ) (L : List α), L.length = n →
    pfaffianList A (L.map f) = pfaffianList (fun x y => A (f x) (f y)) L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen
    cases L with
    | nil => simp [pfaffianList]
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [List.map_cons]
        unfold pfaffianList
        refine Finset.sum_equiv (Fin.castOrderIso (by simp : (f b :: tl.map f).length = (b :: tl).length)).toEquiv
          (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun k _ => ?_
        have hk : k.1 < (b :: tl).length := by have := k.2; simp only [List.length_cons, List.length_map] at this ⊢; exact this
        have hget : (f b :: tl.map f).get k = f ((b :: tl).get ⟨k.1, hk⟩) := by
          simp only [List.get_eq_getElem]
          change ((b :: tl).map f)[k.1]'(by simp only [List.length_map]; exact hk) = f ((b :: tl)[k.1]'hk)
          exact List.getElem_map _
        have herase : (f b :: tl.map f).eraseIdx k.1 = ((b :: tl).eraseIdx k.1).map f :=
          list_map_eraseIdx f (b :: tl) k.1
        have hrec := ih ((b :: tl).eraseIdx k.1).length (by
          rw [List.length_eraseIdx_of_lt hk]; simp only [List.length_cons] at hlen ⊢; omega) ((b :: tl).eraseIdx k.1) rfl
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, herase, hrec]
        rw [hget]; rfl

private lemma list_eq_of_perm_pairwise_lt {α : Type} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ hp _ _; exact hp.nil_eq
  | cons a t₁ ih =>
    intro l₂ hp h1 h2
    cases l₂ with
    | nil => exact (hp.symm.nil_eq ▸ rfl)
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
        have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb'
          · rfl
          · exact (lt_asymm (h1.1 b hb') (h2.1 a ha')).elim
      subst hab
      congr 1
      exact ih (hp.cons_inv) h1.2 h2.2

private lemma p7_pfaff_restrict {K : Type} [Field K] {S : ℕ}
    (ζ : Fin S → K) (activeB : Finset (Fin S)) (eAct : activeB ≃ Fin activeB.card)
    (m : Fin S → ℕ) (I : ∀ w : Fin S, StrictPart (m w))
    (hsupp : ∀ w : Fin S, w ∉ activeB → m w = 0)
    (hmon : ∀ a b : activeB, a.1 < b.1 → (eAct a).1 < (eAct b).1) :
    pfaffianList (cauchyPairEntry ζ) (cauchyVerts I) =
    pfaffianList (cauchyPairEntry (fun i => ζ (eAct.symm i).1))
      (cauchyVerts (m := fun i => m (eAct.symm i).1) (fun i => I (eAct.symm i).1)) := by
  have hI0 : ∀ w : Fin S, w ∉ activeB → (I w).1 = ∅ := by
    intro w hw; have hm0 := hsupp w hw; by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hge : 2 * x + 1 ≤ ∑ y ∈ (I w).1, (2 * y + 1) :=
      Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hx
    rw [(I w).2] at hge; omega
  let L₁ : List (Fin S × ℕ) := cauchyVerts I
  let L₂ : List (Fin activeB.card × ℕ) :=
    cauchyVerts (m := fun i => m (eAct.symm i).1) (fun i => I (eAct.symm i).1)
  have hmap : L₁ = L₂.map (fun p => ((eAct.symm p.1).1, p.2)) := by
    dsimp only [L₁, L₂, cauchyVerts]
    rw [List.map_flatMap]
    have hstep : ∀ (xs : List (Fin S)) (ys : List (Fin activeB.card)),
        ys.map (fun i => (eAct.symm i).1) = xs.filter (fun w => decide (w ∈ activeB)) →
        xs.flatMap (fun w => ((I w).1.sort (· ≤ ·)).map fun g => (w, g)) =
        ys.flatMap (fun i => List.map (fun p => ((eAct.symm p.1).1, p.2))
          (((I (eAct.symm i).1).1.sort (· ≤ ·)).map fun g => (i, g))) := by
      intro xs; induction xs with
      | nil => intro ys hy; cases ys with | nil => rfl | cons _ _ => simp at hy
      | cons w xs ih =>
        intro ys hy
        by_cases hw : w ∈ activeB
        · simp only [List.filter_cons, decide_eq_true hw, ite_true] at hy
          cases ys with
          | nil => simp at hy
          | cons y ys' =>
            simp only [List.map_cons, List.cons.injEq] at hy
            rcases hy with ⟨hy1, hy2⟩
            simp only [List.flatMap_cons]
            rw [ih ys' hy2]
            congr 1
            simp only [List.map_map, Function.comp_def]
            cases hy1; rfl
        · simp only [List.filter_cons, decide_eq_false hw] at hy
          simp only [List.flatMap_cons, hI0 w hw, Finset.sort_empty, List.map_nil, List.nil_append]
          exact ih ys hy
    refine hstep (List.finRange S) (List.finRange activeB.card) ?_
    have hpw1 : ((List.finRange activeB.card).map fun i => (eAct.symm i).1).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab => ?_) (List.pairwise_lt_finRange _)
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have := eAct.symm.injective (Subtype.ext heq); rw [this] at hab; exact lt_irrefl _ hab
      · have h1 := hmon (eAct.symm b) (eAct.symm a) hlt; simp only [Equiv.apply_symm_apply] at h1
        exact lt_asymm hab h1
    have hpw2 : ((List.finRange S).filter fun w => decide (w ∈ activeB)).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange S).filter _
    have hmem : ∀ w : Fin S, w ∈ (List.finRange activeB.card).map (fun i => (eAct.symm i).1) ↔
        w ∈ (List.finRange S).filter (fun w => decide (w ∈ activeB)) := by
      intro w; simp only [List.mem_map, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eAct.symm i).2, fun hw => ⟨eAct ⟨w, hw⟩, by simp⟩⟩
    exact list_eq_of_perm_pairwise_lt
      ((List.perm_ext_iff_of_nodup (hpw1.imp ne_of_lt) (hpw2.imp ne_of_lt)).mpr hmem) hpw1 hpw2
  change pfaffianList (cauchyPairEntry ζ) L₁ = _
  rw [hmap, pfaffianList_map_clean _ _ L₂.length L₂ rfl]
  congr 1; funext x y; unfold cauchyPairEntry
  have hinj : (eAct.symm x.1).1 = (eAct.symm y.1).1 ↔ x.1 = y.1 :=
    ⟨fun h => eAct.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
  simp [hinj]

private lemma part7b_case_lt (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
    (he : e_seam ∈ activeB) (ho : o_c ∈ activeB) (hne : e_seam ≠ o_c)
    (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ)
    (hEB_e : E_B e_seam = 0) (hsupp : ∀ u : Fin S, u ∉ activeB → E_B u = 0) (hlt : E'_B < m_B) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_tot := ∑ u ∈ activeB, E_B u
    let BOut :=
      (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) ⊕
      (Fin S × Fin (E_tot + 3 * m_B + 1))
    ∃ (bValid : BOut → Bool)
      (bTarget : BOut → Fin S)
      (bCleared : BOut → Finset (Fin S))
      (bNewE : BOut → ℕ)
      (bEval : ∀ br : BOut,
        StrictPartPow (2 * R') m_B →
        (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
        StrictPartPow (2 * R') (bNewE br) → K),
      (∀ br w_B I₁ I₂ F_out,
        (∀ u, (u = bTarget br ∨ u ∈ bCleared br) → I₁ u = I₂ u) →
        bEval br w_B I₁ F_out = bEval br w_B I₂ F_out) ∧
      (∀ br : BOut, bValid br = true →
        let E''_B : Fin S → ℕ := fun w =>
          if w = bTarget br then bNewE br
          else if w ∈ bCleared br then 0
          else E_B w
        bTarget br ∈ activeB.erase e_seam ∧
        e_seam ∈ bCleared br ∧
        bTarget br ∉ bCleared br ∧
        E''_B e_seam = 0 ∧
        (∀ u : Fin S, u ∉ activeB → E''_B u = 0) ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E''_B u) ≤
            E_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E_B u) + c_w * m_B)) ∧
      ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
        (w_B : StrictPartPow (2 * R') m_B),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
        ∑ br : BOut,
          if bValid br = true then
            ∑ F_out : StrictPartPow (2 * R') (bNewE br),
              if ∀ r : Fin R',
                  (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                bEval br w_B I_B F_out *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w =>
                        if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                        else if w ∈ bCleared br then 0
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w =>
                        if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                        else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                        else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
              else 0
          else 0 := by
  intro twoPt E_tot BOut
  obtain ⟨clearEval, hcl_congr, hcl_id⟩ :=
    local_conc_step6.2.2 p K S ζ hζ activeB e_seam o_c he ho hne
  let E_mod : Fin S → ℕ := fun w => if w = e_seam then E'_B else E_B w
  have hE_mod_tot : (∑ u ∈ activeB, E_mod u) = E_tot + E'_B := by
    dsimp only [E_mod, E_tot]
    rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase activeB E_B he, if_pos rfl, hEB_e, zero_add, add_comm]
    congr 1; exact Finset.sum_congr rfl fun u hu => if_neg (Finset.ne_of_mem_erase hu)
  let bValid : BOut → Bool := fun br =>
    match br with
    | Sum.inr _ => false
    | Sum.inl ⟨k, seq, eSeq⟩ =>
      decide (Function.Injective seq ∧
        (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase e_seam) ∧
        seq ⟨k.1, by omega⟩ = o_c ∧
        (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
        (∀ t : Fin (k.1 + 1), (eSeq t).1 ≤ E_tot + E'_B) ∧
        (eSeq ⟨k.1, by omega⟩).1 ≤ E_B o_c + E'_B +
          ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t))
  let bTarget : BOut → Fin S := fun _ => o_c
  let bCleared : BOut → Finset (Fin S) := fun br =>
    match br with
    | Sum.inr _ => {e_seam}
    | Sum.inl ⟨k, seq, _⟩ => insert e_seam ((Finset.univ.filter fun t : Fin (k.1 + 1) => t.1 < k.1).image seq)
  let bNewE : BOut → ℕ := fun br =>
    match br with
    | Sum.inr _ => 0
    | Sum.inl ⟨k, _, eSeq⟩ => (eSeq ⟨k.1, by omega⟩).1
  let bEval : ∀ br : BOut, StrictPartPow (2 * R') m_B → (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
      StrictPartPow (2 * R') (bNewE br) → K := fun br w_B I_B F_out =>
    match br with
    | Sum.inr _ => 0
    | Sum.inl ⟨k, seq, eSeq⟩ =>
      ∑ F_B : StrictPartPow (2 * R') E'_B,
        if ∀ r : Fin R',
            (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
          clearEval R' E_mod (k.1 + 1) seq (fun t => (eSeq t).1)
            (fun u => if hu : u = e_seam then ⟨F_B.1, by simp [E_mod, hu, F_B.2]⟩
              else ⟨(I_B u).1, by simp [E_mod, hu, (I_B u).2]⟩)
            ⟨F_out.1, by simp [bNewE, F_out.2]⟩
        else 0
  refine ⟨bValid, bTarget, bCleared, bNewE, bEval, ?_, ?_, ?_⟩
  · intro br w_B I₁ I₂ F_out hag
    rcases br with ⟨k, seq, eSeq⟩ | _
    · dsimp only [bEval]
      refine Finset.sum_congr rfl fun F_B _ => ?_
      by_cases htp : ∀ r : Fin R',
          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
      · rw [if_pos htp, if_pos htp]
        congr 1
        refine hcl_congr R' E_mod (k.1 + 1) seq (fun t => (eSeq t).1) _ _ _ ?_
        intro u hu
        by_cases hue : u = e_seam
        · simp [hue]
        · simp only [dif_neg hue]
          have hmem : u = o_c ∨ u ∈ bCleared (Sum.inl ⟨k, seq, eSeq⟩) := by
            rcases hu with rfl | rfl | ⟨t, ht, rfl⟩
            · exact (hue rfl).elim
            · exact Or.inl rfl
            · right; simp only [bCleared, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨t, by omega, rfl⟩
          have hIu : I₁ u = I₂ u := hag u hmem
          exact Subtype.ext (congrArg (fun x : StrictPartPow (2 * R') (E_B u) => x.1) hIu)
      · rw [if_neg htp, if_neg htp]
    · rfl
  · intro br hbv
    rcases br with ⟨k, seq, eSeq⟩ | _
    · simp only [bValid, decide_eq_true_eq] at hbv
      rcases hbv with ⟨hinj, hmem_act, hlast, hno_o, _, hEle⟩
      have ho_not_cl : o_c ∉ bCleared (Sum.inl ⟨k, seq, eSeq⟩) := by
        simp only [bCleared, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_exists, not_and]
        exact ⟨hne.symm, fun t ht h => hno_o t ht h⟩
      refine ⟨Finset.mem_erase.mpr ⟨hne.symm, ho⟩, Finset.mem_insert_self _ _, ho_not_cl,
        by simp [bTarget, bCleared, hne], fun u hu => by
          dsimp only; split_ifs with h1 h2
          · subst h1; exact (hu ho).elim
          · rfl
          · exact hsupp u hu, ?_⟩
      intro c_w hcw
      let S_vis := (Finset.univ.filter fun t : Fin (k.1 + 1) => t.1 < k.1).image seq
      have hS_sub : S_vis ⊆ activeB.erase o_c := by
        intro u hu
        simp only [S_vis, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        exact Finset.mem_erase.mpr ⟨hno_o t ht, (Finset.mem_erase.mp (hmem_act t)).2⟩
      have hsum_vis : (∑ u ∈ S_vis, E_B u) = ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t) :=
        Finset.sum_image (fun a _ b _ h => hinj h)
      have hsum_rem : (∑ u ∈ activeB.erase o_c,
          if u = o_c then (eSeq ⟨k.1, by omega⟩).1 else if u ∈ insert e_seam S_vis then 0 else E_B u) +
          ∑ u ∈ S_vis, E_B u ≤ ∑ u ∈ activeB.erase o_c, E_B u := by
        have h1 : (∑ u ∈ activeB.erase o_c,
            if u = o_c then (eSeq ⟨k.1, by omega⟩).1 else if u ∈ insert e_seam S_vis then 0 else E_B u) ≤
            ∑ u ∈ (activeB.erase o_c) \ S_vis, E_B u := by
          rw [← Finset.sum_sdiff hS_sub]
          have h0 : (∑ u ∈ S_vis,
              if u = o_c then (eSeq ⟨k.1, by omega⟩).1 else if u ∈ insert e_seam S_vis then 0 else E_B u) = 0 :=
            Finset.sum_eq_zero fun u hu => by
              rw [if_neg (Finset.ne_of_mem_erase (hS_sub hu)), if_pos (Finset.mem_insert_of_mem hu)]
          rw [h0, add_zero]
          refine Finset.sum_le_sum fun u hu => ?_
          rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hu).1)]
          split_ifs <;> omega
        have h2 : (∑ u ∈ (activeB.erase o_c) \ S_vis, E_B u) + ∑ u ∈ S_vis, E_B u =
            ∑ u ∈ activeB.erase o_c, E_B u := Finset.sum_sdiff hS_sub
        omega
      simp only [bTarget, bCleared, bNewE, ite_true]
      change (eSeq ⟨k.1, by omega⟩).1 + c_w * (∑ u ∈ activeB.erase o_c,
          if u = o_c then (eSeq ⟨k.1, by omega⟩).1 else if u ∈ insert e_seam S_vis then 0 else E_B u) ≤ _
      have h1 : (eSeq ⟨k.1, by omega⟩).1 ≤ E_B o_c + E'_B + ∑ u ∈ S_vis, E_B u := by rw [hsum_vis]; exact hEle
      have h2 := Nat.mul_le_mul_left c_w hsum_rem
      rw [mul_add] at h2
      have h3 : ∑ u ∈ S_vis, E_B u ≤ c_w * ∑ u ∈ S_vis, E_B u := Nat.le_mul_of_pos_left _ (by omega)
      have h4 : E'_B ≤ c_w * m_B := by nlinarith
      omega
    · simp [bValid] at hbv
  · intro I_B w_B htwin_I _
    -- Expand each `Pfaff_B(e_seam ↦ F_B)` by `hcl_id` and swap sums!
    have hLHS : (∑ F_B : StrictPartPow (2 * R') E'_B,
        if ∀ r : Fin R',
            (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                  else ⟨(I_B w).1 sp', by simp [hw]⟩)))
        else 0) =
        ∑ F_B : StrictPartPow (2 * R') E'_B,
          ∑ br : BOut,
            if bValid br = true then
              ∑ F_out : StrictPartPow (2 * R') (bNewE br),
                if ∀ r : Fin R',
                    (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (if ∀ r : Fin R',
                      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp' : Fin (2 * R'),
                      (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                        ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                    (match br with
                     | Sum.inr _ => 0
                     | Sum.inl ⟨k, seq, eSeq⟩ =>
                       clearEval R' E_mod (k.1 + 1) seq (fun t => (eSeq t).1)
                         (fun u => if hu : u = e_seam then ⟨F_B.1, by simp [E_mod, hu, F_B.2]⟩
                           else ⟨(I_B u).1, by simp [E_mod, hu, (I_B u).2]⟩)
                         ⟨F_out.1, by simp [bNewE, F_out.2]⟩)
                  else 0) *
                  (∏ sp' : Fin (2 * R'),
                    pfaffianList (cauchyPairEntry ζ)
                      (cauchyVerts
                        (m := fun w =>
                          if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                          else if w ∈ bCleared br then 0
                          else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                        (fun w =>
                          if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                          else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                          else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
                else 0
            else 0 := by
      refine Finset.sum_congr rfl fun F_B _ => ?_
      by_cases htp : ∀ r : Fin R',
          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
      · rw [if_pos htp]
        let I_mod : ∀ u : Fin S, StrictPartPow (2 * R') (E_mod u) := fun u =>
          if hu : u = e_seam then ⟨F_B.1, by simp [E_mod, hu, F_B.2]⟩
          else ⟨(I_B u).1, by simp [E_mod, hu, (I_B u).2]⟩
        have hsupp_mod : ∀ u : Fin S, u ∉ activeB → E_mod u = 0 := fun u hu => by
          dsimp only [E_mod]; rw [if_neg (fun h : u = e_seam => hu (h ▸ he))]; exact hsupp u hu
        have htwin_mod : ∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_mod u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_mod u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 := by
          intro u r; dsimp only [I_mod]; split_ifs with hu; exact htp r; exact htwin_I u r
        have hcl := hcl_id R' E_mod I_mod hsupp_mod htwin_mod
        have hpf_eq : (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                  else ⟨(I_B w).1 sp', by simp [hw]⟩))) =
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts (m := fun w => ∑ i ∈ (I_mod w).1 sp', (2 * i + 1))
                  (fun w => ⟨(I_mod w).1 sp', rfl⟩))) := by
          refine Finset.prod_congr rfl fun sp' _ => ?_
          congr 1; unfold cauchyVerts; congr 1; funext w
          by_cases hw : w = e_seam <;> simp [I_mod, hw]
        rw [hpf_eq, hcl, Fintype.sum_sum_type]
        have hR0 : ∀ g : Fin S × Fin (E_tot + 3 * m_B + 1) → K,
            (∑ x : Fin S × Fin (E_tot + 3 * m_B + 1), if bValid (Sum.inr x) = true then g x else 0) = 0 :=
          fun g => by simp [bValid]
        rw [hR0, add_zero, Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun seq _ => ?_
        rw [Finset.mul_sum]
        let embE : (Fin (k.1 + 1) → Fin (∑ u ∈ activeB, E_mod u + 1)) ↪
            (Fin (k.1 + 1) → Fin (E_tot + m_B + 1)) :=
          ⟨fun f t => ⟨(f t).1, by have := (f t).2; omega⟩,
           fun a b h => funext fun t => Fin.ext (by simpa using congrArg Fin.val (congrFun h t))⟩
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embE))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun eSeq _ => ?_
          have hcond_iff : (bValid (Sum.inl ⟨k, seq, embE eSeq⟩) = true) ↔
              (Function.Injective seq ∧ (∀ t : Fin (k.1 + 1), seq t ∈ activeB.erase e_seam) ∧
                seq ⟨k.1, by omega⟩ = o_c ∧ (∀ t : Fin (k.1 + 1), t.1 < k.1 → seq t ≠ o_c) ∧
                (eSeq ⟨k.1, by omega⟩).1 ≤ E_mod o_c + E_mod e_seam +
                  ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_mod (seq t)) := by
            simp only [bValid, decide_eq_true_eq, embE]
            constructor
            · rintro ⟨h1, h2, h3, h4, _, h6⟩
              refine ⟨h1, h2, h3, h4, ?_⟩
              have hm1 : E_mod o_c = E_B o_c := if_neg hne.symm
              have hm2 : E_mod e_seam = E'_B := if_pos rfl
              have hms : (∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_mod (seq t)) =
                  ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t) :=
                Finset.sum_congr rfl fun t _ => if_neg (Finset.ne_of_mem_erase (h2 t))
              rw [hm1, hm2, hms]; exact h6
            · rintro ⟨h1, h2, h3, h4, h5⟩
              refine ⟨h1, h2, h3, h4, fun t => by change (eSeq t).1 ≤ E_tot + E'_B; have hlt' : (eSeq t).1 < (∑ u ∈ activeB, E_mod u) + 1 := (eSeq t).2; omega, ?_⟩
              have hm1 : E_mod o_c = E_B o_c := if_neg hne.symm
              have hm2 : E_mod e_seam = E'_B := if_pos rfl
              have hms : (∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_mod (seq t)) =
                  ∑ t ∈ Finset.univ.filter (fun t : Fin (k.1 + 1) => t.1 < k.1), E_B (seq t) :=
                Finset.sum_congr rfl fun t _ => if_neg (Finset.ne_of_mem_erase (h2 t))
              rw [hm1, hm2, hms] at h5; exact h5
          by_cases hc : bValid (Sum.inl ⟨k, seq, embE eSeq⟩) = true
          · rw [if_pos hc, if_pos (hcond_iff.mp hc), Finset.mul_sum]
            refine Finset.sum_congr rfl fun F_o _ => ?_
            by_cases htp_o : ∀ r : Fin R',
                (∑ i ∈ F_o.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_o.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
            · rw [if_pos htp_o, if_pos htp_o, if_pos htp, mul_assoc]; congr 2
              refine Finset.prod_congr rfl fun sp' _ => ?_
              congr 1; unfold cauchyVerts; congr 1; funext w
              have hcl_iff : (w ∈ bCleared (Sum.inl ⟨k, seq, embE eSeq⟩)) ↔
                  (w = e_seam ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w) := by
                simp [bCleared]
              by_cases hwo : w = o_c
              · simp [bTarget, hwo]
              · by_cases hwc : w ∈ bCleared (Sum.inl ⟨k, seq, embE eSeq⟩)
                · simp [bTarget, hwo, hwc, hcl_iff.mp hwc]
                · have hne_e : w ≠ e_seam := fun h => hwc (h ▸ Finset.mem_insert_self _ _)
                  have hnot_cl : ¬ (w = e_seam ∨ ∃ t : Fin (k.1 + 1), t.1 < k.1 ∧ seq t = w) := hcl_iff.not.mp hwc
                  simp [bTarget, hwo, hwc, hnot_cl, I_mod, dif_neg hne_e]
            · rw [if_neg htp_o, if_neg htp_o, mul_zero]
          · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h)), mul_zero]
        · intro eSeq _ hnot
          rw [if_neg]; intro hvld
          simp only [bValid, decide_eq_true_eq] at hvld
          apply hnot; refine Finset.mem_map.mpr ⟨fun t => ⟨(eSeq t).1, by have := hvld.2.2.2.2.1 t; omega⟩,
            Finset.mem_univ _, funext fun t => Fin.ext rfl⟩
      · rw [if_neg htp]; symm
        refine Finset.sum_eq_zero fun br _ => ?_
        by_cases hbv : bValid br = true
        · rw [if_pos hbv]
          exact Finset.sum_eq_zero fun F_out _ => by
            by_cases htp_o : ∀ r : Fin R',
                (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
            · rw [if_pos htp_o, if_neg htp, zero_mul]
            · rw [if_neg htp_o]
        · rw [if_neg hbv]
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun br _ => ?_
    rcases br with ⟨k, seq, eSeq⟩ | x_r
    · by_cases hbv : bValid (Sum.inl ⟨k, seq, eSeq⟩) = true
      · rw [if_pos hbv]
        trans (∑ F_B : StrictPartPow (2 * R') E'_B,
            ∑ F_out : StrictPartPow (2 * R') (bNewE (Sum.inl ⟨k, seq, eSeq⟩)),
              if ∀ r : Fin R',
                  (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (if ∀ r : Fin R',
                    (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'),
                    (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                      ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                  clearEval R' E_mod (k.1 + 1) seq (fun t => (eSeq t).1)
                    (fun u => if hu : u = e_seam then ⟨F_B.1, by simp [E_mod, hu, F_B.2]⟩
                      else ⟨(I_B u).1, by simp [E_mod, hu, (I_B u).2]⟩)
                    ⟨F_out.1, by simp [bNewE, F_out.2]⟩
                else 0) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w =>
                        if w = bTarget (Sum.inl ⟨k, seq, eSeq⟩) then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                        else if w ∈ bCleared (Sum.inl ⟨k, seq, eSeq⟩) then 0
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w =>
                        if ht : w = bTarget (Sum.inl ⟨k, seq, eSeq⟩) then ⟨F_out.1 sp', by simp [ht]⟩
                        else if hc : w ∈ bCleared (Sum.inl ⟨k, seq, eSeq⟩) then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                        else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
              else 0)
        · exact Finset.sum_congr rfl fun F_B _ => if_pos hbv
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun F_out _ => ?_
          by_cases htp_o : ∀ r : Fin R',
              (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
          · simp only [if_pos htp_o, ← Finset.sum_mul]; rfl
          · simp [if_neg htp_o]
      · rw [if_neg hbv]; exact Finset.sum_eq_zero fun F_B _ => if_neg hbv
    · simp [bValid]

private lemma part7b_case_ge (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
    (he : e_seam ∈ activeB) (ho : o_c ∈ activeB) (hne : e_seam ≠ o_c)
    (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ)
    (hEB_e : E_B e_seam = 0) (hsupp : ∀ u : Fin S, u ∉ activeB → E_B u = 0) (hle : m_B ≤ E'_B) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_tot := ∑ u ∈ activeB, E_B u
    let BOut :=
      (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) ⊕
      (Fin S × Fin (E_tot + 3 * m_B + 1))
    ∃ (bValid : BOut → Bool)
      (bTarget : BOut → Fin S)
      (bCleared : BOut → Finset (Fin S))
      (bNewE : BOut → ℕ)
      (bEval : ∀ br : BOut,
        StrictPartPow (2 * R') m_B →
        (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
        StrictPartPow (2 * R') (bNewE br) → K),
      (∀ br w_B I₁ I₂ F_out,
        (∀ u, (u = bTarget br ∨ u ∈ bCleared br) → I₁ u = I₂ u) →
        bEval br w_B I₁ F_out = bEval br w_B I₂ F_out) ∧
      (∀ br : BOut, bValid br = true →
        let E''_B : Fin S → ℕ := fun w =>
          if w = bTarget br then bNewE br
          else if w ∈ bCleared br then 0
          else E_B w
        bTarget br ∈ activeB.erase e_seam ∧
        e_seam ∈ bCleared br ∧
        bTarget br ∉ bCleared br ∧
        E''_B e_seam = 0 ∧
        (∀ u : Fin S, u ∉ activeB → E''_B u = 0) ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E''_B u) ≤
            E_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E_B u) + c_w * m_B)) ∧
      ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
        (w_B : StrictPartPow (2 * R') m_B),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
        ∑ br : BOut,
          if bValid br = true then
            ∑ F_out : StrictPartPow (2 * R') (bNewE br),
              if ∀ r : Fin R',
                  (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                bEval br w_B I_B F_out *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w =>
                        if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                        else if w ∈ bCleared br then 0
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w =>
                        if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                        else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                        else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
              else 0
          else 0 := by
  intro twoPt E_tot BOut
  by_cases hpar : (E'_B + m_B) % 2 = 1
  · -- Parity vanishing: entire LHS = 0!
    refine ⟨fun _ => false, fun _ => o_c, fun _ => {e_seam}, fun _ => 0, fun _ _ _ _ => 0,
      fun _ _ _ _ _ _ => rfl, fun _ h => by simp at h, ?_⟩
    intro I_B w_B _ _
    simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun F_B _ => by
      split_ifs
      · rw [p7_twoPt_prod_zero_of_odd w_B F_B hpar, zero_mul]
      · rfl
  · -- `(E'_B + m_B) % 2 = 0`: apply `local_conc_step3.2.2.2` (`K(t)` arrival) with `seams = {e_seam}`, `L_A = m_B + 1`!
    have hJ0_eq : E'_B = 0 + m_B + 2 * ((E'_B - m_B) / 2) := by omega
    let eAct : activeB ≃ Fin activeB.card := (activeB.orderIsoOfFin rfl).toEquiv.symm
    have heAct_mon : ∀ a b : activeB, a.1 < b.1 → (eAct a).1 < (eAct b).1 := by
      intro a b hab
      have h1 := (activeB.orderIsoOfFin rfl).symm.strictMono hab
      exact h1
    let t_act : Fin activeB.card → K := fun i => ζ (eAct.symm i).1
    have ht_inj : Function.Injective t_act := fun a b h => eAct.symm.injective (Subtype.ext (hζ h))
    let i_e : Fin activeB.card := eAct ⟨e_seam, he⟩
    let i_o : Fin activeB.card := eAct ⟨o_c, ho⟩
    have hio_ne : i_o ≠ i_e := fun h => hne (congrArg Subtype.val (eAct.injective h.symm))
    let seams_act : Finset (Fin activeB.card) := {i_e}
    have hi_e_mem : i_e ∈ seams_act := Finset.mem_singleton_self _
    have hi_o_nmem : i_o ∉ seams_act := by simp [seams_act, hio_ne]
    let L_A : ℕ := m_B + 1
    let J_0 : ℕ := (E'_B - m_B) / 2
    obtain ⟨w_arr, hw_arr⟩ := local_conc_step3.2.2.2 K activeB.card t_act ht_inj i_e i_o hio_ne
      seams_act hi_e_mem hi_o_nmem L_A (by omega) J_0
    let J_max_arr : Fin activeB.card → ℤ := fun u =>
      if u = i_o then (seams_act.card * (L_A - 1) : ℤ)
      else if u ∈ seams_act then -(L_A : ℤ) else -1
    let bValid : BOut → Bool := fun br =>
      match br with
      | Sum.inl _ => false
      | Sum.inr (u, e') =>
        if hu : u ∈ activeB then
          let iu := eAct ⟨u, hu⟩
          decide (u ≠ e_seam ∧
            (e'.1 : ℤ) ≤ (E_B u + m_B : ℤ) + 2 * J_max_arr iu ∧
            e'.1 % 2 = (E_B u + m_B) % 2)
        else false
    let bTarget : BOut → Fin S := fun br =>
      match br with | Sum.inl _ => o_c | Sum.inr (u, _) => u
    let bCleared : BOut → Finset (Fin S) := fun _ => {e_seam}
    let bNewE : BOut → ℕ := fun br =>
      match br with | Sum.inl _ => 0 | Sum.inr (_, e') => e'.1
    let bEval : ∀ br : BOut, StrictPartPow (2 * R') m_B → (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
        StrictPartPow (2 * R') (bNewE br) → K := fun br w_B I_B F_out =>
      match br with
      | Sum.inl _ => 0
      | Sum.inr (u, e') =>
        if hu : u ∈ activeB then
          w_arr (eAct ⟨u, hu⟩) (((e'.1 : ℤ) - (E_B u + m_B : ℤ)) / 2) *
          ∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1))
              (∑ i ∈ w_B.1 sp', (2 * i + 1))
              (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
              ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ : K)
        else 0
    refine ⟨bValid, bTarget, bCleared, bNewE, bEval, ?_, ?_, ?_⟩
    · intro br w_B I₁ I₂ F_out hag
      rcases br with _ | ⟨u, e'⟩
      · rfl
      · dsimp only [bEval]
        split_ifs with hu
        · rw [hag u (Or.inl rfl)]
        · rfl
    · intro br hbv
      rcases br with _ | ⟨u, e'⟩
      · simp [bValid] at hbv
      · dsimp only [bValid] at hbv
        split_ifs at hbv with hu
        · simp only [decide_eq_true_eq] at hbv
          rcases hbv with ⟨hne_u, hle_u, _⟩
          refine ⟨Finset.mem_erase.mpr ⟨hne_u, hu⟩, Finset.mem_singleton_self _,
            by simp [bTarget, bCleared, hne_u], by simp [bTarget, bCleared, hne_u.symm],
            fun w hw => by
              dsimp only [bTarget, bCleared]; split_ifs with h1 h2
              · subst h1; exact (hw hu).elim
              · rfl
              · exact hsupp w hw, ?_⟩
          intro c_w hcw
          dsimp only [bTarget, bCleared, bNewE]
          by_cases huo : u = o_c
          · subst huo
            have hJ : J_max_arr (eAct ⟨u, hu⟩) = (m_B : ℤ) := by
              dsimp only [J_max_arr, i_o, seams_act, L_A]; simp
            rw [hJ] at hle_u
            have hle' : e'.1 ≤ E_B u + 3 * m_B := by omega
            have hsum_eq : (∑ w ∈ activeB.erase u,
                if w = u then e'.1 else if w ∈ ({e_seam} : Finset (Fin S)) then 0 else E_B w) =
                ∑ w ∈ activeB.erase u, E_B w := by
              refine Finset.sum_congr rfl fun w hw => ?_
              rw [if_neg (Finset.ne_of_mem_erase hw)]
              split_ifs with hwe
              · rw [Finset.mem_singleton.mp hwe, hEB_e]
              · rfl
            rw [if_pos rfl, hsum_eq]; nlinarith
          · have hJ : J_max_arr (eAct ⟨u, hu⟩) = -1 := by
              have hne1 : eAct ⟨u, hu⟩ ≠ i_o := fun h => huo (congrArg Subtype.val (eAct.injective h))
              have hne2 : eAct ⟨u, hu⟩ ∉ seams_act := by
                simp only [seams_act, Finset.mem_singleton]
                intro h; exact hne_u (congrArg Subtype.val (eAct.injective h))
              dsimp only [J_max_arr]; rw [if_neg hne1, if_neg hne2]
            rw [hJ] at hle_u
            have hle' : e'.1 ≤ E_B u + m_B := by omega
            have ho_eq : (if o_c = u then e'.1 else if o_c ∈ ({e_seam} : Finset (Fin S)) then 0 else E_B o_c) = E_B o_c := by
              rw [if_neg (Ne.symm huo), if_neg (by simp [hne.symm])]
            have hu_mem : u ∈ activeB.erase o_c := Finset.mem_erase.mpr ⟨huo, hu⟩
            have hsum_le : (∑ w ∈ activeB.erase o_c,
                if w = u then e'.1 else if w ∈ ({e_seam} : Finset (Fin S)) then 0 else E_B w) ≤
                (∑ w ∈ activeB.erase o_c, E_B w) + m_B := by
              rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase (activeB.erase o_c) E_B hu_mem, if_pos rfl]
              have hrest : (∑ w ∈ (activeB.erase o_c).erase u,
                  if w = u then e'.1 else if w ∈ ({e_seam} : Finset (Fin S)) then 0 else E_B w) =
                  ∑ w ∈ (activeB.erase o_c).erase u, E_B w := by
                refine Finset.sum_congr rfl fun w hw => ?_
                rw [if_neg (Finset.ne_of_mem_erase hw)]
                split_ifs with hwe
                · rw [Finset.mem_singleton.mp hwe, hEB_e]
                · rfl
              rw [hrest]; omega
            rw [ho_eq]; nlinarith
    · intro I_B w_B htwin_I htwin_w
      -- Step 1: Drop `if twinParity F_B` on LHS using `p7_twoPt_twin_of_prod_ne_zero`!
      have hLHS_drop : (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
          ∑ F_B : StrictPartPow (2 * R') E'_B,
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩))) := by
        refine Finset.sum_congr rfl fun F_B _ => ?_
        by_cases htp : ∀ r : Fin R',
            (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
        · rw [if_pos htp]
        · rw [if_neg htp, p7_twoPt_twin_of_prod_ne_zero w_B htwin_w F_B htp, zero_mul]
      -- Step 2: Apply `hw_arr` on `activeB`!
      let E_act : Fin activeB.card → ℕ := fun i => E_B (eAct.symm i).1
      let I_act : ∀ i : Fin activeB.card, StrictPartPow (2 * R') (E_act i) := fun i => I_B (eAct.symm i).1
      have hE_old_eq : E_act i_e + m_B + 2 * J_0 = E'_B := by
        dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hEB_e]; exact hJ0_eq.symm
      have hK := hw_arr R' E_act m_B I_act w_B (fun i r => htwin_I (eAct.symm i).1 r) htwin_w
      -- Match LHS of `hK` with `hLHS_drop` via `p7_pfaff_restrict`!
      have hLHS_eq : (∑ F_B : StrictPartPow (2 * R') E'_B,
          (∏ sp' : Fin (2 * R'),
            (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
              ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                  else ⟨(I_B w).1 sp', by simp [hw]⟩)))) =
          ∑ a : StrictPartPow (2 * R') (E_act i_e + m_B + 2 * J_0),
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                (∑ i ∈ (I_act i_e).1 sp', (2 * i + 1))
                ⟨(I_act i_e).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry t_act)
                (cauchyVerts
                  (m := fun w => if w = i_e then ∑ i ∈ a.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_act w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = i_e then ⟨a.1 sp', by simp [hw]⟩
                    else ⟨(I_act w).1 sp', by simp [hw]⟩))) := by
        have hIe0 : ∀ sp' : Fin (2 * R'), (I_act i_e).1 sp' = ∅ := by
          intro sp'
          have htot : ∑ s : Fin (2 * R'), ∑ i ∈ (I_act i_e).1 s, (2 * i + 1) = 0 := by
            rw [(I_act i_e).2]; dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; exact hEB_e
          have h0 : ∑ i ∈ (I_act i_e).1 sp', (2 * i + 1) = 0 := by
            have hle := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_act i_e).1 s, (2 * i + 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp')
            omega
          by_contra hne'
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have := Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hx; omega
        have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂),
            (∑ F_B : StrictPartPow (2 * R') n₁,
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                      else ⟨(I_B w).1 sp', by simp [hw]⟩)))) =
            (∑ a : StrictPartPow (2 * R') n₂,
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (∑ i ∈ (I_act i_e).1 sp', (2 * i + 1))
                  ⟨(I_act i_e).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry t_act)
                  (cauchyVerts
                    (m := fun w => if w = i_e then ∑ i ∈ a.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_act w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = i_e then ⟨a.1 sp', by simp [hw]⟩
                      else ⟨(I_act w).1 sp', by simp [hw]⟩)))) := by
          rintro n₁ _ rfl
          refine Finset.sum_congr rfl fun F_B _ => ?_
          congr 1
          · refine Finset.prod_congr rfl fun sp' _ => ?_
            have hsp := hIe0 sp'
            have hsum0 : (∑ i ∈ (I_act i_e).1 sp', (2 * i + 1)) = 0 := by rw [hsp]; simp
            have htwoPt : ∀ (S : Finset ℕ) (hS : S = ∅),
                twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ =
                twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (∑ i ∈ S, (2 * i + 1)) ⟨S, rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ := by
              rintro _ rfl; rfl
            rw [htwoPt _ hsp]
          · refine Finset.prod_congr rfl fun sp' _ => ?_
            rw [p7_pfaff_restrict ζ activeB eAct _ _ (fun w hw => by
              rw [if_neg (fun h : w = e_seam => hw (h ▸ he))]
              have htot := (I_B w).2; have hE0 := hsupp w hw
              have hle := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_B w).1 s, (2 * i + 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega) heAct_mon]
            congr 1; unfold cauchyVerts; congr 1; funext i
            have hiff : (eAct.symm i).1 = e_seam ↔ i = i_e := by
              constructor
              · intro h; exact (Equiv.symm_apply_eq eAct).mp (Subtype.ext h)
              · intro h; rw [h]; simp [i_e]
            by_cases hi : i = i_e
            · subst hi; simp [hiff.mpr rfl]
            · simp [hi, hiff.not.mpr hi, I_act]
        exact hgen _ _ hE_old_eq.symm
      rw [hLHS_drop, hLHS_eq, hK, Fintype.sum_sum_type]
      have hL0 : ∀ g : (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) → K,
          (∑ x, if bValid (Sum.inl x) = true then g x else 0) = 0 := fun g => by simp [bValid]
      rw [hL0, zero_add, Fintype.sum_prod_type]
      -- Reindex `∑ u : Fin activeB.card` to `∑ u : Fin S` via `eAct`!
      symm
      rw [← Finset.sum_subset (Finset.subset_univ activeB)]
      · refine Finset.sum_nbij (fun u => if hu : u ∈ activeB then eAct ⟨u, hu⟩ else i_e) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Finset.mem_coe] at hu₁ hu₂
          dsimp only at heq
          rw [dif_pos hu₁, dif_pos hu₂] at heq
          exact congrArg Subtype.val (eAct.injective heq)
        · intro i _
          exact ⟨(eAct.symm i).1, (eAct.symm i).2, by dsimp only; rw [dif_pos (eAct.symm i).2]; simp⟩
        · intro u hu
          dsimp only
          rw [dif_pos hu]
          let iu := eAct ⟨u, hu⟩
          have hEu : E_act iu = E_B u := by simp [E_act, iu]
          -- If `u = e_seam`, BOTH sides are 0!
          by_cases hue : u = e_seam
          · subst hue
            have hiu : iu = i_e := rfl
            have hL0' : ∀ f : Fin (E_tot + 3 * m_B + 1) → K,
                (∑ e' : Fin (E_tot + 3 * m_B + 1), if bValid (Sum.inr (u, e')) = true then f e' else 0) = 0 :=
              fun f => Finset.sum_eq_zero fun e' _ => by simp [bValid, hu]
            have hR0' : ∀ f : Fin (Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) + 1) → K,
                (∑ E'_A : Fin (Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) + 1),
                  if (E'_A.1 : ℤ) ≤ (E_act iu + m_B : ℤ) + 2 * J_max_arr iu ∧ E'_A.1 % 2 = (E_act iu + m_B) % 2
                  then f E'_A else 0) = 0 := by
              intro f
              refine Finset.sum_eq_zero fun E'_A _ => ?_
              rw [if_neg]; rintro ⟨hle, _⟩
              have hE0 : E_act iu = 0 := by rw [hEu, hEB_e]
              have hJ : J_max_arr iu = -(L_A : ℤ) := by
                dsimp only [J_max_arr]; rw [hiu, if_neg hio_ne.symm, if_pos hi_e_mem]
              have hLA : (L_A : ℤ) = (m_B : ℤ) + 1 := by dsimp only [L_A]; push_cast; rfl
              omega
            rw [hL0', hR0']
          · -- `u ≠ e_seam`: `B_cap ≤ E_tot + 3 * m_B`!
            have hB_le : Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) ≤ E_tot + 3 * m_B := by
              have hEu_le : E_B u ≤ E_tot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
              have hJ_le : J_max_arr iu ≤ (m_B : ℤ) := by
                dsimp only [J_max_arr, seams_act, L_A]
                split_ifs
                · simp
                · omega
                · omega
              rw [hEu]; omega
            let emb : Fin (Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) + 1) ↪
                Fin (E_tot + 3 * m_B + 1) :=
              ⟨fun e' => ⟨e'.1, by have := e'.2; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun E'_A _ => ?_
              have hcond_iff : (bValid (Sum.inr (u, emb E'_A)) = true) ↔
                  ((E'_A.1 : ℤ) ≤ (E_act iu + m_B : ℤ) + 2 * J_max_arr iu ∧ E'_A.1 % 2 = (E_act iu + m_B) % 2) := by
                simp only [bValid, hu, dif_pos, decide_eq_true_eq, hue, ne_eq, not_false_eq_true, true_and,
                  hEu, iu]
                rfl
              by_cases hc : bValid (Sum.inr (u, emb E'_A)) = true
              · rw [if_pos hc, if_pos (hcond_iff.mp hc), Finset.mul_sum]
                refine Finset.sum_congr rfl fun F_out _ => ?_
                by_cases htp : ∀ r : Fin R',
                    (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
                · rw [if_pos htp, if_pos htp]
                  dsimp only [bEval, bTarget, bCleared, bNewE, emb]
                  rw [dif_pos hu, mul_assoc]; congr 1
                  · exact congrArg (w_arr (eAct ⟨u, hu⟩))
                      (congrArg (fun n : ℕ => ((E'_A.1 : ℤ) - (n + m_B : ℤ)) / 2) hEu.symm)
                  · congr 1
                    · refine Finset.prod_congr rfl fun sp' _ => ?_
                      have hgen_pt : ∀ (X : StrictPartPow (2 * R') (E_B u)) (Y : StrictPartPow (2 * R') (E_act iu)),
                          X.1 = Y.1 →
                          twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                            (∑ i ∈ X.1 sp', (2 * i + 1)) ⟨X.1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ =
                          twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                            (∑ i ∈ Y.1 sp', (2 * i + 1)) ⟨Y.1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ := by
                        intro X Y hXY; rw [hXY]
                      exact congrArg Int.cast (hgen_pt (I_B u) (I_act iu) (by
                        have hsub : (eAct.symm iu).1 = u := congrArg Subtype.val (eAct.symm_apply_apply ⟨u, hu⟩)
                        have hf : ∀ w₁ w₂ : Fin S, w₁ = w₂ → (I_B w₁).1 = (I_B w₂).1 := by rintro _ _ rfl; rfl
                        exact hf u (eAct.symm iu).1 hsub.symm))
                    · refine Finset.prod_congr rfl fun sp' _ => ?_
                      rw [p7_pfaff_restrict ζ activeB eAct _ _ (fun w hw => by
                        rw [if_neg (fun h : w = u => hw (h ▸ hu)), if_neg (fun h : w ∈ ({e_seam} : Finset (Fin S)) => hw ((Finset.mem_singleton.mp h) ▸ he))]
                        have htot := (I_B w).2; have hE0 := hsupp w hw
                        have hle := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_B w).1 s, (2 * i + 1))
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega) heAct_mon]
                      congr 1; unfold cauchyVerts; congr 1; funext i
                      have hiff_u : (eAct.symm i).1 = u ↔ i = iu :=
                        ⟨fun h => (Equiv.symm_apply_eq eAct).mp (Subtype.ext h), fun h => by rw [h]; simp [iu]⟩
                      by_cases hi : i = iu
                      · subst hi; simp [iu]
                      · have hne_u : (eAct.symm i).1 ≠ u := hiff_u.not.mpr hi
                        have hne_iu : i ≠ eAct ⟨u, hu⟩ := hi
                        by_cases hie : (eAct.symm i).1 = e_seam
                        · have h0 : (I_act i).1 sp' = ∅ := by
                            have htot := (I_act i).2
                            have hE0 : E_act i = 0 := by dsimp only [E_act]; rw [hie, hEB_e]
                            have hle := Finset.single_le_sum (f := fun s => ∑ x ∈ (I_act i).1 s, (2 * x + 1))
                              (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp')
                            by_contra hne'; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
                            have := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hx; omega
                          simp [hne_iu, hie, h0, Ne.symm hue]
                        · simp [hne_u, hne_iu, hie, I_act]
                · rw [if_neg htp, if_neg htp, mul_zero]
              · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]
            · intro e' _ hnot
              rw [if_neg]; intro hvld
              dsimp only [bValid] at hvld; rw [dif_pos hu] at hvld
              simp only [decide_eq_true_eq] at hvld
              apply hnot; refine Finset.mem_map.mpr ⟨⟨e'.1, by dsimp only [iu]; rw [hEu]; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro u _ hnot
        refine Finset.sum_eq_zero fun e' _ => by simp [bValid, hnot]


private lemma part7b_seam_elim_B (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
    (he : e_seam ∈ activeB) (ho : o_c ∈ activeB) (hne : e_seam ≠ o_c)
    (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ)
    (hEB_e : E_B e_seam = 0) (hsupp : ∀ u : Fin S, u ∉ activeB → E_B u = 0) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_tot := ∑ u ∈ activeB, E_B u
    let BOut :=
      (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) ⊕
      (Fin S × Fin (E_tot + 3 * m_B + 1))
    ∃ (bValid : BOut → Bool)
      (bTarget : BOut → Fin S)
      (bCleared : BOut → Finset (Fin S))
      (bNewE : BOut → ℕ)
      (bEval : ∀ br : BOut,
        StrictPartPow (2 * R') m_B →
        (∀ u : Fin S, StrictPartPow (2 * R') (E_B u)) →
        StrictPartPow (2 * R') (bNewE br) → K),
      (∀ br w_B I₁ I₂ F_out,
        (∀ u, (u = bTarget br ∨ u ∈ bCleared br) → I₁ u = I₂ u) →
        bEval br w_B I₁ F_out = bEval br w_B I₂ F_out) ∧
      (∀ br : BOut, bValid br = true →
        let E''_B : Fin S → ℕ := fun w =>
          if w = bTarget br then bNewE br
          else if w ∈ bCleared br then 0
          else E_B w
        bTarget br ∈ activeB.erase e_seam ∧
        e_seam ∈ bCleared br ∧
        bTarget br ∉ bCleared br ∧
        E''_B e_seam = 0 ∧
        (∀ u : Fin S, u ∉ activeB → E''_B u = 0) ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E''_B u) ≤
            E_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E_B u) + c_w * m_B)) ∧
      ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
        (w_B : StrictPartPow (2 * R') m_B),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
        ∑ br : BOut,
          if bValid br = true then
            ∑ F_out : StrictPartPow (2 * R') (bNewE br),
              if ∀ r : Fin R',
                  (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                bEval br w_B I_B F_out *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w =>
                        if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                        else if w ∈ bCleared br then 0
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w =>
                        if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                        else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                        else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
              else 0
          else 0 := by
  by_cases hlt : E'_B < m_B
  · exact part7b_case_lt p K S ζ hζ activeB e_seam o_c he ho hne R' m_B E'_B E_B hEB_e hsupp hlt
  · exact part7b_case_ge p K S ζ hζ activeB e_seam o_c he ho hne R' m_B E'_B E_B hEB_e hsupp (by omega)

/-! ### Section 3 (Part 7c): Complete Parameter Selection & Numerical Bound Package -/

private lemma p7_two_pow_ge_linear (A B : ℕ) : ∃ e : ℕ, 1 ≤ e ∧ A * e + B ≤ 2 ^ e := by
  have hsq : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  let e := max 4 (A + B + 1)
  have he4 : 4 ≤ e := le_max_left 4 (A + B + 1)
  have heAB : A + B + 1 ≤ e := le_max_right 4 (A + B + 1)
  refine ⟨e, by omega, ?_⟩
  have h1 : A * e + B ≤ e ^ 2 := by
    calc A * e + B ≤ A * e + B * e := Nat.add_le_add_left (Nat.le_mul_of_pos_right B (by omega)) _
      _ = (A + B) * e := by ring
      _ ≤ e * e := Nat.mul_le_mul_right e (by omega)
      _ = e ^ 2 := by ring
  exact le_trans h1 (hsq e he4)

private lemma p7_log2_lt_lambdaConst : Real.log 2 / lambdaConst < 1 := by
  have hlog2 : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h1
      _ = 1 := Real.log_exp 1
  have hlam : (1 : ℝ) < lambdaConst := by
    unfold lambdaConst
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  rw [div_lt_one (by linarith)]
  linarith

private lemma p7_real_log_div_log2_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 ≤ (Nat.log 2 n + 1 : ℕ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_r : (n : ℝ) < ((2 : ℝ) ^ (Nat.log 2 n + 1)) := by exact_mod_cast hlt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.log_le_log (by exact_mod_cast hn) (le_of_lt hlt_r)
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]

private lemma p7_nat_log2_le_div (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    1000 * (Nat.log 2 n + 1) ≤ n := by
  have hstep : ∀ k : ℕ, 20 ≤ k → 1000 * (k + 1) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : 1000 * (m + 1 + 1) ≤ 2 * (1000 * (m + 1)) := by omega
      calc 1000 * (m + 1 + 1) ≤ 2 * (1000 * (m + 1)) := h1
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
  have hlog_ge : 20 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; exact hn
  exact le_trans (hstep (Nat.log 2 n) hlog_ge) (Nat.pow_log_le_self 2 (by omega))

private lemma p7c_B_plant_bound {g D F P b M_ch R_blk : ℕ}
    (_hg : 1 ≤ g) (hD : 2 ≤ D) (hF_gD : 10000 * (g + 1) * D ≤ F) (hF_220 : 2 ^ 20 ≤ F)
    (hP_pos : 1 ≤ P) (hb_eq : b = F * P) (hRblk_pos : 1 ≤ R_blk) (_hMch_pos : 1 ≤ M_ch) :
    let a_sc : ℕ := F ^ 3
    let ν : ℕ := (1 + 100 * D + g) * (400000 * D ^ 2 * a_sc ^ 2)
    let R : ℕ := R_blk * M_ch * b
    let H_en : ℕ := R * a_sc ^ 2
    let E_B_tot_cap : ℕ :=
      Nat.ceil (2 * (R_blk : ℝ) *
        (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
          ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
    M_ch * E_B_tot_cap ≤ P * H_en := by
  intro a_sc ν R H_en E_B_tot_cap
  have hF_pos : 1 ≤ F := by omega
  have ha_pos : 1 ≤ a_sc := Nat.one_le_pow 3 F hF_pos
  have hν_pos : 1 ≤ ν := by
    have h1 : 1 ≤ 1 + 100 * D + g := by omega
    have h2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ a_sc ^ 2 := Nat.one_le_pow _ _ ha_pos
    exact Nat.mul_pos h1 (Nat.mul_pos (Nat.mul_pos (by omega) h2) h3)
  have hν_le_F10 : ν ≤ F ^ 10 := by
    have hs_le : 1 + 100 * D + g ≤ F := by
      have h1 : 1 + 100 * D + g ≤ 10000 * (g + 1) * D := by nlinarith
      exact le_trans h1 hF_gD
    have h400 : 400000 * D ^ 2 ≤ F ^ 3 := by
      have h1 : 10000 * D ≤ F := le_trans (by nlinarith) hF_gD
      have h2 : 400000 * D ^ 2 ≤ (10000 * D) ^ 2 := by
        have hc : 400000 ≤ 10000 ^ 2 := by norm_num
        calc 400000 * D ^ 2 ≤ 10000 ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ hc
          _ = (10000 * D) ^ 2 := by ring
      have h3 : (10000 * D) ^ 2 ≤ F ^ 2 := Nat.pow_le_pow_left h1 2
      have h4 : F ^ 2 ≤ F ^ 3 := Nat.pow_le_pow_right hF_pos (by omega)
      exact le_trans (le_trans h2 h3) h4
    dsimp only [ν, a_sc]
    calc (1 + 100 * D + g) * (400000 * D ^ 2 * (F ^ 3) ^ 2)
        ≤ F * (F ^ 3 * (F ^ 3) ^ 2) := Nat.mul_le_mul hs_le (Nat.mul_le_mul_right _ h400)
      _ = F ^ 10 := by ring
  have hlogν_le : Real.log (ν : ℝ) / Real.log 2 ≤ (F : ℝ) / 100 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log (ν : ℝ) / Real.log 2 ≤ Real.log ((F : ℝ) ^ 10) / Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
      exact Real.log_le_log (by exact_mod_cast hν_pos) (by exact_mod_cast hν_le_F10)
    have h2 : Real.log ((F : ℝ) ^ 10) / Real.log 2 = 10 * (Real.log (F : ℝ) / Real.log 2) := by
      rw [Real.log_pow]; push_cast; ring
    have h3 := p7_real_log_div_log2_le F hF_pos
    have h4 := p7_nat_log2_le_div F hF_220
    have h4_r : (1000 : ℝ) * ((Nat.log 2 F + 1 : ℕ) : ℝ) ≤ (F : ℝ) := by exact_mod_cast h4
    linarith
  have hlog_nn : 0 ≤ Real.log (ν : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hν_pos)) (le_of_lt (Real.log_pos (by norm_num)))
  have hceil_le : (E_B_tot_cap : ℝ) ≤
      2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))) + 1 := by
    dsimp only [E_B_tot_cap]
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hsq_lam : (Real.log 2 / lambdaConst) ^ 2 ≤ 1 := by
    have hlt := p7_log2_lt_lambdaConst
    have hnn : 0 ≤ Real.log 2 / lambdaConst := div_nonneg (Real.log_nonneg (by norm_num)) (by
      unfold lambdaConst; exact div_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg 3))
    nlinarith
  have hF_r : (10000 : ℝ) * ((g + 1 : ℕ) : ℝ) * (D : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF_gD
  have hF_220r : (1048576 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF_220
  have hRb_eq : ((M_ch : ℝ) * (R_blk : ℝ)) * (b : ℝ) ^ 2 = (R : ℝ) * (F : ℝ) * (P : ℝ) := by
    have h1 : M_ch * R_blk * b ^ 2 = R * F * P := by dsimp only [R]; rw [hb_eq]; ring
    exact_mod_cast h1
  have hinner : 2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ)) ≤
      (F : ℝ) ^ 2 * (a_sc : ℝ) / 100 := by
    have hcast : ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ) = (1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ)) * (a_sc : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hgd : 1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ) ≤ (F : ℝ) / 10 := by linarith
    have ha_ge1 : (1 : ℝ) ≤ (a_sc : ℝ) := by exact_mod_cast ha_pos
    have hprod : (2 + Real.log (ν : ℝ) / Real.log 2) * (1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ)) ≤
        (2 + (F : ℝ) / 100) * ((F : ℝ) / 10) := by
      have hnn1 : 0 ≤ 2 + Real.log (ν : ℝ) / Real.log 2 := by linarith
      have hnn2 : 0 ≤ 1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ) := by positivity
      exact mul_le_mul (by linarith) hgd hnn2 (by linarith)
    have hprodA : ((2 + Real.log (ν : ℝ) / Real.log 2) * (1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ))) * (a_sc : ℝ) ≤
        ((2 + (F : ℝ) / 100) * ((F : ℝ) / 10)) * (a_sc : ℝ) :=
      mul_le_mul_of_nonneg_right hprod (by linarith)
    have hF_sq : 2 * (3 + (2 + (F : ℝ) / 100) * ((F : ℝ) / 10)) ≤ (F : ℝ) ^ 2 / 100 := by
      nlinarith only [hF_220r]
    have h3a : (3 : ℝ) ≤ 3 * (a_sc : ℝ) := by linarith
    calc 2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ) * (a_sc : ℝ)))
        = 2 * (3 + ((2 + Real.log (ν : ℝ) / Real.log 2) * (1000 * ((g + 1 : ℕ) : ℝ) * (D : ℝ))) * (a_sc : ℝ)) := by ring
      _ ≤ 2 * (3 * (a_sc : ℝ) + ((2 + (F : ℝ) / 100) * ((F : ℝ) / 10)) * (a_sc : ℝ)) := by linarith
      _ = (2 * (3 + (2 + (F : ℝ) / 100) * ((F : ℝ) / 10))) * (a_sc : ℝ) := by ring
      _ ≤ ((F : ℝ) ^ 2 / 100) * (a_sc : ℝ) := mul_le_mul_of_nonneg_right hF_sq (by linarith)
      _ = (F : ℝ) ^ 2 * (a_sc : ℝ) / 100 := by ring
  have hMch_le : (M_ch : ℝ) ≤ (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 / 2 := by
    have hb_pos : 1 ≤ b := by rw [hb_eq]; exact Nat.mul_pos hF_pos hP_pos
    have h1 : M_ch ≤ R := by
      have : 1 ≤ R_blk * b := Nat.mul_pos hRblk_pos hb_pos
      calc M_ch = M_ch * 1 := (mul_one _).symm
        _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_left M_ch this
        _ = R := by dsimp only [R]; ring
    have h3 : 2 ≤ a_sc ^ 2 := by
      have : 2 ≤ F := by omega
      have hF_le : F ≤ a_sc := le_self_pow₀ hF_pos (by norm_num)
      have ha2 : 2 ≤ a_sc := by omega
      calc 2 ≤ a_sc := ha2
        _ ≤ a_sc ^ 2 := le_self_pow₀ ha_pos (by norm_num)
    have h4 : 2 * M_ch ≤ P * (R * a_sc ^ 2) := by
      calc 2 * M_ch ≤ 2 * R := Nat.mul_le_mul_left 2 h1
        _ ≤ a_sc ^ 2 * R := Nat.mul_le_mul_right R h3
        _ = 1 * (R * a_sc ^ 2) := by ring
        _ ≤ P * (R * a_sc ^ 2) := Nat.mul_le_mul_right _ hP_pos
    have h4r : (2 : ℝ) * (M_ch : ℝ) ≤ (P : ℝ) * ((R : ℝ) * (a_sc : ℝ) ^ 2) := by exact_mod_cast h4
    linarith
  have hfinal_r : ((M_ch * E_B_tot_cap : ℕ) : ℝ) ≤ ((P * H_en : ℕ) : ℝ) := by
    have hterm1 : (M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ)))) ≤
        (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 / 2 := by
      have hrew : (M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2)) =
          16 * ((M_ch : ℝ) * (R_blk : ℝ) * (b : ℝ) ^ 2) * (Real.log 2 / lambdaConst) ^ 2 := by ring
      calc (M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
          = ((M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2))) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))) := by ring
        _ ≤ (16 * ((R : ℝ) * (F : ℝ) * (P : ℝ))) * ((F : ℝ) ^ 2 * (a_sc : ℝ) / 100) := by
            rw [hrew, hRb_eq]
            have hnn_inner : 0 ≤ 2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ)) := by
              positivity
            have h1 : 16 * ((R : ℝ) * (F : ℝ) * (P : ℝ)) * (Real.log 2 / lambdaConst) ^ 2 ≤
                16 * ((R : ℝ) * (F : ℝ) * (P : ℝ)) := by
              nlinarith [show (0 : ℝ) ≤ (R : ℝ) * (F : ℝ) * (P : ℝ) by positivity]
            exact mul_le_mul h1 hinner hnn_inner (by positivity)
        _ = (16 / 100 : ℝ) * ((P : ℝ) * (R : ℝ) * ((F : ℝ) ^ 3 * (a_sc : ℝ))) := by ring
        _ = (16 / 100 : ℝ) * ((P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2) := by
            have : (a_sc : ℝ) = (F : ℝ) ^ 3 := by dsimp only [a_sc]; push_cast; rfl
            rw [← this]; ring
        _ ≤ (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 / 2 := by
            have : (0 : ℝ) ≤ (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 := by positivity
            linarith
    have hcastL : ((M_ch * E_B_tot_cap : ℕ) : ℝ) = (M_ch : ℝ) * (E_B_tot_cap : ℝ) := by push_cast; rfl
    have hcastR : ((P * H_en : ℕ) : ℝ) = (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 := by
      dsimp only [H_en]; push_cast; ring
    rw [hcastL, hcastR]
    calc (M_ch : ℝ) * (E_B_tot_cap : ℝ)
        ≤ (M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))) + 1) :=
          mul_le_mul_of_nonneg_left hceil_le (Nat.cast_nonneg _)
      _ = (M_ch : ℝ) * (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ)))) + (M_ch : ℝ) := by ring
      _ ≤ (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 / 2 + (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 / 2 :=
          add_le_add hterm1 hMch_le
      _ = (P : ℝ) * (R : ℝ) * (a_sc : ℝ) ^ 2 := by ring
  exact_mod_cast hfinal_r

private lemma sq_le_sq_nat {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 : b ^ 2 < a ^ 2 := by nlinarith only [hlt]
  omega

private lemma p7c_frz_bounds {g D M_ch K_exp U R a_sc T W w_min : ℕ}
    (hg : 1 ≤ g) (hD : 2 ≤ D) (hT : 1 ≤ T) (hRT : R * a_sc ≤ T)
    (hpad_T : M_ch * (2 * K_exp * U + 4) * w_min ≤ T) :
    let H_en := R * a_sc ^ 2
    let C := 10000000 * (g + 1) ^ 2
    ∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
      nFrz ≤ 2 * (W / (D * T)) →
      (∀ a, E_frz a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en) →
      T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
      (∀ a, ext_frz a ≤ 100 * D * T) →
      (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
      (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) + M_ch * (2 * K_exp * U + 4) * w_min) →
      nFrz ≤ C * W / (D * T) ∧
      (∀ a, w_frz a ≤ C * D * T) ∧
      (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
      (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) := by
  intro H_en C nFrz E_frz ext_frz w_frz hnFrz hEmax hEsum hExtMax hExtSq hw_bd
  let C_frz : ℕ := 100000 * (g + 1) ^ 2
  have hC_ge2 : 2 ≤ C := by
    have : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [C]; omega
  have hcount : nFrz ≤ C * W / (D * T) := by
    have h1 : 2 * (W / (D * T)) ≤ (2 * W) / (D * T) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 2 * (W / (D * T)) * (D * T) = 2 * ((W / (D * T)) * (D * T)) := by ring
        _ ≤ 2 * W := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    have h2 : (2 * W) / (D * T) ≤ (C * W) / (D * T) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right W hC_ge2)
    exact le_trans hnFrz (le_trans h1 h2)
  have hmax : ∀ a : Fin nFrz, w_frz a ≤ C * D * T := by
    intro a
    have hsq_a : 2 * R * E_frz a ≤ (2 * (2 * g + 2) * 700000) * (D * T) ^ 2 := by
      calc 2 * R * E_frz a ≤ 2 * R * ((2 * g + 2) * 700000 * D ^ 2 * H_en) := Nat.mul_le_mul_left _ (hEmax a)
        _ = (2 * (2 * g + 2) * 700000) * D ^ 2 * (R * a_sc) ^ 2 := by dsimp only [H_en]; ring
        _ ≤ (2 * (2 * g + 2) * 700000) * D ^ 2 * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRT 2)
        _ = (2 * (2 * g + 2) * 700000) * (D * T) ^ 2 := by ring
    have hrt : Nat.sqrt (2 * R * E_frz a) ≤ (2000 * (g + 1)) * (D * T) := by
      have h1 : 2 * (2 * g + 2) * 700000 ≤ (2000 * (g + 1)) ^ 2 := by nlinarith
      have h2 : 2 * R * E_frz a ≤ ((2000 * (g + 1)) * (D * T)) ^ 2 := by
        calc 2 * R * E_frz a ≤ (2 * (2 * g + 2) * 700000) * (D * T) ^ 2 := hsq_a
          _ ≤ (2000 * (g + 1)) ^ 2 * (D * T) ^ 2 := Nat.mul_le_mul_right _ h1
          _ = ((2000 * (g + 1)) * (D * T)) ^ 2 := by ring
      exact sq_le_sq_nat (le_trans (Nat.sqrt_le' _) h2)
    have h1 := hw_bd a
    have h2 := hExtMax a
    have h3 : T ≤ D * T := Nat.le_mul_of_pos_left T (by omega)
    have hgp : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    have h4 : 100 + 3 * (2000 * (g + 1)) + 1 ≤ C := by dsimp only [C]; omega
    have h2' : ext_frz a ≤ 100 * (D * T) := by linarith
    have hpad' : M_ch * (2 * K_exp * U + 4) * w_min ≤ 1 * (D * T) := by omega
    calc w_frz a ≤ 100 * (D * T) + 3 * ((2000 * (g + 1)) * (D * T)) + 1 * (D * T) :=
          le_trans h1 (Nat.add_le_add (Nat.add_le_add h2' (Nat.mul_le_mul_left 3 hrt)) hpad')
      _ = (100 + 3 * (2000 * (g + 1)) + 1) * (D * T) := by ring
      _ ≤ C * (D * T) := Nat.mul_le_mul_right _ h4
      _ = C * D * T := by ring
  have hL2 : (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C_frz * W * T := by
    have h3sq : ∀ x y z : ℕ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
      intro x y z
      have : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 ≥ (x : ℤ) * y + y * z + z * x := by
        nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((z : ℤ) - x)]
      zify; linarith
    have hsum_A : ∑ a : Fin nFrz, (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2 ≤ 18 * (1 + 5 * g) * 200 * W * T := by
      have hmulT : T * (∑ a : Fin nFrz, (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2) ≤
          T * (18 * (1 + 5 * g) * 200 * W * T) := by
        have h1 : (∑ a : Fin nFrz, (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2) ≤ 18 * R * ∑ a : Fin nFrz, E_frz a := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          calc (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2 = 9 * (Nat.sqrt (2 * R * E_frz a)) ^ 2 := by ring
            _ ≤ 9 * (2 * R * E_frz a) := Nat.mul_le_mul_left 9 (Nat.sqrt_le' _)
            _ = 18 * R * E_frz a := by ring
        calc T * (∑ a : Fin nFrz, (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2)
            ≤ T * (18 * R * ∑ a : Fin nFrz, E_frz a) := Nat.mul_le_mul_left T h1
          _ = 18 * R * (T * ∑ a : Fin nFrz, E_frz a) := by ring
          _ ≤ 18 * R * ((1 + 5 * g) * 200 * W * H_en) := Nat.mul_le_mul_left _ hEsum
          _ = 18 * (1 + 5 * g) * 200 * W * (R * a_sc) ^ 2 := by dsimp only [H_en]; ring
          _ ≤ 18 * (1 + 5 * g) * 200 * W * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRT 2)
          _ = T * (18 * (1 + 5 * g) * 200 * W * T) := by ring
      exact Nat.le_of_mul_le_mul_left hmulT (by omega)
    have hsum_pad : ∑ _a : Fin nFrz, (M_ch * (2 * K_exp * U + 4) * w_min) ^ 2 ≤ 2 * W * T := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc nFrz * (M_ch * (2 * K_exp * U + 4) * w_min) ^ 2
          ≤ 2 * (W / (D * T)) * T ^ 2 := Nat.mul_le_mul hnFrz (Nat.pow_le_pow_left hpad_T 2)
        _ ≤ 2 * (W / (D * T)) * (D * T * T) := by
            have : T ≤ D * T := Nat.le_mul_of_pos_left T (by omega)
            exact Nat.mul_le_mul_left _ (by nlinarith)
        _ = 2 * ((W / (D * T)) * (D * T)) * T := by ring
        _ ≤ 2 * W * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))
    have hcoef : 3 + 3 * (18 * (1 + 5 * g) * 200) + 3 * 2 ≤ C_frz := by dsimp only [C_frz]; nlinarith
    calc ∑ a : Fin nFrz, (w_frz a) ^ 2
        ≤ ∑ a : Fin nFrz, (ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) + M_ch * (2 * K_exp * U + 4) * w_min) ^ 2 :=
          Finset.sum_le_sum fun a _ => Nat.pow_le_pow_left (hw_bd a) 2
      _ ≤ ∑ a : Fin nFrz, (3 * (ext_frz a) ^ 2 + 3 * (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2 +
            3 * (M_ch * (2 * K_exp * U + 4) * w_min) ^ 2) :=
          Finset.sum_le_sum fun a _ => h3sq _ _ _
      _ = 3 * (∑ a : Fin nFrz, (ext_frz a) ^ 2) +
          3 * (∑ a : Fin nFrz, (3 * Nat.sqrt (2 * R * E_frz a)) ^ 2) +
          3 * (∑ _a : Fin nFrz, (M_ch * (2 * K_exp * U + 4) * w_min) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * (W * T) + 3 * (18 * (1 + 5 * g) * 200 * W * T) + 3 * (2 * W * T) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hExtSq) (Nat.mul_le_mul_left 3 hsum_A))
            (Nat.mul_le_mul_left 3 hsum_pad)
      _ = (3 + 3 * (18 * (1 + 5 * g) * 200) + 3 * 2) * (W * T) := by ring
      _ ≤ C_frz * (W * T) := Nat.mul_le_mul_right _ hcoef
      _ = C_frz * W * T := by ring
  have hL2_C : (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T := by
    have : C_frz ≤ C := by dsimp only [C, C_frz]; nlinarith
    exact le_trans hL2 (Nat.mul_le_mul_right T (Nat.mul_le_mul_right W this))
  have hL1 : (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) := by
    have hcs := local_conc_step5.2.2.2.2.1 (Finset.univ : Finset (Fin nFrz)) (fun a => (w_frz a : ℝ))
      (fun a _ => Nat.cast_nonneg _)
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hT_pos_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hsqD : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hD_pos_r)
    have hcard_r : (nFrz : ℝ) ≤ 2 * (W : ℝ) / ((D : ℝ) * (T : ℝ)) := by
      have h1 : nFrz * (D * T) ≤ 2 * W := by
        calc nFrz * (D * T) ≤ 2 * (W / (D * T)) * (D * T) := Nat.mul_le_mul_right _ hnFrz
          _ = 2 * ((W / (D * T)) * (D * T)) := by ring
          _ ≤ 2 * W := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      have h1r : (nFrz : ℝ) * ((D : ℝ) * (T : ℝ)) ≤ 2 * (W : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀ (mul_pos hD_pos_r hT_pos_r)).mpr h1r
    have hL2_r : (∑ a : Fin nFrz, (w_frz a : ℝ) ^ 2) ≤ (C_frz : ℝ) * (W : ℝ) * (T : ℝ) := by
      exact_mod_cast hL2
    have hsq_bd : (∑ a : Fin nFrz, (w_frz a : ℝ)) ^ 2 ≤ ((C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ^ 2 := by
      have h2C : (2 * C_frz : ℝ) ≤ (C : ℝ) ^ 2 := by
        have hC1 : 1 ≤ C := by dsimp only [C]; have : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
        have h2leC : 2 * C_frz ≤ C := by dsimp only [C, C_frz]; omega
        have hnat : 2 * C_frz ≤ C ^ 2 := le_trans h2leC (le_self_pow₀ hC1 (by norm_num))
        exact_mod_cast hnat
      calc (∑ a : Fin nFrz, (w_frz a : ℝ)) ^ 2
          ≤ (nFrz : ℝ) * (∑ a : Fin nFrz, (w_frz a : ℝ) ^ 2) := by simpa using hcs
        _ ≤ (2 * (W : ℝ) / ((D : ℝ) * (T : ℝ))) * ((C_frz : ℝ) * (W : ℝ) * (T : ℝ)) :=
            mul_le_mul hcard_r hL2_r (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 * (C_frz : ℝ)) * (W : ℝ) ^ 2 / (D : ℝ) := by field_simp
        _ ≤ (C : ℝ) ^ 2 * (W : ℝ) ^ 2 / (D : ℝ) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2C (sq_nonneg _)) (le_of_lt hD_pos_r)
        _ = ((C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ^ 2 := by rw [div_pow, mul_pow, hsqD]
    have hnnL : 0 ≤ ∑ a : Fin nFrz, (w_frz a : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hnnR : 0 ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) := by positivity
    exact (sq_le_sq₀ hnnL hnnR).mp hsq_bd
  exact ⟨hcount, hmax, hL2_C, hL1⟩

private lemma p7c_act_and_glob {g ℓ_ar D R_blk b a_sc T W w_min : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ_ar)
    (hD : 1000000000 * (g + 1) ^ 2 + 1000000000 ≤ D)
    (hRT : R_blk * D ^ (2 * ℓ_ar + 10) * b * a_sc ≤ T)
    (hT_ge_Dc : 2 * D ^ (2 * ℓ_ar + 25) ≤ T)
    (hMch_le_T : D ^ (2 * ℓ_ar + 10) ≤ T)
    (hwmin_le : w_min ≤ 2 * T / D ^ (2 * ℓ_ar + 25))
    (hpad_frz_le : D ^ (2 * ℓ_ar + 10) * (2 * (1300000 * g * D ^ 2 + 1) * D ^ 4 + 4) * w_min ≤ T / D ^ 4) :
    let c := 2 * ℓ_ar + 25
    let M_ch := D ^ (2 * ℓ_ar + 10)
    let U := D ^ 4
    let K_exp := 1300000 * g * D ^ 2 + 1
    let R := R_blk * M_ch * b
    let H_en := R * a_sc ^ 2
    let C := 10000000 * (g + 1) ^ 2
    (∀ (E_cell : ℕ),
      E_cell ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
        (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
    (2 * w_min ≤ T / D ^ ℓ_ar) ∧
    (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
    (∀ (sumFrzAr sumSeamR : ℕ),
      sumFrzAr ≤ C * W →
      sumSeamR ≤ 11 * W →
      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
        (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
        C * W * (1 + Nat.log 2 D) ^ 2) := by
  intro c M_ch U K_exp R H_en C
  have hD_ge2 : 2 ≤ D := by omega
  have hDc_pos : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hMch_pos : 1 ≤ M_ch := Nat.one_le_pow _ _ (by omega)
  have hMR : M_ch * (R_blk * b) = R := by dsimp only [R]; ring
  have hAct_max : ∀ (E_cell : ℕ), E_cell ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
        (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar := by
    intro E_cell hEc
    have hsqrt_le : ∀ E : ℕ, E ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
        Nat.sqrt (2 * (R_blk * b) * E) ≤ 2000 * (g + 1) * T / D ^ (ℓ_ar + 4) := by
      intro E hE
      have hmul : (Nat.sqrt (2 * (R_blk * b) * E) * D ^ (ℓ_ar + 4)) ^ 2 ≤ (2000 * (g + 1) * T) ^ 2 := by
        have hMch_eq : M_ch = D ^ (2 * (ℓ_ar + 4)) * D ^ 2 := by
          dsimp only [M_ch]; rw [show 2 * ℓ_ar + 10 = 2 * (ℓ_ar + 4) + 2 by omega, pow_add]
        have h1 : M_ch * (2 * (R_blk * b) * E) ≤ (2 * (2 * g + 2) * 700000) * D ^ 2 * T ^ 2 := by
          calc M_ch * (2 * (R_blk * b) * E) = 2 * (M_ch * (R_blk * b)) * E := by ring
            _ = 2 * R * E := by rw [hMR]
            _ ≤ 2 * R * ((2 * g + 2) * 700000 * D ^ 2 * H_en) := Nat.mul_le_mul_left _ hE
            _ = (2 * (2 * g + 2) * 700000) * D ^ 2 * (R * a_sc) ^ 2 := by dsimp only [H_en]; ring
            _ ≤ (2 * (2 * g + 2) * 700000) * D ^ 2 * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRT 2)
        have h2 : D ^ (2 * (ℓ_ar + 4)) * (2 * (R_blk * b) * E) ≤ (2 * (2 * g + 2) * 700000) * T ^ 2 := by
          have h3 : D ^ 2 * (D ^ (2 * (ℓ_ar + 4)) * (2 * (R_blk * b) * E)) ≤
              D ^ 2 * ((2 * (2 * g + 2) * 700000) * T ^ 2) := by
            calc D ^ 2 * (D ^ (2 * (ℓ_ar + 4)) * (2 * (R_blk * b) * E))
                = M_ch * (2 * (R_blk * b) * E) := by rw [hMch_eq]; ring
              _ ≤ (2 * (2 * g + 2) * 700000) * D ^ 2 * T ^ 2 := h1
              _ = D ^ 2 * ((2 * (2 * g + 2) * 700000) * T ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_left h3 (by positivity)
        have h3 : 2 * (2 * g + 2) * 700000 ≤ (2000 * (g + 1)) ^ 2 := by
          have hgp : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
          calc 2 * (2 * g + 2) * 700000 = 2800000 * (g + 1) := by ring
            _ ≤ 4000000 * (g + 1) ^ 2 := Nat.mul_le_mul (by norm_num) hgp
            _ = (2000 * (g + 1)) ^ 2 := by ring
        calc (Nat.sqrt (2 * (R_blk * b) * E) * D ^ (ℓ_ar + 4)) ^ 2
            = (Nat.sqrt (2 * (R_blk * b) * E)) ^ 2 * D ^ (2 * (ℓ_ar + 4)) := by
              rw [mul_pow, ← pow_mul, mul_comm (ℓ_ar + 4) 2]
          _ ≤ (2 * (R_blk * b) * E) * D ^ (2 * (ℓ_ar + 4)) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
          _ = D ^ (2 * (ℓ_ar + 4)) * (2 * (R_blk * b) * E) := by ring
          _ ≤ (2 * (2 * g + 2) * 700000) * T ^ 2 := h2
          _ ≤ (2000 * (g + 1)) ^ 2 * T ^ 2 := Nat.mul_le_mul_right _ h3
          _ = (2000 * (g + 1) * T) ^ 2 := by ring
      have hlin : Nat.sqrt (2 * (R_blk * b) * E) * D ^ (ℓ_ar + 4) ≤ 2000 * (g + 1) * T :=
        sq_le_sq_nat hmul
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hlin
    have hs1 := hsqrt_le E_cell hEc
    have hs2 := hsqrt_le (650000 * D ^ 2 * H_en) (by
      have hle : 650000 ≤ (2 * g + 2) * 700000 := by omega
      calc 650000 * D ^ 2 * H_en = 650000 * (D ^ 2 * H_en) := by ring
        _ ≤ ((2 * g + 2) * 700000) * (D ^ 2 * H_en) := Nat.mul_le_mul_right _ hle
        _ = (2 * g + 2) * 700000 * D ^ 2 * H_en := by ring)
    have hK_bd : 1 + K_exp + g ≤ 2000000 * g * D ^ 2 := by
      have hD2 : 4 ≤ D ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ D ^ 2 := Nat.pow_le_pow_left hD_ge2 2
      have h7 : g + 2 ≤ 700000 * (g * D ^ 2) := by
        have h1 : g ≤ g * D ^ 2 := Nat.le_mul_of_pos_right g (by omega)
        have h2 : 1 ≤ g * D ^ 2 := Nat.mul_pos hg (by omega)
        omega
      dsimp only [K_exp]; linarith
    have hT_ge_D4 : D ^ (ℓ_ar + 4) ≤ T := by
      have h1 : D ^ (ℓ_ar + 4) ≤ D ^ c := Nat.pow_le_pow_right (by omega) (by dsimp only [c]; omega)
      dsimp only [c] at h1; omega
    have hgp_sq : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    have h1_term : (1 + K_exp + g) * (3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3) ≤ T / (4 * D ^ ℓ_ar) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hD4 : D ^ (ℓ_ar + 4) = D ^ ℓ_ar * D ^ 4 := by rw [pow_add]
      have hmul1 : (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) * D ^ ℓ_ar * D ^ 4 ≤ 2000 * (g + 1) * T := by
        calc (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) * D ^ ℓ_ar * D ^ 4
            = (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) * D ^ (ℓ_ar + 4) := by rw [hD4]; ring
          _ ≤ 2000 * (g + 1) * T := Nat.div_mul_le_self _ _
      have hD4_big : (2000000 * g * D ^ 2) * (3 * 2000 * (g + 1) + 3) * 4 ≤ D ^ 4 := by
        have h1 : 4 * (2000000 * g) * (6000 * (g + 1) + 3) ≤ D ^ 2 := by
          have hg1 : 4 * (2000000 * g) ≤ D := by omega
          have hg2 : 6000 * (g + 1) + 3 ≤ D := by omega
          calc 4 * (2000000 * g) * (6000 * (g + 1) + 3) ≤ D * D := Nat.mul_le_mul hg1 hg2
            _ = D ^ 2 := by ring
        calc (2000000 * g * D ^ 2) * (3 * 2000 * (g + 1) + 3) * 4
            = (4 * (2000000 * g) * (6000 * (g + 1) + 3)) * D ^ 2 := by ring
          _ ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ h1
          _ = D ^ 4 := by ring
      have hfinal_mul : ((1 + K_exp + g) * (3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3) * (4 * D ^ ℓ_ar)) * D ^ 4 ≤
          T * D ^ 4 := by
        have h3T : 3 * D ^ ℓ_ar * D ^ 4 ≤ 3 * T := by
          calc 3 * D ^ ℓ_ar * D ^ 4 = 3 * D ^ (ℓ_ar + 4) := by rw [hD4]; ring
            _ ≤ 3 * T := Nat.mul_le_mul_left 3 hT_ge_D4
        calc ((1 + K_exp + g) * (3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3) * (4 * D ^ ℓ_ar)) * D ^ 4
            = (1 + K_exp + g) * 4 * (3 * ((2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) * D ^ ℓ_ar * D ^ 4) + 3 * D ^ ℓ_ar * D ^ 4) := by ring
          _ ≤ (2000000 * g * D ^ 2) * 4 * (3 * (2000 * (g + 1) * T) + 3 * T) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right 4 hK_bd) (Nat.add_le_add (Nat.mul_le_mul_left 3 hmul1) h3T)
          _ = ((2000000 * g * D ^ 2) * (3 * 2000 * (g + 1) + 3) * 4) * T := by ring
          _ ≤ D ^ 4 * T := Nat.mul_le_mul_right T hD4_big
          _ = T * D ^ 4 := by ring
      exact Nat.le_of_mul_le_mul_right hfinal_mul (by positivity)
    have h2_term : (2 * (2 * K_exp * U + 4) + 3) * w_min ≤ T / (4 * D ^ ℓ_ar) := by
      have hle_Mch : 2 * (2 * K_exp * U + 4) + 3 ≤ 4 * (2 * K_exp * U + 4) := by omega
      have h4_le_Mch : 4 * D ^ ℓ_ar ≤ M_ch := by
        have h1 : 4 ≤ D ^ (ℓ_ar + 10) := by
          have : 4 ≤ D := by omega
          calc 4 ≤ D := this
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ (ℓ_ar + 10) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 4 * D ^ ℓ_ar ≤ D ^ (ℓ_ar + 10) * D ^ ℓ_ar := Nat.mul_le_mul_right _ h1
          _ = D ^ (2 * ℓ_ar + 10) := by rw [← pow_add]; congr 1; ring
      have hprod : (2 * (2 * K_exp * U + 4) + 3) * w_min * (4 * D ^ ℓ_ar) ≤ T := by
        calc (2 * (2 * K_exp * U + 4) + 3) * w_min * (4 * D ^ ℓ_ar)
            ≤ 4 * (2 * K_exp * U + 4) * w_min * M_ch :=
              Nat.mul_le_mul (Nat.mul_le_mul_right w_min hle_Mch) h4_le_Mch
          _ = 4 * (M_ch * (2 * K_exp * U + 4) * w_min) := by ring
          _ ≤ 4 * (T / D ^ 4) := Nat.mul_le_mul_left 4 hpad_frz_le
          _ ≤ D ^ 4 * (T / D ^ 4) := Nat.mul_le_mul_right _ (by
              have : 4 ≤ D := by omega
              calc 4 ≤ D := this
                _ = D ^ 1 := (pow_one D).symm
                _ ≤ D ^ 4 := Nat.pow_le_pow_right (by omega) (by omega))
          _ ≤ T := Nat.mul_div_le T _
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hprod
    have h4div : 4 * (T / (4 * D ^ ℓ_ar)) ≤ T / D ^ ℓ_ar := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 4 * (T / (4 * D ^ ℓ_ar)) * D ^ ℓ_ar = (T / (4 * D ^ ℓ_ar)) * (4 * D ^ ℓ_ar) := by ring
        _ ≤ T := Nat.div_mul_le_self _ _
    have hcomb : 2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
        (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤
        2 * ((1 + K_exp + g) * (3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3)) +
        (2 * (2 * K_exp * U + 4) + 3) * w_min := by
      have hA : (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) ≤ 3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3 := by omega
      have hB : (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) ≤
          3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3 := by omega
      set X := 3 * (2000 * (g + 1) * T / D ^ (ℓ_ar + 4)) + 3
      calc 2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
            K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
            g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
            (2 * K_exp * U + 4) * w_min) + 3 * w_min
          ≤ 2 * (X + K_exp * X + g * X + (2 * K_exp * U + 4) * w_min) + 3 * w_min := by
            refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ?_ _)) _
            exact Nat.add_le_add (Nat.add_le_add hA (Nat.mul_le_mul_left K_exp hA)) (Nat.mul_le_mul_left g hB)
        _ = 2 * ((1 + K_exp + g) * X) + (2 * (2 * K_exp * U + 4) + 3) * w_min := by ring
    omega
  have h2wmin : 2 * w_min ≤ T / D ^ ℓ_ar := by
    have h1 : 4 * D ^ ℓ_ar ≤ D ^ c := by
      have : 4 ≤ D ^ (ℓ_ar + 25) := by
        have h4 : 4 ≤ D := by omega
        calc 4 ≤ D := h4
          _ = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ (ℓ_ar + 25) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 4 * D ^ ℓ_ar ≤ D ^ (ℓ_ar + 25) * D ^ ℓ_ar := Nat.mul_le_mul_right _ this
        _ = D ^ c := by rw [← pow_add]; dsimp only [c]; congr 1; ring
    have h2 : 2 * w_min * D ^ ℓ_ar ≤ T := by
      have hw2 : w_min * D ^ c ≤ 2 * T := by
        calc w_min * D ^ c ≤ (2 * T / D ^ c) * D ^ c := Nat.mul_le_mul_right _ hwmin_le
          _ ≤ 2 * T := Nat.div_mul_le_self _ _
      have hmul : (2 * w_min * D ^ ℓ_ar) * D ^ c ≤ T * D ^ c := by
        calc (2 * w_min * D ^ ℓ_ar) * D ^ c = (2 * D ^ ℓ_ar) * (w_min * D ^ c) := by ring
          _ ≤ (2 * D ^ ℓ_ar) * (2 * T) := Nat.mul_le_mul_left _ hw2
          _ = T * (4 * D ^ ℓ_ar) := by ring
          _ ≤ T * D ^ c := Nat.mul_le_mul_left T h1
      exact Nat.le_of_mul_le_mul_right hmul hDc_pos
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h2
  have hSlots : 1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c := by
    have hK_U : 1 + K_exp + (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ 10 := by
      have hgp : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
      have h1 : 10 * K_exp + 2 * g + 10 ≤ D ^ 4 := by
        have hDg : 20000000 * g + 100 ≤ D := by omega
        have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hstep : 10 * (1300000 * g * D ^ 2 + 1) + 2 * g + 10 ≤ (20000000 * g + 100) * D ^ 2 := by
          have hg2 : 2 * g ≤ 2 * g * D ^ 2 := Nat.le_mul_of_pos_right _ hD2
          have h20 : 20 ≤ 100 * D ^ 2 := by omega
          calc 10 * (1300000 * g * D ^ 2 + 1) + 2 * g + 10
              = 13000000 * g * D ^ 2 + 2 * g + 20 := by ring
            _ ≤ 13000000 * g * D ^ 2 + 2 * g * D ^ 2 + 100 * D ^ 2 := by omega
            _ ≤ 20000000 * g * D ^ 2 + 100 * D ^ 2 := by
                have : 13000000 + 2 ≤ 20000000 := by omega
                have hmul := Nat.mul_le_mul_right (g * D ^ 2) this
                linarith
            _ = (20000000 * g + 100) * D ^ 2 := by ring
        dsimp only [K_exp]
        calc 10 * (1300000 * g * D ^ 2 + 1) + 2 * g + 10 ≤ (20000000 * g + 100) * D ^ 2 := hstep
          _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hDg
          _ ≤ D * D ^ 3 := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (by omega))
          _ = D ^ 4 := by ring
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
      have hstep2 : 1 + K_exp + (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ (10 * K_exp + 2 * g + 10) * U := by
        have hle1 : 3 * K_exp + 2 * g + 7 ≤ (4 * K_exp + 2 * g + 10) * U :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ hU1)
        linarith
      calc 1 + K_exp + (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U)
          ≤ (10 * K_exp + 2 * g + 10) * U := hstep2
        _ ≤ D ^ 4 * D ^ 4 := Nat.mul_le_mul_right _ h1
        _ = D ^ 8 := by ring
        _ ≤ D ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    calc 1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U)
        ≤ M_ch * (1 + K_exp + (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U)) := by
          have h1 : 1 + K_exp ≤ M_ch * (1 + K_exp) := Nat.le_mul_of_pos_left _ hMch_pos
          linarith
      _ ≤ M_ch * D ^ 10 := Nat.mul_le_mul_left M_ch hK_U
      _ = D ^ (2 * ℓ_ar + 20) := by dsimp only [M_ch]; rw [← pow_add]
      _ ≤ D ^ c := Nat.pow_le_pow_right (by omega) (by dsimp only [c]; omega)
  have hGlob : ∀ (sumFrzAr sumSeamR : ℕ), sumFrzAr ≤ C * W → sumSeamR ≤ 11 * W →
      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
        (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
        C * W * (1 + Nat.log 2 D) ^ 2 := by
    intro sumFrzAr sumSeamR hsf hss
    have hlogD_ge : 29 ≤ Nat.log 2 D := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      have : 2 ^ 29 ≤ 1000000000 := by norm_num
      omega
    have hgp : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    have hK_le_D8 : 1 + K_exp + g + 2 * K_exp * U + 2 ≤ D ^ 8 := by
      have h1 : 4 * K_exp + g + 10 ≤ D ^ 4 := by
        have hDg : 10000000 * g + 100 ≤ D := by omega
        have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hstep : 4 * (1300000 * g * D ^ 2 + 1) + g + 10 ≤ (10000000 * g + 100) * D ^ 2 := by
          have hg2 : g ≤ g * D ^ 2 := Nat.le_mul_of_pos_right _ hD2
          have h14 : 14 ≤ 100 * D ^ 2 := by omega
          have hmul : (5200000 + 1) * (g * D ^ 2) ≤ 10000000 * (g * D ^ 2) := Nat.mul_le_mul_right _ (by omega)
          linarith
        dsimp only [K_exp]
        calc 4 * (1300000 * g * D ^ 2 + 1) + g + 10 ≤ (10000000 * g + 100) * D ^ 2 := hstep
          _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hDg
          _ ≤ D * D ^ 3 := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (by omega))
          _ = D ^ 4 := by ring
      have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
      have hstep2 : 1 + K_exp + g + 2 * K_exp * U + 2 ≤ (4 * K_exp + g + 10) * U := by
        have hle1 : K_exp + g + 3 ≤ (2 * K_exp + g + 10) * U := le_trans (by omega) (Nat.le_mul_of_pos_right _ hU1)
        linarith
      calc 1 + K_exp + g + 2 * K_exp * U + 2 ≤ (4 * K_exp + g + 10) * U := hstep2
        _ ≤ D ^ 4 * D ^ 4 := Nat.mul_le_mul_right _ h1
        _ = D ^ 8 := by ring
    have hlogK : 2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ 19 * (1 + Nat.log 2 D) := by
      have hD_lt : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
      have hlt : 1 + K_exp + g + 2 * K_exp * U + 2 < 2 ^ (8 * (Nat.log 2 D + 1)) := by
        calc 1 + K_exp + g + 2 * K_exp * U + 2 ≤ D ^ 8 := hK_le_D8
          _ < (2 ^ (Nat.log 2 D + 1)) ^ 8 := Nat.pow_lt_pow_left hD_lt (by norm_num)
          _ = 2 ^ (8 * (Nat.log 2 D + 1)) := by rw [← pow_mul, mul_comm]
      have hlog_lt := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hMch_div : 3 * g * (W / (D * T)) * M_ch ≤ 3 * g * W := by
      have hMch_le_DT : M_ch ≤ D * T := le_trans hMch_le_T (Nat.le_mul_of_pos_left T (by omega))
      calc 3 * g * (W / (D * T)) * M_ch = 3 * g * ((W / (D * T)) * M_ch) := by ring
        _ ≤ 3 * g * ((W / (D * T)) * (D * T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMch_le_DT)
        _ ≤ 3 * g * W := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have hw_term1 : (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min ≤ W := by
      have h1 : 12 * M_ch * (1 + K_exp + g + 2 * K_exp * U + 2) ≤ D ^ c := by
        have : 12 ≤ D ^ 7 := by
          have : 12 ≤ D := by omega
          calc 12 ≤ D := this
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        calc 12 * M_ch * (1 + K_exp + g + 2 * K_exp * U + 2)
            ≤ D ^ 7 * D ^ (2 * ℓ_ar + 10) * D ^ 8 := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) hK_le_D8
          _ = D ^ c := by rw [← pow_add, ← pow_add]; dsimp only [c]; congr 1; ring
      have hw2 : w_min * D ^ c ≤ 2 * T := by
        calc w_min * D ^ c ≤ (2 * T / D ^ c) * D ^ c := Nat.mul_le_mul_right _ hwmin_le
          _ ≤ 2 * T := Nat.div_mul_le_self _ _
      have hmul : ((W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min) * D ^ c ≤ W * D ^ c := by
        calc ((W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min) * D ^ c
            = (W / (D * T)) * (6 * M_ch * (1 + K_exp + g + 2 * K_exp * U + 2)) * (w_min * D ^ c) := by ring
          _ ≤ (W / (D * T)) * (6 * M_ch * (1 + K_exp + g + 2 * K_exp * U + 2)) * (2 * T) :=
              Nat.mul_le_mul_left _ hw2
          _ = ((W / (D * T)) * T) * (12 * M_ch * (1 + K_exp + g + 2 * K_exp * U + 2)) := by ring
          _ ≤ W * D ^ c := by
              have hWT : (W / (D * T)) * T ≤ W := by
                calc (W / (D * T)) * T ≤ (W / (D * T)) * (D * T) :=
                      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left T (by omega))
                  _ ≤ W := Nat.div_mul_le_self _ _
              exact Nat.mul_le_mul hWT h1
      exact Nat.le_of_mul_le_mul_right hmul hDc_pos
    have hw_term2 : (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤ W := by
      have h1 : 8 * (650000 * g) * D * U * M_ch ≤ D ^ c := by
        have hcoef : 8 * (650000 * g) ≤ D := by omega
        calc 8 * (650000 * g) * D * U * M_ch
            ≤ D * D * D ^ 4 * D ^ (2 * ℓ_ar + 10) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D hcoef))
          _ = D ^ (2 * ℓ_ar + 16) := by ring
          _ ≤ D ^ c := Nat.pow_le_pow_right (by omega) (by dsimp only [c]; omega)
      have hw2 : w_min * D ^ c ≤ 2 * T := by
        calc w_min * D ^ c ≤ (2 * T / D ^ c) * D ^ c := Nat.mul_le_mul_right _ hwmin_le
          _ ≤ 2 * T := Nat.div_mul_le_self _ _
      have hmul : ((650000 * g * D * (W / T)) * U * M_ch * 4 * w_min) * D ^ c ≤ W * D ^ c := by
        calc ((650000 * g * D * (W / T)) * U * M_ch * 4 * w_min) * D ^ c
            = (W / T) * (4 * (650000 * g) * D * U * M_ch) * (w_min * D ^ c) := by ring
          _ ≤ (W / T) * (4 * (650000 * g) * D * U * M_ch) * (2 * T) := Nat.mul_le_mul_left _ hw2
          _ = ((W / T) * T) * (8 * (650000 * g) * D * U * M_ch) := by ring
          _ ≤ W * D ^ c := Nat.mul_le_mul (Nat.div_mul_le_self _ _) h1
      exact Nat.le_of_mul_le_mul_right hmul hDc_pos
    have hsum_inner : sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch ≤ (C + 200 * g) * W := by
      calc sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch
          ≤ C * W + 12 * (11 * W) + 3 * g * W :=
            Nat.add_le_add (Nat.add_le_add hsf (Nat.mul_le_mul_left 12 hss)) hMch_div
        _ = (C + (132 + 3 * g)) * W := by ring
        _ ≤ (C + 200 * g) * W := Nat.mul_le_mul_right W (by omega)
    have h1 : (19 * (1 + Nat.log 2 D)) * ((C + 200 * g) * W) + 2 * W ≤ C * W * (1 + Nat.log 2 D) ^ 2 := by
      have hsqL : 30 * (1 + Nat.log 2 D) ≤ (1 + Nat.log 2 D) ^ 2 := by
        have h30 : 30 ≤ 1 + Nat.log 2 D := by omega
        calc 30 * (1 + Nat.log 2 D) ≤ (1 + Nat.log 2 D) * (1 + Nat.log 2 D) := Nat.mul_le_mul_right _ h30
          _ = (1 + Nat.log 2 D) ^ 2 := by ring
      have h19 : 19 * (C + 200 * g) + 2 ≤ 30 * C := by dsimp only [C]; omega
      have hW_le : 2 * W ≤ 2 * (1 + Nat.log 2 D) * W := by
        calc 2 * W = 2 * 1 * W := by ring
          _ ≤ 2 * (1 + Nat.log 2 D) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2 (by omega))
      calc (19 * (1 + Nat.log 2 D)) * ((C + 200 * g) * W) + 2 * W
          ≤ (19 * (1 + Nat.log 2 D)) * ((C + 200 * g) * W) + 2 * (1 + Nat.log 2 D) * W :=
            Nat.add_le_add_left hW_le _
        _ = (19 * (C + 200 * g) + 2) * (1 + Nat.log 2 D) * W := by ring
        _ ≤ (30 * C) * (1 + Nat.log 2 D) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ h19)
        _ = C * W * (30 * (1 + Nat.log 2 D)) := by ring
        _ ≤ C * W * (1 + Nat.log 2 D) ^ 2 := Nat.mul_le_mul_left _ hsqL
    calc (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
          (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
        (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
        (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min
        ≤ (19 * (1 + Nat.log 2 D)) * ((C + 200 * g) * W) + W + W :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hlogK hsum_inner) hw_term1) hw_term2
      _ = (19 * (1 + Nat.log 2 D)) * ((C + 200 * g) * W) + 2 * W := by ring
      _ ≤ C * W * (1 + Nat.log 2 D) ^ 2 := h1
  exact ⟨hAct_max, h2wmin, hSlots, hGlob⟩

private lemma p7c_relay_and_pad {g ℓ_ar D F P b T R' : ℕ}
    (hg : 1 ≤ g)
    (hD1 : 280000000 * g + 140000000 ≤ D) (hD2 : 3000000 * g + 10 ≤ D)
    (hF_pos : 1 ≤ F) (hF_ge_Dpow : D ^ (1000 * (ℓ_ar + 1)) ≤ F)
    (hb_pos : 1 ≤ b) (hb_eq_FP : b = F * P)
    (hT : 2 * F ^ 3 * b * D ^ (2 * ℓ_ar + 10) * D ^ (2 * ℓ_ar + 25) ≤ T)
    (hRT : R' * b * F ^ 3 ≤ T)
    (hwmin_le : (T + D ^ (2 * ℓ_ar + 25) - 1) / D ^ (2 * ℓ_ar + 25) ≤ 2 * T / D ^ (2 * ℓ_ar + 25)) :
    let c : ℕ := 2 * ℓ_ar + 25
    let M_ch : ℕ := D ^ (2 * ℓ_ar + 10)
    let U : ℕ := D ^ 4
    let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
    let a_sc : ℕ := F ^ 3
    let R : ℕ := R' * b
    let H_en : ℕ := R * a_sc ^ 2
    let w_min : ℕ := (T + D ^ c - 1) / D ^ c
    (∀ E_B : ℕ, E_B ≤ P * (2 * g + 1) * 700000 * D ^ 2 * H_en →
      3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
    M_ch * (2 * K_exp * U + 4) * w_min ≤ T / D ^ 4 := by
  intro c M_ch U K_exp a_sc R H_en w_min
  have hD_ge2 : 2 ≤ D := by omega
  have hDc_pos : 0 < D ^ c := Nat.pow_pos (by omega)
  have hMch_pos : 1 ≤ M_ch := Nat.one_le_pow _ _ (by omega)
  have hB_relay : ∀ E_B : ℕ, E_B ≤ P * (2 * g + 1) * 700000 * D ^ 2 * H_en →
      3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min := by
    intro E_B hEB
    have hF_big : 200 * (2 * g + 1) * 700000 * D ^ 2 * D ^ (2 * c) ≤ F := by
      have hc_le : 2 * c + 5 ≤ 1000 * (ℓ_ar + 1) := by dsimp only [c]; omega
      have hcoef : 200 * (2 * g + 1) * 700000 ≤ D ^ 3 := by
        have h1 : 200 * (2 * g + 1) * 700000 ≤ D :=
          calc 200 * (2 * g + 1) * 700000 = 280000000 * g + 140000000 := by ring
            _ ≤ D := hD1
        calc 200 * (2 * g + 1) * 700000 ≤ D := h1
          _ = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 200 * (2 * g + 1) * 700000 * D ^ 2 * D ^ (2 * c)
          ≤ D ^ 3 * D ^ 2 * D ^ (2 * c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
        _ = D ^ (2 * c + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ D ^ (1000 * (ℓ_ar + 1)) := Nat.pow_le_pow_right (by omega) hc_le
        _ ≤ F := hF_ge_Dpow
    have hmul : 2 * R' * E_B * (100 * (D ^ c) ^ 2) ≤ T ^ 2 := by
      have h1 : F * (2 * R' * E_B) ≤ 2 * (2 * g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2 := by
        have hFP : F * (R' * P) = R := by dsimp only [R]; rw [hb_eq_FP]; ring
        calc F * (2 * R' * E_B)
            ≤ F * (2 * R' * (P * (2 * g + 1) * 700000 * D ^ 2 * H_en)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hEB)
          _ = 2 * (2 * g + 1) * 700000 * D ^ 2 * (F * (R' * P)) * H_en := by ring
          _ = 2 * (2 * g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2 := by rw [hFP]; dsimp only [H_en]; ring
      have h2 : (100 * (D ^ c) ^ 2) * (2 * (2 * g + 1) * 700000 * D ^ 2) ≤ F := by
        have : (D ^ c) ^ 2 = D ^ (2 * c) := by rw [← pow_mul]; congr 1; ring
        rw [this]
        calc (100 * D ^ (2 * c)) * (2 * (2 * g + 1) * 700000 * D ^ 2)
            = 200 * (2 * g + 1) * 700000 * D ^ 2 * D ^ (2 * c) := by ring
          _ ≤ F := hF_big
      have h3 : F * (2 * R' * E_B * (100 * (D ^ c) ^ 2)) ≤ F * T ^ 2 := by
        calc F * (2 * R' * E_B * (100 * (D ^ c) ^ 2))
            = (100 * (D ^ c) ^ 2) * (F * (2 * R' * E_B)) := by ring
          _ ≤ (100 * (D ^ c) ^ 2) * (2 * (2 * g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2) :=
              Nat.mul_le_mul_left _ h1
          _ = ((100 * (D ^ c) ^ 2) * (2 * (2 * g + 1) * 700000 * D ^ 2)) * (R * a_sc) ^ 2 := by ring
          _ ≤ F * (R * a_sc) ^ 2 := Nat.mul_le_mul_right _ h2
          _ ≤ F * T ^ 2 := Nat.mul_le_mul_left F (Nat.pow_le_pow_left hRT 2)
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hsq : Nat.sqrt (2 * R' * E_B) * (10 * D ^ c) ≤ T := by
      have h1 : (Nat.sqrt (2 * R' * E_B) * (10 * D ^ c)) ^ 2 ≤ T ^ 2 := by
        calc (Nat.sqrt (2 * R' * E_B) * (10 * D ^ c)) ^ 2
            = (Nat.sqrt (2 * R' * E_B)) ^ 2 * (100 * (D ^ c) ^ 2) := by ring
          _ ≤ (2 * R' * E_B) * (100 * (D ^ c) ^ 2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
          _ ≤ T ^ 2 := hmul
      exact sq_le_sq_nat h1
    have hdiv10 : Nat.sqrt (2 * R' * E_B) ≤ T / (10 * D ^ c) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr hsq
    have hT_ge10 : 10 * D ^ c ≤ T := by
      have hF10 : 10 ≤ F := by
        have h1 : 10 ≤ D ^ (1000 * (ℓ_ar + 1)) := by
          calc 10 ≤ D := by omega
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ (1000 * (ℓ_ar + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h1 hF_ge_Dpow
      have ha10 : 10 ≤ a_sc := le_trans hF10 (le_self_pow₀ hF_pos (by norm_num))
      have h1 : 1 ≤ b * M_ch := Nat.mul_pos hb_pos hMch_pos
      have h2 : 10 * D ^ c ≤ 2 * a_sc * b * M_ch * D ^ c := by
        calc 10 * D ^ c ≤ a_sc * D ^ c := Nat.mul_le_mul_right _ ha10
          _ = a_sc * 1 * D ^ c := by ring
          _ ≤ a_sc * (2 * (b * M_ch)) * D ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = 2 * a_sc * b * M_ch * D ^ c := by ring
      exact le_trans h2 hT
    have hwmin_ge : T / D ^ c ≤ w_min := Nat.div_le_div_right (by omega)
    have h10 : 10 * (T / (10 * D ^ c)) ≤ T / D ^ c := by
      rw [Nat.le_div_iff_mul_le hDc_pos]
      calc 10 * (T / (10 * D ^ c)) * D ^ c = (T / (10 * D ^ c)) * (10 * D ^ c) := by ring
        _ ≤ T := Nat.div_mul_le_self T _
    have hge10 : 10 ≤ T / D ^ c := (Nat.le_div_iff_mul_le hDc_pos).mpr hT_ge10
    omega
  have hpad_frz_le : M_ch * (2 * K_exp * U + 4) * w_min ≤ T / D ^ 4 := by
    have hnum : 2 * M_ch * (2 * K_exp * U + 4) * D ^ 4 ≤ D ^ c := by
      have hK_le : 2 * K_exp * U + 4 ≤ D ^ 8 := by
        have h1 : 2 * K_exp + 4 ≤ D ^ 4 := by
          have hDg : 3000000 * g + 10 ≤ D := by omega
          have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
          have hstep : 2 * (1300000 * g * D ^ 2 + 1) + 4 ≤ (3000000 * g + 10) * D ^ 2 := by
            have h6 : 6 ≤ 10 * D ^ 2 := by omega
            have hmul : 2600000 * (g * D ^ 2) ≤ 3000000 * (g * D ^ 2) := Nat.mul_le_mul_right _ (by omega)
            linarith
          calc 2 * K_exp + 4 = 2 * (1300000 * g * D ^ 2 + 1) + 4 := rfl
            _ ≤ (3000000 * g + 10) * D ^ 2 := hstep
            _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hDg
            _ ≤ D * D ^ 3 := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (by omega))
            _ = D ^ 4 := by ring
        have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
        have hstep2 : 2 * K_exp * U + 4 ≤ (2 * K_exp + 4) * U := by
          have h4 : 4 ≤ 4 * U := Nat.le_mul_of_pos_right 4 hU1
          linarith
        calc 2 * K_exp * U + 4 ≤ (2 * K_exp + 4) * U := hstep2
          _ ≤ D ^ 4 * D ^ 4 := Nat.mul_le_mul_right _ h1
          _ = D ^ 8 := by ring
      have hc_eq : 2 * ℓ_ar + 10 + 8 + 4 + 1 ≤ c := by dsimp only [c]; omega
      calc 2 * M_ch * (2 * K_exp * U + 4) * D ^ 4
          ≤ D * D ^ (2 * ℓ_ar + 10) * D ^ 8 * D ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hD_ge2) hK_le)
        _ = D ^ (2 * ℓ_ar + 10 + 8 + 4 + 1) := by ring
        _ ≤ D ^ c := Nat.pow_le_pow_right (by omega) hc_eq
    have h1 : M_ch * (2 * K_exp * U + 4) * w_min * D ^ 4 ≤ T := by
      have hw2 : w_min * D ^ c ≤ 2 * T := by
        calc w_min * D ^ c ≤ (2 * T / D ^ c) * D ^ c := Nat.mul_le_mul_right _ hwmin_le
          _ ≤ 2 * T := Nat.div_mul_le_self _ _
      have hmul : (M_ch * (2 * K_exp * U + 4) * w_min * D ^ 4) * D ^ c ≤ T * D ^ c := by
        calc (M_ch * (2 * K_exp * U + 4) * w_min * D ^ 4) * D ^ c
            = (M_ch * (2 * K_exp * U + 4) * D ^ 4) * (w_min * D ^ c) := by ring
          _ ≤ (M_ch * (2 * K_exp * U + 4) * D ^ 4) * (2 * T) := Nat.mul_le_mul_left _ hw2
          _ = T * (2 * M_ch * (2 * K_exp * U + 4) * D ^ 4) := by ring
          _ ≤ T * D ^ c := Nat.mul_le_mul_left T hnum
      exact Nat.le_of_mul_le_mul_right hmul hDc_pos
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1
  exact ⟨hB_relay, hpad_frz_le⟩

private lemma part7c_params_and_bounds (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ)
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ_ar) :
    let c : ℕ := 2 * ℓ_ar + 25
    ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
      ∀ (D : ℕ), D₀ ≤ D →
        let M_ch : ℕ := D ^ (2 * ℓ_ar + 10)
        let U : ℕ := D ^ 4
        let s_cell : ℕ := 1 + 100 * D + g
        let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
        ∃ (e_F : ℕ),
          let F : ℕ := p ^ e_F
          let a_sc : ℕ := F ^ 3
          let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
          let ν : ℕ := s_cell * M_gen
          1 ≤ e_F ∧
          max (D ^ (1000 * (ℓ_ar + 1))) (10000 * (g + 1) * D) ≤ F ∧
          1 < ν ∧
          ∀ (b₀ : ℕ), 1 ≤ b₀ →
            ∃ (e_b : ℕ),
              let b : ℕ := p ^ e_b
              let e_P : ℕ := e_b - e_F
              let P : ℕ := p ^ e_P
              let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
              let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
              e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ 1 ≤ T₀ ∧
              (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
              ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                let R_blk : ℕ := T / (a_sc * b * M_ch)
                let R' : ℕ := R_blk * M_ch
                let R : ℕ := R' * b
                let H_en : ℕ := R * a_sc ^ 2
                let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                let E_B_tot_cap : ℕ :=
                  Nat.ceil (2 * (R_blk : ℝ) *
                    (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                    (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                      ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                w_min ≤ 2 * T / D ^ c ∧
                R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                M_ch * E_B_tot_cap ≤ P * H_en ∧
                (∀ E_B : ℕ, E_B ≤ P * (2 * g + 1) * 700000 * D ^ 2 * H_en →
                  3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                (∀ (nFrz : ℕ) (E_frz ext_frz : Fin nFrz → ℕ)
                    (w_frz : Fin nFrz → ℕ),
                  nFrz ≤ 2 * (W / (D * T)) →
                  (∀ a, E_frz a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en) →
                  T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                  (∀ a, ext_frz a ≤ 100 * D * T) →
                  (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                  (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                    M_ch * (2 * K_exp * U + 4) * w_min) →
                  nFrz ≤ C * W / (D * T) ∧
                  (∀ a, w_frz a ≤ C * D * T) ∧
                  (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                  (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                (∀ (E_cell : ℕ),
                  E_cell ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
                  2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                    K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                    g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                    (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                (∀ (sumFrzAr sumSeamR : ℕ),
                  sumFrzAr ≤ C * W →
                  sumSeamR ≤ 11 * W →
                  (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                    (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
                  (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                  (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                    C * W * (1 + Nat.log 2 D) ^ 2) := by
  intro c
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  -- Choose `D₀` and `C` cleanly depending only on `g, ℓ_ar` (independent of `D`!)
  let D₀ : ℕ := 1000000000 * (g + 1) ^ 2 + 1000000000
  let C : ℕ := 10000000 * (g + 1) ^ 2
  have hC_pos : 1 ≤ C := by
    have : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [C]; omega
  refine ⟨D₀, C, by omega, hC_pos, ?_⟩
  intro D hD M_ch U s_cell K_exp
  have hD_ge2 : 2 ≤ D := by omega
  let tgtF := max (D ^ (1000 * (ℓ_ar + 1))) (10000 * (g + 1) * D)
  let e_F := Nat.log p tgtF + 1
  let F := p ^ e_F
  let a_sc := F ^ 3
  let M_gen := 400000 * D ^ 2 * a_sc ^ 2
  let ν := s_cell * M_gen
  have hF_ge : tgtF ≤ F := le_of_lt (Nat.lt_pow_succ_log_self (by omega) tgtF)
  have hF_ge_Dpow : D ^ (1000 * (ℓ_ar + 1)) ≤ F := le_trans (le_max_left _ _) hF_ge
  have hF_ge_gD : 10000 * (g + 1) * D ≤ F := le_trans (le_max_right _ _) hF_ge
  have hF_ge_220 : 2 ^ 20 ≤ F := by
    have h1 : 2 ^ 20 ≤ D ^ 20 := Nat.pow_le_pow_left hD_ge2 20
    have h2 : D ^ 20 ≤ D ^ (1000 * (ℓ_ar + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (le_trans h1 h2) hF_ge_Dpow
  have hF_pos : 1 ≤ F := by omega
  have ha_pos : 1 ≤ a_sc := Nat.one_le_pow 3 F hF_pos
  have hν_gt1 : 1 < ν := by
    have hs1 : 1 ≤ s_cell := by omega
    have hm2 : 2 ≤ M_gen := by
      have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (by omega)
      have ha2 : 1 ≤ a_sc ^ 2 := Nat.one_le_pow _ _ ha_pos
      dsimp only [M_gen]
      calc 2 ≤ 400000 * 1 * 1 := by omega
        _ ≤ 400000 * D ^ 2 * a_sc ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD2) ha2
    dsimp only [ν]
    calc 1 < 1 * 2 := by omega
      _ ≤ s_cell * M_gen := Nat.mul_le_mul hs1 hm2
  refine ⟨e_F, by dsimp only [e_F]; omega, hF_ge, hν_gt1, ?_⟩
  intro b₀ hb₀
  let K_need := ν * D ^ c
  let A_lin := 3 * K_need * (Nat.log 2 p + 2)
  let B_lin := 15 * K_need + b₀ + 100
  obtain ⟨e_lin, he_lin1, he_lin_bd⟩ := p7_two_pow_ge_linear A_lin B_lin
  let e_b := max (e_F + 1) (max (Nat.log 2 b₀ + 1) e_lin)
  let b := p ^ e_b
  let e_P := e_b - e_F
  let P := p ^ e_P
  let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
  let T₀ := 2 * a_sc * b * M_ch * D ^ c
  have he_lt : e_F < e_b := by omega
  have hb_ge_2e : 2 ^ e_b ≤ b := Nat.pow_le_pow_left hp2 e_b
  have hb_ge_b0 : b₀ ≤ b := by
    have h1 : b₀ < 2 ^ (Nat.log 2 b₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₀
    have h2 : 2 ^ (Nat.log 2 b₀ + 1) ≤ 2 ^ e_b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (le_of_lt h1) (le_trans h2 hb_ge_2e)
  have hb_eq_FP : b = F * P := by
    dsimp only [b, F, P, e_P]; rw [← pow_add, Nat.add_sub_of_le (le_of_lt he_lt)]
  have hP_pos : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hMch_pos : 1 ≤ M_ch := Nat.one_le_pow _ _ (by omega)
  have hDc_pos : 1 ≤ D ^ c := Nat.one_le_pow _ _ (by omega)
  have hT0_pos : 1 ≤ T₀ := by
    have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha_pos) hb_pos) hMch_pos) hDc_pos
  have hMB_le : M_B_max ≤ 32 * b ^ 2 := by
    dsimp only [M_B_max]
    refine Nat.floor_le_of_le ?_
    have hlt := p7_log2_lt_lambdaConst
    have hnn : 0 ≤ Real.log 2 / lambdaConst := div_nonneg (Real.log_nonneg (by norm_num)) (by
      unfold lambdaConst; exact div_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg 3))
    have hsq : (Real.log 2 / lambdaConst) ^ 2 ≤ 1 := by nlinarith
    have hrewrite : 2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2 =
        32 * ((b : ℝ) ^ 2) * (Real.log 2 / lambdaConst) ^ 2 := by ring
    rw [hrewrite]; push_cast; nlinarith [sq_nonneg (b : ℝ)]
  have hlog_b_le : Nat.log 2 (b + 1) ≤ e_b * (Nat.log 2 p + 1) + 1 := by
    have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hpow : b + 1 < 2 ^ (e_b * (Nat.log 2 p + 1) + 1) := by
      have h1 : b ≤ (2 ^ (Nat.log 2 p + 1)) ^ e_b := Nat.pow_le_pow_left (le_of_lt hp_lt) e_b
      rw [← pow_mul, mul_comm (Nat.log 2 p + 1) e_b] at h1
      have h2 : 2 ^ (e_b * (Nat.log 2 p + 1) + 1) = 2 * 2 ^ (e_b * (Nat.log 2 p + 1)) := by
        rw [pow_succ, mul_comm]
      have hexp1 : 1 ≤ e_b * (Nat.log 2 p + 1) := Nat.mul_pos (by omega) (by omega)
      have hpos2 : 2 ≤ 2 ^ (e_b * (Nat.log 2 p + 1)) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (e_b * (Nat.log 2 p + 1)) := Nat.pow_le_pow_right (by norm_num) hexp1
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hpow
    omega
  have hlog_MB_le : Nat.log 2 (M_B_max + 1) ≤ 2 * (e_b * (Nat.log 2 p + 1) + 1) + 6 := by
    have h1 : M_B_max + 1 ≤ 32 * b ^ 2 + 1 := Nat.add_le_add_right hMB_le 1
    have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hb_le : b ≤ 2 ^ (e_b * (Nat.log 2 p + 1)) := by
      calc b = p ^ e_b := rfl
        _ ≤ (2 ^ (Nat.log 2 p + 1)) ^ e_b := Nat.pow_le_pow_left (le_of_lt hp_lt) e_b
        _ = 2 ^ (e_b * (Nat.log 2 p + 1)) := by rw [← pow_mul, mul_comm]
    have hpow : M_B_max + 1 < 2 ^ (2 * (e_b * (Nat.log 2 p + 1) + 1) + 6) := by
      have hsq : b ^ 2 ≤ 2 ^ (2 * (e_b * (Nat.log 2 p + 1))) := by
        calc b ^ 2 ≤ (2 ^ (e_b * (Nat.log 2 p + 1))) ^ 2 := Nat.pow_le_pow_left hb_le 2
          _ = 2 ^ (2 * (e_b * (Nat.log 2 p + 1))) := by rw [← pow_mul, mul_comm]
      have h256 : 2 ^ (2 * (e_b * (Nat.log 2 p + 1) + 1) + 6) = 256 * 2 ^ (2 * (e_b * (Nat.log 2 p + 1))) := by
        have : 2 * (e_b * (Nat.log 2 p + 1) + 1) + 6 = 2 * (e_b * (Nat.log 2 p + 1)) + 8 := by ring
        rw [this, pow_add]; ring
      have hpos : 1 ≤ 2 ^ (2 * (e_b * (Nat.log 2 p + 1))) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hpow
    omega
  have hsel_b : (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b := by
    have hsum_log : Nat.log 2 (b + 1) + 1 + (Nat.log 2 (M_B_max + 1) + 1) ≤
        3 * e_b * (Nat.log 2 p + 2) + 15 := by
      have h1 : e_b * (Nat.log 2 p + 1) ≤ e_b * (Nat.log 2 p + 2) := Nat.mul_le_mul_left e_b (by omega)
      have h3 : 3 * (e_b * (Nat.log 2 p + 2)) = 3 * e_b * (Nat.log 2 p + 2) := by ring
      omega
    have hstep1 : (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤
        A_lin * e_b + B_lin := by
      have hfactor : (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c =
          K_need * (Nat.log 2 (b + 1) + 1 + (Nat.log 2 (M_B_max + 1) + 1)) := by dsimp only [K_need]; ring
      rw [hfactor]
      calc K_need * (Nat.log 2 (b + 1) + 1 + (Nat.log 2 (M_B_max + 1) + 1))
          ≤ K_need * (3 * e_b * (Nat.log 2 p + 2) + 15) := Nat.mul_le_mul_left K_need hsum_log
        _ = (3 * K_need * (Nat.log 2 p + 2)) * e_b + 15 * K_need := by ring
        _ ≤ A_lin * e_b + B_lin := by dsimp only [A_lin, B_lin]; omega
    have hlin_eb : A_lin * e_b + B_lin ≤ 2 ^ e_b := by
      have hge : e_lin ≤ e_b := by omega
      have hstep : ∀ k : ℕ, e_lin ≤ k → A_lin * k + B_lin ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact he_lin_bd
        | succ m hm ih =>
          have hm1 : 1 ≤ m := le_trans he_lin1 hm
          have h1 : A_lin * (m + 1) + B_lin ≤ 2 * (A_lin * m + B_lin) := by
            have hA : A_lin ≤ A_lin * m := Nat.le_mul_of_pos_right A_lin hm1
            calc A_lin * (m + 1) + B_lin = A_lin * m + A_lin + B_lin := by ring
              _ ≤ A_lin * m + A_lin * m + 2 * B_lin := by omega
              _ = 2 * (A_lin * m + B_lin) := by ring
          calc A_lin * (m + 1) + B_lin ≤ 2 * (A_lin * m + B_lin) := h1
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      exact hstep e_b hge
    exact le_trans (le_trans hstep1 hlin_eb) hb_ge_2e
  refine ⟨e_b, he_lt, hb_ge_b0, hb_eq_FP, hT0_pos, hsel_b, ?_⟩
  intro T W hT hW R_blk R' R H_en w_min E_B_tot_cap
  have hDen_pos : 0 < a_sc * b * M_ch :=
    Nat.mul_pos (Nat.mul_pos ha_pos (Nat.one_le_pow _ _ (by omega))) hMch_pos
  have hRblk_ge : 2 * D ^ c ≤ R_blk := by
    dsimp only [R_blk]
    rw [Nat.le_div_iff_mul_le hDen_pos]
    calc 2 * D ^ c * (a_sc * b * M_ch) = T₀ := by dsimp only [T₀]; ring
      _ ≤ T := hT
  have hRblk_pos : 1 ≤ R_blk := le_trans (by omega) hRblk_ge
  have hR'_pos : 1 ≤ R' := Nat.mul_pos hRblk_pos hMch_pos
  have hR_pos : 1 ≤ R := Nat.mul_pos hR'_pos (Nat.one_le_pow _ _ (by omega))
  have hT_ge_Dc : 2 * D ^ c ≤ T := by
    have hle : 2 * D ^ c ≤ T₀ := by
      dsimp only [T₀]
      calc 2 * D ^ c = 2 * 1 * D ^ c := by ring
        _ ≤ 2 * (a_sc * b * M_ch) * D ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hDen_pos)
        _ = 2 * a_sc * b * M_ch * D ^ c := by ring
    exact le_trans hle hT
  have hMch_le_T : M_ch ≤ T := by
    have h1 : M_ch ≤ T₀ := by
      dsimp only [T₀]
      have h2 : 1 ≤ 2 * a_sc * b * D ^ c :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha_pos) (Nat.one_le_pow _ _ (by omega))) hDc_pos
      calc M_ch = 1 * M_ch := by ring
        _ ≤ (2 * a_sc * b * D ^ c) * M_ch := Nat.mul_le_mul_right M_ch h2
        _ = 2 * a_sc * b * M_ch * D ^ c := by ring
    exact le_trans h1 hT
  have hwmin_pos : 1 ≤ w_min := by
    dsimp only [w_min]; rw [Nat.le_div_iff_mul_le hDc_pos]; omega
  have hwmin_le : w_min ≤ 2 * T / D ^ c := by
    dsimp only [w_min]; exact Nat.div_le_div_right (by omega)
  have hRT : R * a_sc ≤ T := by
    dsimp only [R, R', R_blk]
    calc (T / (a_sc * b * M_ch)) * M_ch * b * a_sc
        = (T / (a_sc * b * M_ch)) * (a_sc * b * M_ch) := by ring
      _ ≤ T := Nat.div_mul_le_self T _
  have hTR : T ≤ 2 * R * a_sc := by
    have hdiv := Nat.div_add_mod T (a_sc * b * M_ch)
    have hmod : T % (a_sc * b * M_ch) < a_sc * b * M_ch := Nat.mod_lt _ hDen_pos
    have h1 : a_sc * b * M_ch ≤ R_blk * (a_sc * b * M_ch) := Nat.le_mul_of_pos_left _ hRblk_pos
    have h2 : R_blk * (a_sc * b * M_ch) = R * a_sc := by dsimp only [R, R']; ring
    rw [mul_comm] at hdiv
    change R_blk * (a_sc * b * M_ch) + T % (a_sc * b * M_ch) = T at hdiv
    have h3 : T = R * a_sc + T % (a_sc * b * M_ch) := by rw [← h2]; exact hdiv.symm
    calc T = R * a_sc + T % (a_sc * b * M_ch) := h3
      _ ≤ R * a_sc + R * a_sc := by omega
      _ = 2 * R * a_sc := by ring
  have hsel_le_wmin : R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min := by
    have h1 : R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ T := by
      calc R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c
          = R_blk * ((ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c) := by ring
        _ ≤ R_blk * b := Nat.mul_le_mul_left R_blk hsel_b
        _ ≤ R_blk * M_ch * b * a_sc := by
            have h1 : 1 ≤ M_ch * a_sc := Nat.mul_pos hMch_pos ha_pos
            calc R_blk * b = R_blk * b * 1 := by ring
              _ ≤ R_blk * b * (M_ch * a_sc) := Nat.mul_le_mul_left _ h1
              _ = R_blk * M_ch * b * a_sc := by ring
        _ = R * a_sc := by dsimp only [R, R']
        _ ≤ T := hRT
    have h2 : R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ T / D ^ c :=
      (Nat.le_div_iff_mul_le hDc_pos).mpr h1
    exact le_trans h2 (Nat.div_le_div_right (by omega))
  have hA_plant : 2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en := by
    dsimp only [H_en]
    have h1 : 2 * (1000 * (g + 1) * D) ≤ a_sc := by
      have hF2 : F ≤ F ^ 3 := le_self_pow₀ hF_pos (by norm_num)
      have h2k : 2 * (1000 * (g + 1) * D) ≤ 10000 * (g + 1) * D := by
        calc 2 * (1000 * (g + 1) * D) = 2000 * ((g + 1) * D) := by ring
          _ ≤ 10000 * ((g + 1) * D) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 10000 * (g + 1) * D := by ring
      exact le_trans (le_trans h2k hF_ge_gD) hF2
    calc 2 * R * (1000 * (g + 1) * D * a_sc) = (2 * (1000 * (g + 1) * D)) * (R * a_sc) := by ring
      _ ≤ a_sc * (R * a_sc) := Nat.mul_le_mul_right _ h1
      _ = R * a_sc ^ 2 := by ring
  have hB_plant : M_ch * E_B_tot_cap ≤ P * H_en :=
    p7c_B_plant_bound hg hD_ge2 hF_ge_gD hF_ge_220 hP_pos hb_eq_FP hRblk_pos hMch_pos
  have hD1_bd : 280000000 * g + 140000000 ≤ D := by
    have hgp : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    have hD0_le : 1000000000 * (g + 1) + 1000000000 ≤ D := by
      have : 1000000000 * (g + 1) ≤ 1000000000 * (g + 1) ^ 2 := Nat.mul_le_mul_left _ hgp
      dsimp only [D₀] at hD; omega
    omega
  have hD2_bd : 3000000 * g + 10 ≤ D := by omega
  obtain ⟨hB_relay, hpad_frz_le⟩ :=
    p7c_relay_and_pad hg hD1_bd hD2_bd hF_pos hF_ge_Dpow (Nat.one_le_pow _ _ (by omega)) hb_eq_FP hT hRT hwmin_le
  have hpad_T : M_ch * (2 * K_exp * U + 4) * w_min ≤ T := le_trans hpad_frz_le (Nat.div_le_self _ _)
  have hFrz_bds := p7c_frz_bounds (W := W) hg hD_ge2 (by omega : 1 ≤ T) hRT hpad_T
  obtain ⟨hAct_max, h2wmin, hSlots, hGlob⟩ :=
    p7c_act_and_glob hg hℓ hD hRT hT_ge_Dc hMch_le_T hwmin_le hpad_frz_le
  exact ⟨hRblk_pos, hR'_pos, hR_pos, hwmin_pos, hTR, hRT, hwmin_le, hsel_le_wmin,
    hA_plant, hB_plant, hB_relay, hFrz_bds, hAct_max, h2wmin, hSlots, hGlob⟩

end SimpleOmega94.LocalConcStep7

theorem solution :
    let twoPt := Classical.choose SimpleOmega94.cauchy_cluster_fusion
    -- (7a) Concrete `hOfQ q = 8 * q^2` embedding + input network padding (`remV' = 0`) + energy bounds
    (∃ encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ SimpleOmega94.StrictPart (8 * q ^ 2),
      (∀ q : ℕ, (8 * q ^ 2) % 2 = 0) ∧
      (∀ q : ℕ, Nat.sqrt (8 * q ^ 2) ≤ 3 * q) ∧
      (∀ (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g),
        ∃ padTable :
            ∀ (K : Type) [Field K] (R myDeg myExtDeg : ℕ)
              (myBW : Fin numCols → Fin (100 * D) → ℕ),
              ((Fin myDeg → Bool) → K) →
              (Fin (myExtDeg + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
                ((myBW c' j + R - 1) / R) * R) → Bool) → K,
          ∀ (K : Type) [Field K] (R W T a_sc numHost nExt : ℕ),
            1 ≤ R → 1 ≤ W → 1 ≤ T → 1 ≤ a_sc →
            T ≤ 2 * R * a_sc → R * a_sc ≤ T → 10000 * (g + 1) * D ≤ a_sc →
            ∀ (adj : Fin numHost → Fin numHost → Bool),
              (∀ u v, adj u v = adj v u) →
              (∀ u, adj u u = false) →
              (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
              ∀ (col : Fin numHost → Fin numCols),
                (∀ u v, u ≠ v →
                  (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
                ∀ (numVerts numIntEdges : ℕ)
                  (deg : Fin numVerts → ℕ)
                  (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                  (hInt : ∀ e : Fin numIntEdges,
                    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                  (_hIntPos : ∀ e : Fin numIntEdges,
                    1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inl e).card)
                  (hExt : ∀ b : Fin nExt,
                    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                      wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                  (hostOf : Fin numVerts → Fin numHost)
                  (locIdx : Fin numVerts → Fin (100 * D))
                  (isAnchor : Fin numVerts → Bool)
                  (extDeg : Fin numVerts → ℕ)
                  (inBundleW : Fin numVerts → Fin numVerts → ℕ),
                  (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) →
                  (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) →
                  (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) →
                  (∀ v, isAnchor v = false → extDeg v = 0) →
                  (∀ u v, inBundleW u v = inBundleW v u) →
                  (∀ u, inBundleW u u = 0) →
                  (∀ u v, 0 < inBundleW u v →
                    hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) →
                  (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) →
                  (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) →
                  (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                    ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                      pv.1 = extDeg v +
                        (∑ u' ∈ Finset.univ.filter (fun u' =>
                          (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                          (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                          inBundleW v u') + j ∧
                      pu.1 = extDeg u +
                        (∑ v' ∈ Finset.univ.filter (fun v' =>
                          (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                          (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                          inBundleW u v') + j ∧
                      wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) →
                  (Finset.univ.image hostOf).card ≤ W / (D * T) →
                  (∀ h : Fin numHost,
                    (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D) →
                  (∀ h : Fin numHost,
                    (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T) →
                  (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T →
                  let inBundleW' : Fin numVerts → Fin numVerts → ℕ :=
                    fun u v => ((inBundleW u v + R - 1) / R) * R
                  let deg' : Fin numVerts → ℕ :=
                    fun v => extDeg v + ∑ u : Fin numVerts, inBundleW' v u
                  let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                    @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                      (Classical.propDecidable _)
                      (fun hex => some (Classical.choose hex)) (fun _ => none)
                  let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
                    @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
                      (Classical.propDecidable _)
                      (fun hex => some (Classical.choose hex)) (fun _ => none)
                  let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
                    match nbrOf (hostOf v) c' with
                    | none => 0
                    | some h' => match vertAt h' j with
                      | none => 0
                      | some u => inBundleW v u
                  let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
                  let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
                  let qSeam' (e : SeamIdx) : ℕ :=
                    ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
                      ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
                        inBundleW' v u / R
                  ∃ (numIntEdges' : ℕ)
                    (wire' : ∀ v : Fin numVerts, Fin (deg' v) → Fin numIntEdges' ⊕ Fin nExt)
                    (hInt' : ∀ e : Fin numIntEdges',
                      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inl e).card ≤ 2)
                    (hIntPos' : ∀ e : Fin numIntEdges',
                      1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inl e).card)
                    (hExt' : ∀ b : Fin nExt,
                      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg' v) =>
                        wire' vp.1 vp.2 = Sum.inr b).card ≤ 1)
                    (hDegEq : ∀ v : Fin numVerts,
                      deg' v = extDeg v + ∑ c' : Fin numCols, ∑ j : Fin (100 * D),
                        ((bwLoc v c' j + R - 1) / R) * R),
                    (∀ u v, inBundleW' u v = inBundleW' v u) ∧
                    (∀ u, inBundleW' u u = 0) ∧
                    (∀ u v, inBundleW' u v % R = 0) ∧
                    (∀ u v, 0 < inBundleW' u v →
                      hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                    (∀ v p b, wire' v p = Sum.inr b → isAnchor v = true) ∧
                    (∀ v (p : Fin (deg' v)), p.1 < extDeg v ↔ ∃ b, wire' v p = Sum.inr b) ∧
                    (∀ v (p : Fin (deg' v)) (q : Fin (deg v)) (b : Fin nExt),
                      p.1 = q.1 → p.1 < extDeg v →
                      (wire' v p = Sum.inr b ↔ wire v q = Sum.inr b)) ∧
                    (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW' v u →
                      ∃ (e : Fin numIntEdges') (pv : Fin (deg' v)) (pu : Fin (deg' u)),
                        pv.1 = extDeg v +
                          (∑ u' ∈ Finset.univ.filter (fun u' =>
                            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                            inBundleW' v u') + j ∧
                        pu.1 = extDeg u +
                          (∑ v' ∈ Finset.univ.filter (fun v' =>
                            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                            inBundleW' u v') + j ∧
                        wire' v pv = Sum.inl e ∧ wire' u pu = Sum.inl e) ∧
                    (∀ v : Fin numVerts,
                      qV' v ≤ deg v / R + 100 * (g + 1) * D ∧
                      qV' v ≤ 201 * D * a_sc ∧
                      8 * (qV' v) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2)) ∧
                    (∀ e : SeamIdx,
                      qSeam' e ≤ 201 * D * a_sc ∧
                      8 * (qSeam' e) ^ 2 < 2 * (400000 * D ^ 2 * a_sc ^ 2) ∧
                      8 * R * (qSeam' e) ^ 2 ≤ 650000 * D ^ 2 * (R * a_sc ^ 2)) ∧
                    (∀ (h : Fin numHost),
                      (∀ v : Fin numVerts, hostOf v ≠ h) →
                      ∀ e : SeamIdx, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0) ∧
                    (∀ (h : Fin numHost),
                      (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), 3 * qV' v) +
                      (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h ∨ e.1.2 = h),
                        3 * qSeam' e) ≤ 1000 * (g + 1) * D * a_sc) ∧
                    (T * (∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2) ≤ 65 * W * (R * a_sc ^ 2)) ∧
                    (∑ e : SeamIdx, R * qSeam' e ≤ 11 * W) ∧
                    (∀ (tables : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K) (x : Fin nExt → Bool),
                      let 𝒩 : SimpleOmega94.TensorNet K nExt :=
                        { numVerts := numVerts, numIntEdges := numIntEdges, deg := deg,
                          wire := wire, int_deg_le_two := hInt, ext_deg_le_one := hExt,
                          table := tables }
                      let 𝒩' : SimpleOmega94.TensorNet K nExt :=
                        { numVerts := numVerts, numIntEdges := numIntEdges', deg := deg',
                          wire := wire', int_deg_le_two := hInt', ext_deg_le_one := hExt',
                          table := fun v bits =>
                            padTable K R (deg v) (extDeg v) (bwLoc v) (tables v)
                              (fun p => bits ⟨p.1, (hDegEq v).symm ▸ p.2⟩) }
                      𝒩'.eval x = 𝒩.eval x))) ∧
    -- (7b) Unified Sphere-`B` seam elimination (`step3.3d` + `step6.3`) & single-step potential inequalities
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeB) (_ho : o_c ∈ activeB) (_hne : e_seam ≠ o_c)
        (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ),
        E_B e_seam = 0 →
        (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
        let E_tot := ∑ u ∈ activeB, E_B u
        let BOut :=
          (Σ k : Fin S, (Fin (k.1 + 1) → Fin S) × (Fin (k.1 + 1) → Fin (E_tot + m_B + 1))) ⊕
          (Fin S × Fin (E_tot + 3 * m_B + 1))
        ∃ (bValid : BOut → Bool)
          (bTarget : BOut → Fin S)
          (bCleared : BOut → Finset (Fin S))
          (bNewE : BOut → ℕ)
          (bEval : ∀ br : BOut,
            SimpleOmega94.StrictPartPow (2 * R') m_B →
            (∀ u : Fin S, SimpleOmega94.StrictPartPow (2 * R') (E_B u)) →
            SimpleOmega94.StrictPartPow (2 * R') (bNewE br) → K),
          (∀ br w_B I₁ I₂ F_out,
            (∀ u, (u = bTarget br ∨ u ∈ bCleared br) → I₁ u = I₂ u) →
            bEval br w_B I₁ F_out = bEval br w_B I₂ F_out) ∧
          (∀ br : BOut, bValid br = true →
            let E''_B : Fin S → ℕ := fun w =>
              if w = bTarget br then bNewE br
              else if w ∈ bCleared br then 0
              else E_B w
            bTarget br ∈ activeB.erase e_seam ∧
            e_seam ∈ bCleared br ∧
            bTarget br ∉ bCleared br ∧
            E''_B e_seam = 0 ∧
            (∀ u : Fin S, u ∉ activeB → E''_B u = 0) ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E''_B u) ≤
                E_B o_c + c_w * (∑ u ∈ activeB.erase o_c, E_B u) + c_w * m_B)) ∧
          ∀ (I_B : ∀ u : Fin S, SimpleOmega94.StrictPartPow (2 * R') (E_B u))
            (w_B : SimpleOmega94.StrictPartPow (2 * R') m_B),
            (∀ (u : Fin S) (r : Fin R'),
              (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∀ r : Fin R',
              (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∑ F_B : SimpleOmega94.StrictPartPow (2 * R') E'_B,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
                    (SimpleOmega94.cauchyVerts
                      (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))
              else 0) =
            ∑ br : BOut,
              if bValid br = true then
                ∑ F_out : SimpleOmega94.StrictPartPow (2 * R') (bNewE br),
                  if ∀ r : Fin R',
                      (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    bEval br w_B I_B F_out *
                    (∏ sp' : Fin (2 * R'),
                      SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
                        (SimpleOmega94.cauchyVerts
                          (m := fun w =>
                            if w = bTarget br then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                            else if w ∈ bCleared br then 0
                            else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                          (fun w =>
                            if ht : w = bTarget br then ⟨F_out.1 sp', by simp [ht]⟩
                            else if hc : w ∈ bCleared br then ⟨∅, by rw [if_neg ht, if_pos hc]; simp⟩
                            else ⟨(I_B w).1 sp', by simp [ht, hc]⟩)))
                  else 0
              else 0) ∧
     (∀ (P H_en g s_cnt m_A m_B E_A_u E_B_u E'_A E'_B : ℕ),
        1 ≤ P → 1 ≤ g → s_cnt ≤ g →
        let L_cut : ℕ := P * (m_A + H_en) + m_B + 1
        ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (-1) →
          P * E'_A + E'_B ≤ P * (E_A_u + m_A) + E_B_u + m_B) ∧
        ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (s_cnt * (L_cut - 1) : ℤ) →
          P * E'_A + E'_B ≤ P * E_A_u + E_B_u + (1 + 5 * g) * (P * (m_A + H_en) + m_B)) ∧
        (E_B_u = 0 →
          (P * E'_A + E'_B : ℤ) ≤ (P * (E_A_u + m_A) + E_B_u + m_B : ℤ) + 2 * (-(L_cut : ℤ)) →
          E'_A + m_A + 2 * H_en ≤ E_A_u)) ∧
     (∀ (H_en g s_cnt j E_A_u E'_A : ℕ),
        1 ≤ g → s_cnt ≤ g →
        let L_A : ℕ := j + H_en + 1
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (-1) → E'_A ≤ E_A_u + j) ∧
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (s_cnt * (L_A - 1) : ℤ) →
          E'_A ≤ E_A_u + (1 + 5 * g) * (j + H_en)) ∧
        ((E'_A : ℤ) ≤ (E_A_u + j : ℤ) + 2 * (-(L_A : ℤ)) → E'_A + j + 2 * H_en ≤ E_A_u)) ∧
     (∀ (P g s_cnt E_max m_A m_B E_A_e E'_A E'_B : ℕ),
        1 ≤ P → s_cnt ≤ g → E_A_e ≤ E_max →
        let L_exp_A : ℕ := E_max + m_A + 1
        let L_exp_AB : ℕ := P * (E_max + m_A + 1) + m_B + 1
        (¬ ((E'_A : ℤ) ≤ (E_A_e + m_A : ℤ) + 2 * (-(L_exp_A : ℤ)))) ∧
        ((E'_A : ℤ) ≤ (0 + m_A : ℤ) + 2 * (s_cnt * (L_exp_A - 1) : ℤ) →
          E'_A ≤ (2 * g + 1) * (E_max + m_A)) ∧
        (¬ ((P * E'_A + E'_B : ℤ) ≤ (P * (E_A_e + m_A) + 0 + m_B : ℤ) + 2 * (-(L_exp_AB : ℤ)))) ∧
        ((P * E'_A + E'_B : ℤ) ≤ (P * (0 + m_A) + 0 + m_B : ℤ) + 2 * (s_cnt * (L_exp_AB - 1) : ℤ) →
          P * E'_A + E'_B ≤ (2 * g + 1) * (P * (E_max + m_A + 1) + m_B)))) ∧
    -- (7c) Complete parameter selection & Lemma 7.5(1)-(2) numerical bound package
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ), 1 ≤ g → 1 ≤ ℓ_ar →
      let c : ℕ := 2 * ℓ_ar + 25
      ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let M_ch : ℕ := D ^ (2 * ℓ_ar + 10)
          let U : ℕ := D ^ 4
          let s_cell : ℕ := 1 + 100 * D + g
          let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
          ∃ (e_F : ℕ),
            let F : ℕ := p ^ e_F
            let a_sc : ℕ := F ^ 3
            let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
            let ν : ℕ := s_cell * M_gen
            1 ≤ e_F ∧
            max (D ^ (1000 * (ℓ_ar + 1))) (10000 * (g + 1) * D) ≤ F ∧
            1 < ν ∧
            ∀ (b₀ : ℕ), 1 ≤ b₀ →
              ∃ (e_b : ℕ),
                let b : ℕ := p ^ e_b
                let e_P : ℕ := e_b - e_F
                let P : ℕ := p ^ e_P
                let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / SimpleOmega94.lambdaConst) ^ 2)
                let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
                e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ 1 ≤ T₀ ∧
                (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
                ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                  let R_blk : ℕ := T / (a_sc * b * M_ch)
                  let R' : ℕ := R_blk * M_ch
                  let R : ℕ := R' * b
                  let H_en : ℕ := R * a_sc ^ 2
                  let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                  let E_B_tot_cap : ℕ :=
                    Nat.ceil (2 * (R_blk : ℝ) *
                      (2 * ((b : ℝ) * (2 * Real.log 2) / SimpleOmega94.lambdaConst) ^ 2) *
                      (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                        ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                  1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                  T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                  w_min ≤ 2 * T / D ^ c ∧
                  R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                  2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                  M_ch * E_B_tot_cap ≤ P * H_en ∧
                  (∀ E_B : ℕ, E_B ≤ P * (2 * g + 1) * 700000 * D ^ 2 * H_en →
                    3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                  (∀ (nFrz : ℕ) (E_frz ext_frz : Fin nFrz → ℕ)
                      (w_frz : Fin nFrz → ℕ),
                    nFrz ≤ 2 * (W / (D * T)) →
                    (∀ a, E_frz a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en) →
                    T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                    (∀ a, ext_frz a ≤ 100 * D * T) →
                    (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                    (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                      M_ch * (2 * K_exp * U + 4) * w_min) →
                    nFrz ≤ C * W / (D * T) ∧
                    (∀ a, w_frz a ≤ C * D * T) ∧
                    (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                    (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                  (∀ (E_cell : ℕ),
                    E_cell ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
                    2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                      K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                      g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                      (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                  (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                  (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                  (∀ (sumFrzAr sumSeamR : ℕ),
                    sumFrzAr ≤ C * W →
                    sumSeamR ≤ 11 * W →
                    (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                      (sumFrzAr + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch) +
                    (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                    (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                      C * W * (1 + Nat.log 2 D) ^ 2)) := by
  refine ⟨⟨SimpleOmega94.LocalConcStep7.encOfQ, SimpleOmega94.LocalConcStep7.encOfQ_even,
    SimpleOmega94.LocalConcStep7.encOfQ_sqrt, SimpleOmega94.LocalConcStep7.part7a_pad⟩,
    ⟨SimpleOmega94.LocalConcStep7.part7b_seam_elim_B, ?_, ?_, ?_⟩,
    SimpleOmega94.LocalConcStep7.part7c_params_and_bounds⟩
  · intro P H_en g s_cnt m_A m_B E_A_u E_B_u E'_A E'_B hP hg hs L_cut
    refine ⟨fun h => by zify; linarith, fun h => by
        have h1 : ((s_cnt : ℤ) * ((L_cut - 1 : ℕ) : ℤ)) ≤ (g : ℤ) * ((P * (m_A + H_en) + m_B : ℕ) : ℤ) := by
          have : s_cnt * (L_cut - 1) ≤ g * (P * (m_A + H_en) + m_B) :=
            Nat.mul_le_mul hs (by dsimp only [L_cut]; omega)
          exact_mod_cast this
        have hL : ((L_cut - 1 : ℕ) : ℤ) = (L_cut : ℤ) - 1 := by dsimp only [L_cut]; omega
        rw [hL] at h1; push_cast at h1
        zify at h ⊢; nlinarith,
      fun h0 h => by
        have h1 : (P : ℤ) * (E'_A + m_A + 2 * H_en : ℤ) ≤ (P : ℤ) * (E_A_u : ℤ) := by
          dsimp only [L_cut] at h; subst h0; push_cast at h ⊢; nlinarith
        have h2 : P * (E'_A + m_A + 2 * H_en) ≤ P * E_A_u := by exact_mod_cast h1
        exact Nat.le_of_mul_le_mul_left h2 (by omega)⟩
  · intro H_en g s_cnt j E_A_u E'_A hg hs L_A
    refine ⟨fun h => by omega, fun h => by
        have h1 : s_cnt * (L_A - 1) ≤ g * (j + H_en) := Nat.mul_le_mul hs (by dsimp only [L_A]; omega)
        have h1z : ((s_cnt : ℤ) * ((L_A - 1 : ℕ) : ℤ)) ≤ (g : ℤ) * ((j + H_en : ℕ) : ℤ) := by exact_mod_cast h1
        have hL : ((L_A - 1 : ℕ) : ℤ) = (L_A : ℤ) - 1 := by dsimp only [L_A]; omega
        rw [hL] at h1z; push_cast at h1z
        zify at h ⊢; nlinarith,
      fun h => by dsimp only [L_A] at h; omega⟩
  · intro P g s_cnt E_max m_A m_B E_A_e E'_A E'_B hP hs hle L_exp_A L_exp_AB
    refine ⟨fun h => by dsimp only [L_exp_A] at h; omega, fun h => by
        have h1 : s_cnt * (L_exp_A - 1) ≤ g * (E_max + m_A) := Nat.mul_le_mul hs (by dsimp only [L_exp_A]; omega)
        have h1z : ((s_cnt : ℤ) * ((L_exp_A - 1 : ℕ) : ℤ)) ≤ (g : ℤ) * ((E_max + m_A : ℕ) : ℤ) := by exact_mod_cast h1
        have hL : ((L_exp_A - 1 : ℕ) : ℤ) = (L_exp_A : ℤ) - 1 := by dsimp only [L_exp_A]; omega
        rw [hL] at h1z; push_cast at h1z
        zify at h ⊢; nlinarith,
      fun h => by
        dsimp only [L_exp_AB] at h
        have : (P : ℤ) * (E_A_e : ℤ) ≤ (P : ℤ) * (E_max : ℤ) := by exact_mod_cast (Nat.mul_le_mul_left P hle)
        push_cast at h; nlinarith,
      fun h => by
        have h1 : s_cnt * (L_exp_AB - 1) ≤ g * (P * (E_max + m_A + 1) + m_B) :=
          Nat.mul_le_mul hs (by dsimp only [L_exp_AB]; omega)
        have h1z : ((s_cnt : ℤ) * ((L_exp_AB - 1 : ℕ) : ℤ)) ≤ (g : ℤ) * ((P * (E_max + m_A + 1) + m_B : ℕ) : ℤ) := by
          exact_mod_cast h1
        have hL : ((L_exp_AB - 1 : ℕ) : ℤ) = (L_exp_AB : ℤ) - 1 := by dsimp only [L_exp_AB]; omega
        rw [hL] at h1z; push_cast at h1z
        zify at h ⊢; nlinarith⟩
