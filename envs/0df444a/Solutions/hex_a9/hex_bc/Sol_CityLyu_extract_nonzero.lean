-- Prove2me | solution 1 for CityLyu.extract_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:24.001612+00:00
-- url     : https://prove2.me/submissions/9893d7cb-96ef-4b66-8671-b9fcafa618c1

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem mem_box {m : ℕ} {b : ℤ} {y : Fin m → ℤ} : y ∈ CityLyu.box m b ↔ InBox b y := by
  simp only [CityLyu.box, Fintype.mem_piFinset, Finset.mem_Icc, InBox, abs_le]

theorem card_box (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : ((CityLyu.box m b).card : ℚ) = (2 * (b : ℚ) + 1) ^ m := by
  simp only [CityLyu.box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h : ((b + 1 - -b).toNat : ℤ) = 2 * b + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have h2 : (((b + 1 - -b).toNat : ℕ) : ℚ) = 2 * (b : ℚ) + 1 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢
    simpa using this
  push_cast
  rw [h2]

theorem card_box_pos (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : (0 : ℚ) < ((CityLyu.box m b).card : ℚ) := by
  rw [card_box m b hb]
  have : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  positivity

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

section nz
variable {n m k q : ℕ}

theorem mem_keys' {d : ℕ} {S : Fin m → Fin k → ℤ} :
    S ∈ keys m k d ↔ ∀ i j, S i j ∈ Finset.Icc (-(d : ℤ)) d := by
  simp only [keys, Fintype.mem_piFinset]

theorem mem_box' {d : ℕ} {s : Fin m → ℤ} :
    s ∈ CityLyu.box m d ↔ ∀ i, s i ∈ Finset.Icc (-(d : ℤ)) d := by
  simp only [CityLyu.box, Fintype.mem_piFinset]

theorem card_box_nat (m d : ℕ) : (CityLyu.box m (d : ℤ)).card = (2 * d + 1) ^ m := by
  simp only [CityLyu.box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- A short vector with no second preimage. -/
def Iso (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (s : Fin m → ℤ) : Prop :=
  ∀ s' ∈ CityLyu.box m d, A.mulVec (red q s') = A.mulVec (red q s) → s' = s

open Classical in
theorem iso_card [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) : ((CityLyu.box m d).filter (Iso A d)).card ≤ q ^ n := by
  have h := Finset.card_le_card_of_injOn (s := (CityLyu.box m d).filter (Iso A d))
      (t := (Finset.univ : Finset (Fin n → ZMod q)))
      (fun s => A.mulVec (red q s)) (fun _ _ => Finset.mem_univ _)
      (by
        intro s hs s' hs' heq
        have hs := Finset.mem_coe.mp hs
        have hs' := Finset.mem_coe.mp hs'
        rw [Finset.mem_filter] at hs hs'
        exact (hs'.2 s hs.1 heq))
  simpa [Finset.card_univ, ZMod.card] using h

/-- Replace column `j` of `S` by `s`. -/
def repl (S : Fin m → Fin k → ℤ) (j : Fin k) (s : Fin m → ℤ) : Fin m → Fin k → ℤ :=
  fun i j' => if j' = j then s i else S i j'

theorem repl_mem {d : ℕ} {S : Fin m → Fin k → ℤ} (hS : S ∈ keys m k d) (j : Fin k)
    {s : Fin m → ℤ} (hs : s ∈ CityLyu.box m d) : repl S j s ∈ keys m k d := by
  rw [mem_keys'] at hS ⊢
  rw [mem_box'] at hs
  intro i j'
  unfold repl
  split_ifs
  · exact hs i
  · exact hS i j'

theorem pk_eq_of_cols (A : Matrix (Fin n) (Fin m) (ZMod q)) (S S' : Fin m → Fin k → ℤ)
    (h : ∀ j, A.mulVec (red q (fun i => S i j)) = A.mulVec (red q (fun i => S' i j))) :
    pk A (Matrix.of S) = pk A (Matrix.of S') := by
  ext a j
  have := congrFun (h j) a
  simpa [pk, Matrix.mul_apply, Matrix.mulVec, dotProduct, red] using this

/-- Two integer matrices that agree off column `j` and have the same product with a vector `c`,
`c j ≠ 0`, are equal. -/
theorem eq_of_mulVec_eq (S S' : Fin m → Fin k → ℤ) (j : Fin k) (c : Fin k → ℤ) (hc : c j ≠ 0)
    (hoff : ∀ i j', j' ≠ j → S i j' = S' i j')
    (h : (Matrix.of S).mulVec c = (Matrix.of S').mulVec c) : S = S' := by
  funext i j'
  by_cases hj : j' = j
  · subst hj
    have h1 := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    have h2 : ∑ x, (S i x - S' i x) * c x = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
    rw [Finset.sum_eq_single j'] at h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact sub_eq_zero.mp h3
      · exact absurd h3 hc
    · intro b _ hb
      rw [hoff i b hb, sub_self, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · exact hoff i j' hj

open Classical in
/-- A second preimage of `s` in the box when one exists, `s` itself otherwise. -/
noncomputable def other (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (s : Fin m → ℤ) :
    Fin m → ℤ :=
  if h : ∃ s', s' ∈ CityLyu.box m d ∧ A.mulVec (red q s') = A.mulVec (red q s) ∧ s' ≠ s
    then Classical.choose h else s

theorem other_img (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (s : Fin m → ℤ) :
    A.mulVec (red q (other A d s)) = A.mulVec (red q s) := by
  unfold other
  split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

theorem other_mem (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) {s : Fin m → ℤ}
    (hs : s ∈ CityLyu.box m d) : other A d s ∈ CityLyu.box m d := by
  unfold other
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hs

theorem other_ne (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) {s : Fin m → ℤ}
    (hs : ¬ Iso A d s) : other A d s ≠ s := by
  have h : ∃ s', s' ∈ CityLyu.box m d ∧ A.mulVec (red q s') = A.mulVec (red q s) ∧ s' ≠ s := by
    by_contra hcon
    apply hs
    intro s' h1 h2
    by_contra h3
    exact hcon ⟨s', h1, h2, h3⟩
  unfold other
  rw [dif_pos h]
  exact (Classical.choose_spec h).2.2

/-- Swap column `j` for another preimage. -/
noncomputable def swap (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k)
    (S : Fin m → Fin k → ℤ) : Fin m → Fin k → ℤ :=
  repl S j (other A d (fun i => S i j))

theorem swap_pk (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k)
    (S : Fin m → Fin k → ℤ) : pk A (Matrix.of (swap A d j S)) = pk A (Matrix.of S) := by
  apply pk_eq_of_cols
  intro j'
  unfold swap repl
  by_cases hj : j' = j
  · subst hj
    simp only [if_true]
    exact other_img A d _
  · simp only [if_neg hj]

theorem swap_mem (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k)
    {S : Fin m → Fin k → ℤ} (hS : S ∈ keys m k d) : swap A d j S ∈ keys m k d := by
  apply repl_mem hS
  apply other_mem
  rw [mem_box']
  intro i
  exact (mem_keys'.mp hS) i j

theorem swap_off (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k)
    (S : Fin m → Fin k → ℤ) (i : Fin m) (j' : Fin k) (hj : j' ≠ j) :
    swap A d j S i j' = S i j' := by
  unfold swap repl
  rw [if_neg hj]

theorem swap_ne (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k)
    (S : Fin m → Fin k → ℤ) (h : ¬ Iso A d (fun i => S i j)) : swap A d j S ≠ S := by
  intro heq
  apply other_ne A d h
  funext i
  have := congrFun (congrFun heq i) j
  unfold swap repl at this
  simpa using this

open Classical in
/-- The map on keys: swap the column chosen from the public key `T`. -/
noncomputable def phi (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ)
    (E : Matrix (Fin n) (Fin k) (ZMod q) → (Fin m → ℤ) × (Fin k → ℤ))
    (T : Matrix (Fin n) (Fin k) (ZMod q)) (S : Fin m → Fin k → ℤ) : Fin m → Fin k → ℤ :=
  if h : ∃ j, (E T).2 j ≠ 0 then swap A d (Classical.choose h) S else S

end nz

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

section cnt
variable {n m k q : ℕ}

open Classical in
/-- Keys with isolated column `j`, times the box, inject into isolated vectors times keys. -/
theorem iso_col_card [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ) (j : Fin k) :
    ((keys m k d).filter (fun S => Iso A d (fun i => S i j))).card * (2 * d + 1) ^ m
      ≤ q ^ n * (keys m k d).card := by
  have h := Finset.card_le_card_of_injOn
    (s := ((keys m k d).filter (fun S => Iso A d (fun i => S i j))) ×ˢ CityLyu.box m d)
    (t := ((CityLyu.box m d).filter (Iso A d)) ×ˢ keys m k d)
    (fun Ss => ((fun i => Ss.1 i j), repl Ss.1 j Ss.2))
    (by
      intro Ss hSs
      have hSs := Finset.mem_coe.mp hSs
      rw [Finset.mem_product, Finset.mem_filter] at hSs
      apply Finset.mem_coe.mpr
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨?_, hSs.1.2⟩, repl_mem hSs.1.1 j hSs.2⟩
      rw [mem_box']
      intro i
      exact (mem_keys'.mp hSs.1.1) i j)
    (by
      rintro ⟨S, s⟩ _ ⟨S', s'⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hs : s = s' := by
        funext i
        have := congrFun (congrFun h2 i) j
        simpa [repl] using this
      have hS : S = S' := by
        funext i j'
        by_cases hj : j' = j
        · subst hj; exact congrFun h1 i
        · have := congrFun (congrFun h2 i) j'
          simpa [repl, hj] using this
      rw [hs, hS])
  rw [Finset.card_product, Finset.card_product, card_box_nat] at h
  exact h.trans (Nat.mul_le_mul_right _ (iso_card A d))

theorem fail_count [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (d : ℕ)
    (E : Matrix (Fin n) (Fin k) (ZMod q) → (Fin m → ℤ) × (Fin k → ℤ))
    (P : (Fin m → Fin k → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ S, P S ↔ ((E (pk A (Matrix.of S))).2 ≠ 0 ∧
      (E (pk A (Matrix.of S))).1 = (Matrix.of S).mulVec (E (pk A (Matrix.of S))).2)) :
    2 * ((keys m k d).filter P).card * (2 * d + 1) ^ m
      ≤ (keys m k d).card * (2 * d + 1) ^ m + k * (q ^ n * (keys m k d).card) := by
  classical
  -- keys with some isolated column
  have hU : ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card * (2 * d + 1) ^ m
      ≤ k * (q ^ n * (keys m k d).card) := by
    have hsub : (keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))
        ⊆ (Finset.univ : Finset (Fin k)).biUnion
          (fun j => (keys m k d).filter (fun S => Iso A d (fun i => S i j))) := by
      intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨hK, j, hj⟩ := hS
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hK, hj⟩⟩
    calc ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card * (2 * d + 1) ^ m
        ≤ (∑ j : Fin k, ((keys m k d).filter (fun S => Iso A d (fun i => S i j))).card)
            * (2 * d + 1) ^ m :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ j : Fin k, ((keys m k d).filter (fun S => Iso A d (fun i => S i j))).card
            * (2 * d + 1) ^ m := by rw [Finset.sum_mul]
      _ ≤ ∑ _j : Fin k, q ^ n * (keys m k d).card :=
          Finset.sum_le_sum (fun j _ => iso_col_card A d j)
      _ = k * (q ^ n * (keys m k d).card) := by simp
  -- the injection from failing keys with no isolated column into non-failing keys
  have hGN : (((keys m k d).filter P).filter (fun S => ¬ ∃ j, Iso A d (fun i => S i j))).card
      ≤ ((keys m k d).filter (fun S => ¬ P S)).card := by
    have key : ∀ S ∈ ((keys m k d).filter P).filter (fun S => ¬ ∃ j, Iso A d (fun i => S i j)),
        ∃ j, (E (pk A (Matrix.of S))).2 j ≠ 0 ∧
          phi A d E (pk A (Matrix.of S)) S = swap A d j S ∧
          (∀ S', pk A (Matrix.of S') = pk A (Matrix.of S) →
            phi A d E (pk A (Matrix.of S')) S' = swap A d j S') ∧
          swap A d j S ≠ S := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      obtain ⟨⟨_, hPS⟩, hiso⟩ := hS
      have hne := ((hP S).mp hPS).1
      have hex : ∃ j, (E (pk A (Matrix.of S))).2 j ≠ 0 := by
        by_contra hcon
        apply hne
        funext j
        by_contra hj
        exact hcon ⟨j, hj⟩
      refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_, ?_, ?_⟩
      · unfold phi; rw [dif_pos hex]
      · intro S' hS'
        rw [hS']; unfold phi; rw [dif_pos hex]
      · apply swap_ne
        intro h
        exact hiso ⟨_, h⟩
    apply Finset.card_le_card_of_injOn (fun S => phi A d E (pk A (Matrix.of S)) S)
    · intro S hS
      have hS := Finset.mem_coe.mp hS
      obtain ⟨j, hj, hphi, -, hne⟩ := key S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      obtain ⟨⟨hK, hPS⟩, -⟩ := hS
      apply Finset.mem_coe.mpr
      rw [Finset.mem_filter]
      simp only
      rw [hphi]
      refine ⟨swap_mem A d j hK, ?_⟩
      intro hP'
      have h1 := ((hP _).mp hP').2
      rw [swap_pk] at h1
      have h2 := ((hP S).mp hPS).2
      apply hne
      exact eq_of_mulVec_eq _ _ j _ hj (swap_off A d j S) (h1.symm.trans h2)
    · intro S1 hS1 S2 hS2 heq
      have hS1 := Finset.mem_coe.mp hS1
      have hS2 := Finset.mem_coe.mp hS2
      obtain ⟨j, hj, hphi1, hall, -⟩ := key S1 hS1
      obtain ⟨j2, -, hphi2, -, -⟩ := key S2 hS2
      simp only at heq
      have hpk : pk A (Matrix.of S2) = pk A (Matrix.of S1) := by
        rw [← swap_pk A d j2 S2, ← hphi2, ← heq, hphi1, swap_pk]
      have hphi2' := hall S2 hpk
      rw [hphi1, hphi2'] at heq
      rw [Finset.mem_filter, Finset.mem_filter] at hS1 hS2
      have h1 := ((hP S1).mp hS1.1.2).2
      have h2 := ((hP S2).mp hS2.1.2).2
      rw [hpk] at h2
      apply eq_of_mulVec_eq S1 S2 j _ hj _ (h1.symm.trans h2)
      intro i j' hj'
      have := congrFun (congrFun heq i) j'
      rw [swap_off A d j S1 i j' hj', swap_off A d j S2 i j' hj'] at this
      exact this
  have hF := Finset.card_filter_add_card_filter_not (s := (keys m k d).filter P)
    (fun S => ∃ j, Iso A d (fun i => S i j))
  have hFU : (((keys m k d).filter P).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card
      ≤ ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card := by
    apply Finset.card_le_card
    intro S hS
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
  have hK := Finset.card_filter_add_card_filter_not (s := keys m k d) P
  have h2 : 2 * ((keys m k d).filter P).card
      ≤ (keys m k d).card + ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card := by
    omega
  calc 2 * ((keys m k d).filter P).card * (2 * d + 1) ^ m
      ≤ ((keys m k d).card + ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card)
          * (2 * d + 1) ^ m := Nat.mul_le_mul_right _ h2
    _ = (keys m k d).card * (2 * d + 1) ^ m
          + ((keys m k d).filter (fun S => ∃ j, Iso A d (fun i => S i j))).card * (2 * d + 1) ^ m := by
        rw [Nat.add_mul]
    _ ≤ _ := Nat.add_le_add_left hU _

theorem card_keys_pos (m k d : ℕ) : 0 < (keys m k d).card := by
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  rw [mem_keys']
  intro i j
  simp

end cnt

end CityLyuSol

open Finset

theorem solution {n m k q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q))
    (d : ℕ) (E : Matrix (Fin n) (Fin k) (ZMod q) → (Fin m → ℤ) × (Fin k → ℤ)) :
    CityLyu.prob (CityLyu.keys m k d)
        (fun S => (E (CityLyu.pk A (Matrix.of S))).2 ≠ 0 ∧
          (E (CityLyu.pk A (Matrix.of S))).1
            = (Matrix.of S).mulVec (E (CityLyu.pk A (Matrix.of S))).2)
      ≤ 1 / 2 + (k : ℚ) * (q : ℚ) ^ n / (2 * (2 * (d : ℚ) + 1) ^ m) := by
  have hc := CityLyuSol.fail_count A d E
    (fun S => (E (CityLyu.pk A (Matrix.of S))).2 ≠ 0 ∧
          (E (CityLyu.pk A (Matrix.of S))).1
            = (Matrix.of S).mulVec (E (CityLyu.pk A (Matrix.of S))).2) (fun _ => Iff.rfl)
  unfold CityLyu.prob
  have hK : (0 : ℚ) < ((CityLyu.keys m k d).card : ℚ) := by
    exact_mod_cast CityLyuSol.card_keys_pos m k d
  have hD : (0 : ℚ) < (2 * (d : ℚ) + 1) ^ m := by positivity
  have hc' : (2 : ℚ) * (((CityLyu.keys m k d).filter (fun S => (E (CityLyu.pk A (Matrix.of S))).2 ≠ 0 ∧
          (E (CityLyu.pk A (Matrix.of S))).1
            = (Matrix.of S).mulVec (E (CityLyu.pk A (Matrix.of S))).2)).card : ℚ)
        * (2 * (d : ℚ) + 1) ^ m
      ≤ ((CityLyu.keys m k d).card : ℚ) * (2 * (d : ℚ) + 1) ^ m
        + (k : ℚ) * ((q : ℚ) ^ n * ((CityLyu.keys m k d).card : ℚ)) := by
    exact_mod_cast hc
  rw [div_le_iff₀ hK]
  have e : (1 / 2 + (k : ℚ) * (q : ℚ) ^ n / (2 * (2 * (d : ℚ) + 1) ^ m)) * ((CityLyu.keys m k d).card : ℚ)
      = (((CityLyu.keys m k d).card : ℚ) * (2 * (d : ℚ) + 1) ^ m
        + (k : ℚ) * ((q : ℚ) ^ n * ((CityLyu.keys m k d).card : ℚ))) / (2 * (2 * (d : ℚ) + 1) ^ m) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith
