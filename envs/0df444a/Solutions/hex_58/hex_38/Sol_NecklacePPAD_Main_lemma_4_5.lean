-- Prove2me | solution 1 for NecklacePPAD.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:22:58.498729+00:00
-- url     : https://prove2.me/submissions/59047d2b-91a0-4d84-9110-e172a7ec720b

import Theorems.hex_85.hex_6b.Thm_NecklacePPAD_Main_lemma_4_2
import Theorems.hex_4b.hex_52.Thm_NecklacePPAD_Main_lemma_4_3
import Definitions.hex_1e.hex_42.Def_NecklacePPAD_Main_Reading

open NecklacePPAD.Main NecklacePPAD.Main.Blocks LpBallVI.Affine

set_option autoImplicit false

private theorem cut_condition {a : Necklace} {l : Fin a.N → Bool} {q : ℕ} (hq : q + 1 < a.N) :
    q ∈ a.cuts l ↔ a.lab l q ≠ a.lab l (q + 1) := by
  have hr : q < a.N - 1 := by omega
  simp [Necklace.cuts, hr]

private theorem equal_labels (a : Necklace) (l : Fin a.N → Bool)
    (p q : ℕ) (hpq : p ≤ q) (hq : q < a.N)
    (h : ∀ k, p ≤ k → k < q → k ∉ a.cuts l) :
    a.lab l p = a.lab l q := by
  induction q, hpq using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hl : a.lab l p = a.lab l n :=
      ih (by omega) (fun k hk hkn => h k hk (by omega))
    have hr : a.lab l n = a.lab l (n + 1) :=
      not_ne_iff.mp (fun hne => h n hn (by omega) ((cut_condition hq).2 hne))
    exact hl.trans hr

private theorem home_positions (a : Necklace) (B : Blocks a.n) (c : Fin a.n)
    (l : Fin a.N → Bool) (u : ℕ) (hu : u ∈ a.cuts l ∧ B.Inside c u)
    (huniq : ∀ q, q ∈ a.cuts l ∧ B.Inside c q → q = u)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ homeCount a B c) :
    B.InBlock c (home a B c i) ∧ B.InBlock c (home a B c (i + 1)) ∧
      (jCut a B l c < i → u < home a B c i) ∧
      (i < jCut a B l c → home a B c (i + 1) ≤ u) := by
  classical
  let xs := homeList a B c
  let H := (Finset.range a.N).filter (fun p => IsHome a B c p)
  let J := (Finset.univ : Finset (Fin xs.length)).filter (fun j => xs.get j ≤ u)
  have hset : xs.toFinset = H := by
    ext p
    simp [xs, H, homeList]
  have hnd : xs.Nodup := (List.nodup_range (n := a.N)).filter _
  have hsize : xs.length = homeCount a B c := by
    change xs.length = H.card
    rw [← hset, List.toFinset_card_of_nodup hnd]
  have hmem (j : Fin xs.length) : IsHome a B c (xs.get j) := by
    have hj : xs.get j ∈ xs.toFinset := List.mem_toFinset.mpr (List.get_mem xs j)
    rw [hset] at hj
    exact (Finset.mem_filter.mp hj).2
  have hsorted : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmono : StrictMono xs.get := by
    intro j k hjk
    exact List.pairwise_iff_getElem.mp hsorted j k j.isLt k.isLt hjk
  have hJ : jCut a B l c = J.card := by
    have himage : J.image xs.get = H.filter (· ≤ u) := by
      ext p
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, hj⟩
        rw [← hset]
        exact List.mem_toFinset.mpr (List.get_mem xs j)
      · rintro ⟨hp, hpu⟩
        rw [← hset, List.mem_toFinset] at hp
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨j, hpu, rfl⟩
    have he : jCut a B l c = (H.filter (· ≤ u)).card := by
      unfold jCut
      congr 1
      ext p
      simp only [H, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hh, q, hq, hi, hpq⟩
        exact ⟨⟨hp, hh⟩, huniq q ⟨hq, hi⟩ ▸ hpq⟩
      · rintro ⟨⟨hp, hh⟩, hpu⟩
        exact ⟨hp, hh, u, hu.1, hu.2, hpu⟩
    rw [he, ← himage, Finset.card_image_of_injective _ hmono.injective]
  let j : Fin xs.length := ⟨i - 1, by omega⟩
  let k : Fin xs.length := ⟨i, by omega⟩
  have hj : home a B c i = xs.get j := List.getD_eq_getElem _ _ j.isLt
  have hk : home a B c (i + 1) = xs.get k := by
    unfold home
    rw [show i + 1 - 1 = i by omega]
    exact List.getD_eq_getElem _ _ k.isLt
  let I := (Finset.univ : Finset (Fin xs.length)).filter (fun r => r.val < i)
  have hI : I.card = i := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega : i ≤ xs.length)]
  rw [hj, hk, hJ]
  refine ⟨(hmem j).1, (hmem k).1, ?_, ?_⟩
  · intro hc
    by_contra! hb
    have hs : I ⊆ J := by
      intro r hr
      have hr' : r.val < i := (Finset.mem_filter.mp hr).2
      have hrj : r ≤ j := by
        change r.val ≤ i - 1
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono.monotone hrj).trans hb⟩
    have hh := Finset.card_le_card hs
    omega
  · intro hc
    by_contra! hb
    have hs : J ⊆ I := by
      intro r hr
      have hr' : xs.get r ≤ u := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra! hkr
      exact (not_le_of_gt hb) ((hmono.monotone (show k ≤ r from hkr)).trans hr')
    have hh := Finset.card_le_card hs
    omega

set_option maxHeartbeats 600000 in
theorem solution (a : Necklace) (B : Blocks a.n) (ha : a.IsNecklace) (hB : a.IsRigid B)
    (ℓ : Fin a.N → Bool) (hℓ : a.IsSplit ℓ) (h0 : a.lab ℓ 0 = false) (c : Fin a.n)
    (hlo : a.beads[B.lo c]? = some c) (hhi : a.beads[B.hi c]? = some c)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ homeCount a B c) :
    (reading a B ℓ c i ≠ .bot →
      ∀ q, InSegment a B c i q → PVal.ofBool (a.lab ℓ q) = reading a B ℓ c i) ∧
    (let κ : ℤ := if B.tau c = 0 then (i : ℤ) - a.half c + sensorCount a B c
        else (a.half c : ℤ) - i
     reading a B ℓ c i =
       if (sensorOnes a B ℓ c : ℤ) = κ then .bot
       else PVal.ofBool (decide ((sensorOnes a B ℓ c : ℤ) < κ))) := by
  classical
  obtain ⟨hcuts, _, hτ, _⟩ := NecklacePPAD.Main.lemma_4_2 a B ha hB ℓ hℓ h0
  obtain ⟨u, hu, hu_unique⟩ := hcuts c
  obtain ⟨hulo, huhi⟩ := hu.2.1
  have huhi' := hu.2.2.2
  obtain ⟨_, hlast⟩ := hB.1 c
  have hflip : a.lab ℓ u ≠ a.lab ℓ (u + 1) := (cut_condition (huhi'.trans_lt hlast)).mp hu.1
  have hone (p : ℕ) (hpl : B.lo c ≤ p) (hpu : p ≤ u) : a.lab ℓ p = a.lab ℓ (B.lo c) := by
    symm
    apply equal_labels a ℓ (B.lo c) p hpl (by omega)
    intro k hk hkp hkc
    have he := hu_unique k ⟨hkc, ⟨⟨hk, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    omega
  have htwo (p : ℕ) (hpl : u + 1 ≤ p) (hph : p ≤ B.hi c) :
      a.lab ℓ p = !(a.lab ℓ (B.lo c)) := by
    have he : a.lab ℓ p = a.lab ℓ (u + 1) := by
      symm
      apply equal_labels a ℓ (u + 1) p hpl (by omega)
      intro k hk hkp hkc
      have he := hu_unique k ⟨hkc, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
      omega
    rw [he]
    rw [hone u hulo le_rfl] at hflip
    cases h₁ : a.lab ℓ (B.lo c) <;> cases h₂ : a.lab ℓ (u + 1) <;>
      simp [h₁, h₂] at hflip ⊢
  obtain ⟨hi, hi', hright, hleft⟩ := home_positions a B c ℓ u hu hu_unique i hi1 hi2
  have hτc := hτ c
  constructor
  · intro hr q ⟨_, _, hqi, hqi'⟩
    have hne : jCut a B ℓ c ≠ i := by
      intro h
      exact hr (by simp [reading, h])
    have hqlo := hi.1
    have hqhi := hi'.2
    rcases lt_or_gt_of_ne hne with hj | hj
    · have hq := hright hj
      rw [htwo q (by omega) (by omega)]
      cases hb : a.lab ℓ (B.lo c) <;>
        simp [reading, hne, hj, ← hτc, hb, Bool.toNat, PVal.ofBool]
    · have hq := hleft hj
      rw [hone q (by omega) (by omega)]
      have hn : ¬ jCut a B ℓ c < i := by omega
      cases hb : a.lab ℓ (B.lo c) <;>
        simp [reading, hne, hn, ← hτc, hb, Bool.toNat, PVal.ofBool]
  · obtain ⟨_, _, _, hcount0, hcount1⟩ :=
      NecklacePPAD.Main.lemma_4_3 a B ha hB ℓ hℓ h0 c hlo hhi
    have ht : B.tau c = 0 ∨ B.tau c = 1 := by
      unfold tau
      omega
    rcases ht with ht | ht
    · have hc := hcount0 ht
      simp only [ht, if_true]
      let κ : ℤ := (i : ℤ) - a.half c + sensorCount a B c
      have he : jCut a B ℓ c = i ↔ (sensorOnes a B ℓ c : ℤ) = κ := by
        dsimp [κ]
        omega
      have hl : jCut a B ℓ c < i ↔ (sensorOnes a B ℓ c : ℤ) < κ := by
        dsimp [κ]
        omega
      change reading a B ℓ c i = if (sensorOnes a B ℓ c : ℤ) = κ then .bot
        else PVal.ofBool (decide ((sensorOnes a B ℓ c : ℤ) < κ))
      by_cases hj : jCut a B ℓ c = i
      · simp [reading, hj, he.mp hj]
      · have hκ : (sensorOnes a B ℓ c : ℤ) ≠ κ := fun h => hj (he.mpr h)
        by_cases hs : jCut a B ℓ c < i
        · simp [reading, hj, hκ, ht, hs, hl.mp hs, PVal.ofBool]
        · have hlt : ¬ (sensorOnes a B ℓ c : ℤ) < κ := fun h => hs (hl.mpr h)
          simp [reading, hj, hκ, ht, hs, hlt, PVal.ofBool]
    · have hc := hcount1 ht
      simp only [ht, one_ne_zero, if_false]
      let κ : ℤ := (a.half c : ℤ) - i
      have he : jCut a B ℓ c = i ↔ (sensorOnes a B ℓ c : ℤ) = κ := by
        dsimp [κ]
        omega
      have hl : i < jCut a B ℓ c ↔ (sensorOnes a B ℓ c : ℤ) < κ := by
        dsimp [κ]
        omega
      change reading a B ℓ c i = if (sensorOnes a B ℓ c : ℤ) = κ then .bot
        else PVal.ofBool (decide ((sensorOnes a B ℓ c : ℤ) < κ))
      by_cases hj : jCut a B ℓ c = i
      · simp [reading, hj, he.mp hj]
      · have hκ : (sensorOnes a B ℓ c : ℤ) ≠ κ := fun h => hj (he.mpr h)
        by_cases hs : jCut a B ℓ c < i
        · have hlt : ¬ (sensorOnes a B ℓ c : ℤ) < κ := by
            intro h
            exact (Nat.not_lt_of_ge hs.le) (hl.mpr h)
          simp [reading, hj, hκ, ht, hs, hlt, PVal.ofBool]
        · have hgt : i < jCut a B ℓ c := by omega
          simp [reading, hj, hκ, ht, hs, hl.mp hgt, PVal.ofBool]

