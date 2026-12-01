-- Prove2me | solution 1 for NecklacePPAD.Main.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:15:24.124153+00:00
-- url     : https://prove2.me/submissions/728259fb-d018-4862-87bd-b530aec59ea0

import Theorems.hex_85.hex_6b.Thm_NecklacePPAD_Main_lemma_4_2

open NecklacePPAD.Main
open NecklacePPAD.Main.Blocks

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

private theorem card_nat_positions (a : Necklace) (c : Fin a.n)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range a.N).filter (fun q => a.beads[q]? = some c ∧ P q)).card =
    ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ P q)).card := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map, Finset.card_map]
  congr 1
  ext q
  simp [Function.comp_apply]

set_option maxHeartbeats 600000 in
theorem solution (a : Necklace) (B : Blocks a.n) (ha : a.IsNecklace) (hB : a.IsRigid B)
    (l : Fin a.N → Bool) (hl : a.IsSplit l) (h0 : a.lab l 0 = false) (c : Fin a.n)
    (hlo : a.beads[B.lo c]? = some c) (hhi : a.beads[B.hi c]? = some c) :
    a.half c + 1 ≤ homeCount a B c ∧
    1 ≤ jCut a B l c ∧ jCut a B l c + 1 ≤ homeCount a B c ∧
    (B.tau c = 0 →
      (jCut a B l c : ℤ) = a.half c - sensorCount a B c + sensorOnes a B l c) ∧
    (B.tau c = 1 → (jCut a B l c : ℤ) = a.half c - sensorOnes a B l c) := by
  classical
  obtain ⟨hcuts, _, hτ, _⟩ := NecklacePPAD.Main.lemma_4_2 a B ha hB l hl h0
  obtain ⟨u, hu, hu_unique⟩ := hcuts c
  obtain ⟨hulo, huhi⟩ := hu.2.1
  have huhi' := hu.2.2.2
  obtain ⟨horder, hlast⟩ := hB.1 c
  have hflip : a.lab l u ≠ a.lab l (u + 1) := (cut_condition (huhi'.trans_lt hlast)).mp hu.1
  have hone (p : ℕ) (hpl : B.lo c ≤ p) (hpu : p ≤ u) : a.lab l p = a.lab l (B.lo c) := by
    symm
    apply equal_labels a l (B.lo c) p hpl (by omega)
    intro k hk hkp hkc
    have he := hu_unique k ⟨hkc, ⟨⟨hk, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    omega
  have htwo (p : ℕ) (hpl : u + 1 ≤ p) (hph : p ≤ B.hi c) :
      a.lab l p = a.lab l (u + 1) := by
    symm
    apply equal_labels a l (u + 1) p hpl (by omega)
    intro k hk hkp hkc
    have he := hu_unique k ⟨hkc, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    omega
  have hcomp : a.lab l (u + 1) = !(a.lab l (B.lo c)) := by
    rw [hone u hulo le_rfl] at hflip
    cases h₁ : a.lab l (B.lo c) <;> cases h₂ : a.lab l (u + 1) <;> simp_all
  let H := (Finset.range a.N).filter (fun q => IsHome a B c q)
  let L := H.filter (· ≤ u)
  let R := H.filter (fun p => ¬ p ≤ u)
  have hLH : L.card + R.card = H.card :=
    Finset.card_filter_add_card_filter_not (s := H) (· ≤ u)
  have hj : jCut a B l c = L.card := by
    unfold jCut
    congr 1
    ext p
    simp only [L, H, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hh, q, hq, hi, hpq⟩
      exact ⟨⟨hp, hh⟩, hu_unique q ⟨hq, hi⟩ ▸ hpq⟩
    · rintro ⟨⟨hp, hh⟩, hpu⟩
      exact ⟨hp, hh, u, hu.1, hu.2, hpu⟩
  have hL : 1 ≤ L.card := Finset.card_pos.mpr ⟨B.lo c,
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (horder.trans_lt hlast), ⟨⟨le_rfl, horder⟩, hlo⟩⟩, hulo⟩⟩
  have hR : 1 ≤ R.card := Finset.card_pos.mpr ⟨B.hi c,
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlast, ⟨⟨horder, le_rfl⟩, hhi⟩⟩, by omega⟩⟩
  let A := (Finset.range a.N).filter (fun q => a.beads[q]? = some c)
  let T := A.filter (fun q => a.lab l q = true)
  have hCard : A.card = a.beads.count c := by
    have h := card_nat_positions a c (fun _ => True)
    have h' : ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c)).card =
        a.beads.count c :=
      Fin.card_filter_univ_eq_vector_get_eq_count c (⟨a.beads, rfl⟩ : List.Vector (Fin a.n) a.N)
    rw [show A.card = ((Finset.range a.N).filter (fun q => a.beads[q]? = some c ∧ True)).card
      by simp [A], h]
    simpa only [and_true] using h'
  have hTcard : T.card = a.half c := by
    have h := card_nat_positions a c (fun q => a.lab l q = true)
    have hb := hl.1 c
    have hu : ((Finset.univ : Finset (Fin a.N)).filter
        (fun q => a.beads.get q = c ∧ a.lab l q = true)) =
      ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ l q = true)) := by
      ext q
      simp [Necklace.lab]
    rw [hu] at h
    simp only [T, A, Finset.filter_filter]
    rw [h]
    unfold Necklace.half
    omega
  have hAll : homeCount a B c + sensorCount a B c = A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (B.InBlock c)
    have hIn : A.filter (B.InBlock c) = H := by
      ext q
      simp only [A, H, Finset.mem_filter, IsHome]
      tauto
    have hOut : (A.filter fun q => ¬ B.InBlock c q).card = sensorCount a B c := by
      unfold sensorCount
      congr 1
      ext q
      simp only [A, Finset.mem_filter, IsSensor]
      tauto
    rw [hIn, hOut] at h
    exact h
  have hTrue : (H.filter (fun q => a.lab l q = true)).card + sensorOnes a B l c = T.card := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (B.InBlock c)
    have hIn : T.filter (B.InBlock c) = H.filter (fun q => a.lab l q = true) := by
      ext q
      simp only [T, A, H, Finset.mem_filter, IsHome]
      tauto
    have hOut : (T.filter fun q => ¬ B.InBlock c q).card = sensorOnes a B l c := by
      unfold sensorOnes
      congr 1
      ext q
      simp only [T, A, Finset.mem_filter, IsSensor]
      tauto
    rw [hIn, hOut] at h
    exact h
  have hrigid := hB.2.2 c
  change a.beads.count c < 2 * H.card at hrigid
  change H.card + sensorCount a B c = A.card at hAll
  have hHalf : a.beads.count c = 2 * a.half c := by
    obtain ⟨k, hk⟩ := ha c
    unfold Necklace.half
    omega
  change a.half c + 1 ≤ H.card ∧
    1 ≤ jCut a B l c ∧ jCut a B l c + 1 ≤ H.card ∧
    (B.tau c = 0 →
      (jCut a B l c : ℤ) = a.half c - sensorCount a B c + sensorOnes a B l c) ∧
    (B.tau c = 1 → (jCut a B l c : ℤ) = a.half c - sensorOnes a B l c)
  rw [hj]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro h
    have ht0 : a.lab l (B.lo c) = false := by
      have hh := hτ c
      rw [h] at hh
      cases hq : a.lab l (B.lo c)
      · rfl
      · simp [hq, Bool.toNat] at hh
    have he : H.filter (fun q => a.lab l q = true) = R := by
      ext p
      simp only [R, Finset.mem_filter]
      by_cases hp : p ∈ H
      · have hp' : B.InBlock c p := (Finset.mem_filter.mp hp).2.1
        by_cases hpu : p ≤ u
        · simp [hp, hpu, hone p hp'.1 hpu, ht0]
        · simp [hp, hpu, htwo p (by omega) hp'.2, hcomp, ht0]
      · simp [hp]
    rw [he, hTcard] at hTrue
    omega
  · intro h
    have ht1 : a.lab l (B.lo c) = true := by
      have hh := hτ c
      rw [h] at hh
      cases hq : a.lab l (B.lo c)
      · simp [hq, Bool.toNat] at hh
      · rfl
    have he : H.filter (fun q => a.lab l q = true) = L := by
      ext p
      simp only [L, Finset.mem_filter]
      by_cases hp : p ∈ H
      · have hp' : B.InBlock c p := (Finset.mem_filter.mp hp).2.1
        by_cases hpu : p ≤ u
        · simp [hp, hpu, hone p hp'.1 hpu, ht1]
        · simp [hp, hpu, htwo p (by omega) hp'.2, hcomp, ht1]
      · simp [hp]
    rw [he, hTcard] at hTrue
    omega
