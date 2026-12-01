-- Prove2me | solution 1 for NecklacePPAD.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:08:48.0263+00:00
-- url     : https://prove2.me/submissions/09a62359-3176-4d3e-949e-8950ca5ed70f

import Definitions.hex_da.hex_da.Def_NecklacePPAD_Main_Rigid

open NecklacePPAD.Main
open NecklacePPAD.Main.Blocks

set_option autoImplicit false

private theorem cut_at {a : Necklace} {l : Fin a.N → Bool} {q : ℕ} (hq : q + 1 < a.N) :
    q ∈ a.cuts l ↔ a.lab l q ≠ a.lab l (q + 1) := by
  have hr : q < a.N - 1 := by omega
  simp [Necklace.cuts, hr]

private theorem constant_on_interval (a : Necklace) (l : Fin a.N → Bool)
    (p q : ℕ) (hpq : p ≤ q) (hq : q < a.N)
    (h : ∀ k, p ≤ k → k < q → k ∉ a.cuts l) :
    a.lab l p = a.lab l q := by
  induction q, hpq using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hl : a.lab l p = a.lab l n :=
      ih (by omega) (fun k hk hkn => h k hk (by omega))
    have hr : a.lab l n = a.lab l (n + 1) :=
      not_ne_iff.mp (fun hne => h n hn (by omega) ((cut_at hq).2 hne))
    exact hl.trans hr

private theorem num_color (a : Necklace) (c : Fin a.n) :
    ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c)).card =
      a.beads.count c := by
  exact Fin.card_filter_univ_eq_vector_get_eq_count c (⟨a.beads, rfl⟩ : List.Vector (Fin a.n) a.N)

private theorem count_by_label (a : Necklace) (l : Fin a.N → Bool) (h : a.Balanced l)
    (c : Fin a.n) (b : Bool) :
    ((Finset.range a.N).filter (fun q => a.beads[q]? = some c ∧ a.lab l q = b)).card = a.half c := by
  classical
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map, Finset.card_map]
  change ((Finset.univ : Finset (Fin a.N)).filter
    (fun q => a.beads[(Fin.valEmbedding q)]? = some c ∧ a.lab l (Fin.valEmbedding q) = b)).card = a.half c
  have he :
      ((Finset.univ : Finset (Fin a.N)).filter
        (fun q => a.beads[(Fin.valEmbedding q)]? = some c ∧ a.lab l (Fin.valEmbedding q) = b)) =
      ((Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ l q = b)) := by
    ext q
    simp [Necklace.lab, List.getElem?_eq_getElem q.isLt, q.isLt]
  rw [he]
  have hb := h c
  cases b with
  | true =>
    unfold Necklace.half
    omega
  | false =>
    let fibers := (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c)
    have hc := Finset.card_filter_add_card_filter_not (s := fibers) (fun q => l q = true)
    have hc' : (fibers.filter (fun q => ¬ l q = true)) =
        (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ l q = false) := by
      ext q
      cases hq : l q <;> simp [fibers, hq]
    rw [hc'] at hc
    have hf : (fibers.filter (fun q => l q = true)) =
        (Finset.univ : Finset (Fin a.N)).filter (fun q => a.beads.get q = c ∧ l q = true) := by
      ext q
      simp [fibers, and_assoc]
    rw [hf, num_color] at hc
    unfold Necklace.half
    omega

private def cutsBefore (a : Necklace) (l : Fin a.N → Bool) (q : ℕ) : Finset ℕ :=
  (a.cuts l).filter (· < q)

private theorem label_parity (a : Necklace) (l : Fin a.N → Bool) (h0 : a.lab l 0 = false)
    (q : ℕ) (hq : q < a.N) : (a.lab l q).toNat = (cutsBefore a l q).card % 2 := by
  induction q with
  | zero => simp [h0, cutsBefore]
  | succ q ih =>
    have hp := ih (by omega)
    have htest := @cut_at a l q hq
    by_cases hc : q ∈ a.cuts l
    · have hset : cutsBefore a l (q + 1) = insert q (cutsBefore a l q) := by
        ext r
        simp only [cutsBefore, Finset.mem_filter, Finset.mem_insert]
        by_cases hr : r = q
        · subst r
          simp [hc]
        · constructor
          · rintro ⟨hrc, hrs⟩
            exact Or.inr ⟨hrc, by omega⟩
          · rintro (he | ⟨hrc, hrs⟩)
            · exact (hr he).elim
            · exact ⟨hrc, by omega⟩
      have hnot : q ∉ cutsBefore a l q := by simp [cutsBefore]
      rw [hset, Finset.card_insert_of_notMem hnot]
      have hne := htest.mp hc
      cases hq0 : a.lab l q <;> cases hq1 : a.lab l (q + 1) <;>
        simp [hq0, hq1, Bool.toNat] at hne hp ⊢ <;> omega
    · have hset : cutsBefore a l (q + 1) = cutsBefore a l q := by
        ext r
        simp only [cutsBefore, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hlt⟩
          have hne : r ≠ q := by rintro rfl; exact hc hr
          exact ⟨hr, by omega⟩
        · rintro ⟨hr, hlt⟩
          exact ⟨hr, by omega⟩
      have he : a.lab l q = a.lab l (q + 1) :=
        not_ne_iff.mp (fun hne => hc (htest.mpr hne))
      rw [hset, ← he]
      exact hp

private theorem disjoint_position {n : ℕ} (B : Blocks n)
    (h : ∀ c d, c ≠ d → B.hi c < B.lo d ∨ B.hi d < B.lo c)
    {c d : Fin n} {q : ℕ} (hc : B.InBlock c q) (hd : B.InBlock d q) : c = d := by
  by_contra hne
  rcases h c d hne with hlt | hlt <;> omega

theorem solution (a : Necklace) (B : Blocks a.n) (_ha : a.IsNecklace) (hB : a.IsRigid B)
    (l : Fin a.N → Bool) (hl : a.IsSplit l) (h0 : a.lab l 0 = false) :
    (∀ c : Fin a.n, ∃! q, q ∈ a.cuts l ∧ B.Inside c q) ∧
    (∀ q ∈ a.cuts l, ∃ c : Fin a.n, B.Inside c q) ∧
    (∀ c : Fin a.n, (a.lab l (B.lo c)).toNat = B.tau c) ∧
    (∀ q < a.N, (∀ c : Fin a.n, ¬ B.InBlock c q) →
      (a.lab l q).toNat = B.blocksLeftOf q % 2) := by
  classical
  have exists_cut (c : Fin a.n) : ∃ q, q ∈ a.cuts l ∧ B.Inside c q := by
    by_contra! hn
    have hsub :
        (Finset.range a.N).filter (fun q => IsHome a B c q) ⊆
          (Finset.range a.N).filter
            (fun q => a.beads[q]? = some c ∧ a.lab l q = a.lab l (B.lo c)) := by
      intro q hq
      obtain ⟨hr, hb, hcol⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hr, hcol, ?_⟩
      symm
      apply constant_on_interval a l (B.lo c) q hb.1 (Finset.mem_range.mp hr)
      intro k hk hkq hcut
      exact hn k hcut ⟨⟨hk, by omega⟩, ⟨by omega, by omega⟩⟩
    have hm := Finset.card_le_card hsub
    rw [count_by_label a l hl.1] at hm
    have hrigid := hB.2.2 c
    change homeCount a B c ≤ a.half c at hm
    unfold Necklace.half at hm
    omega
  choose f hf using exists_cut
  have hinj : Function.Injective f := by
    intro c d he
    exact disjoint_position B hB.2.1 (hf c).2.1 (he ▸ (hf d).2.1)
  have hcuts : Finset.univ.image f = a.cuts l := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact (hf c).1
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact hl.2
  have hsurj (q : ℕ) (hq : q ∈ a.cuts l) : ∃ c, f c = q := by
    rw [← hcuts] at hq
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hq
    exact ⟨c, hc⟩
  have hcount (q : ℕ) (hr : ∀ c, f c < q ↔ B.hi c < q) :
      (cutsBefore a l q).card = B.blocksLeftOf q := by
    have he : cutsBefore a l q = (Finset.univ.filter (fun c => B.hi c < q)).image f := by
      ext r
      constructor
      · intro h
        obtain ⟨hc, hlt⟩ := Finset.mem_filter.mp h
        obtain ⟨c, rfl⟩ := hsurj r hc
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr c).mp hlt⟩, rfl⟩
      · rintro h
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨(hf c).1, (hr c).mpr (Finset.mem_filter.mp hc).2⟩
    rw [he, Finset.card_image_of_injective _ hinj]
    rfl
  have houtside (q : ℕ) (h : ∀ c, ¬ B.InBlock c q) (c : Fin a.n) :
      f c < q ↔ B.hi c < q := by
    obtain ⟨hlo, hhi⟩ := (hf c).2.1
    constructor
    · intro hlt
      by_contra! hn
      exact h c ⟨by omega, hn⟩
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨f c, hf c, ?_⟩
    intro q hq
    obtain ⟨d, rfl⟩ := hsurj q hq.1
    have he := disjoint_position B hB.2.1 hq.2.1 (hf d).2.1
    rw [he]
  · intro q hq
    obtain ⟨c, rfl⟩ := hsurj q hq
    exact ⟨c, (hf c).2⟩
  · intro c
    have hq : B.lo c < a.N := (hB.1 c).1.trans_lt (hB.1 c).2
    rw [label_parity a l h0 _ hq, hcount (B.lo c)]
    · rfl
    · intro d
      by_cases h : d = c
      · subst d
        have h₁ := (hf c).2.1.1
        have h₂ := (hB.1 c).1
        omega
      · have hcd : ¬ B.InBlock d (B.lo c) := fun hd =>
          h (disjoint_position B hB.2.1 hd ⟨le_rfl, (hB.1 c).1⟩)
        obtain ⟨hlo, hhi⟩ := (hf d).2.1
        constructor
        · intro hlt
          by_contra! hn
          exact hcd ⟨by omega, hn⟩
        · omega
  · intro q hq hp
    rw [label_parity a l h0 q hq, hcount q (houtside q hp)]
