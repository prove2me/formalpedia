-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_decoder_rebase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:54:30.718371+00:00
-- url     : https://prove2.me/submissions/af83c69c-0a4e-4cee-8e1c-693c51728e60

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase

open DynApproxIdx.Main
open NativeGoodPreparedDecoderRebase NativeParseLevelsNoLetter NativeParseLevelsSoundAdvance
open NativeParseLevels NativeEditFringes DualPatchFringes PreparedParseContexts SignatureArena
open OrderedNameTable NativeNumericFormation

private theorem word_rebase (decode decode' : ℕ → ParseSymbol) :
    ∀ b : Bin, (∀ q, Uses q b → decode' q = decode q) →
      NativeContextRead.word decode' b = NativeContextRead.word decode b := by
  intro b
  induction b with
  | tip k q =>
      intro h
      simp [NativeContextRead.word, h q rfl]
  | fork ar a b iha ihb =>
      intro h
      have ha : ∀ q, Uses q a → decode' q = decode q := by
        intro q hq
        exact h q (Or.inl hq)
      have hb : ∀ q, Uses q b → decode' q = decode q := by
        intro q hq
        exact h q (Or.inr hq)
      simp [NativeContextRead.word, iha ha, ihb hb]

private theorem faithful_rebase (op : FragmentPass) (decode decode' : ℕ → ParseSymbol)
    (name name' : ParseSymbol → ℕ) (vocab : List ParseSymbol) :
    ∀ b : Bin,
      PreparedParseContexts.faithful op decode name b →
      (∀ q, Uses q b → decode' q = decode q) →
      (∀ x, x ∈ vocab → name' x = name x) →
      (∀ q, Uses q b → decode q ∈ vocab) →
      PreparedParseContexts.faithful op decode' name' b := by
  intro b
  induction b with
  | tip k q =>
      intro hfaith hdecode hname hused
      rcases hfaith with ⟨hn, hs, hf⟩
      have hd : decode' q = decode q := hdecode q rfl
      have hq : decode q ∈ vocab := hused q rfl
      have hn' : name' (decode' q) = q := by
        rw [hd]
        exact (hname (decode q) hq).trans hn
      simpa [PreparedParseContexts.faithful, hd, hs, hf] using hn'
  | fork ar a b iha ihb =>
      intro hfaith hdecode hname hused
      rcases hfaith with ⟨ha, hb⟩
      have haDecode : ∀ q, Uses q a → decode' q = decode q := by
        intro q hq
        exact hdecode q (Or.inl hq)
      have hbDecode : ∀ q, Uses q b → decode' q = decode q := by
        intro q hq
        exact hdecode q (Or.inr hq)
      have haUsed : ∀ q, Uses q a → decode q ∈ vocab := by
        intro q hq
        exact hused q (Or.inl hq)
      have hbUsed : ∀ q, Uses q b → decode q ∈ vocab := by
        intro q hq
        exact hused q (Or.inr hq)
      exact ⟨iha ha haDecode hname haUsed, ihb hb hbDecode hname hbUsed⟩

private theorem faithful_name_at (op : FragmentPass) (decode : ℕ → ParseSymbol)
    (name : ParseSymbol → ℕ) : ∀ b : Bin,
      PreparedParseContexts.faithful op decode name b →
      ∀ q, Uses q b → name (decode q) = q := by
  intro b
  induction b with
  | tip k n =>
      intro h q hq
      change n = q at hq
      subst q
      change name (decode n) = n ∧ _ ∧ _ at h
      exact h.1
  | fork ar a b iha ihb =>
      intro h q hq
      rcases h with ⟨ha, hb⟩
      rcases hq with hq | hq
      · exact iha ha q hq
      · exact ihb hb q hq

private theorem image_faithful (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U j : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (h : ImageWithNoLetter ops arenas D H top U rows xs dones decs names state)
    (hj : j < H) (t : OrderedNameTable.Node) (ht : t ∈ xs j) :
    PreparedParseContexts.faithful (ops j) (decs j) (names j) (SignatureArena.encode t) := by
  rcases h.1.1.levels j hj with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfaith⟩
  exact hfaith t ht

theorem solution :
    NativeGoodPreparedDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L L' id char hImage hprefix hcanonical hcovered hnamed
  let decode0 : ℕ → ParseSymbol := fun q => (L'[q]?).getD char
  let name0 : ParseSymbol → ℕ := fun x => L'.idxOf x
  let decs' := Function.update decs 0 decode0
  let names' := Function.update names 0 name0
  have hprefixEq : L' = L ++ L'.drop L.length := by
    exact (List.prefix_iff_eq_append.mp hprefix).symm
  have hstable : ∀ x, x ∈ L → L'.idxOf x = L.idxOf x := by
    intro x hx
    rw [hprefixEq, List.idxOf_append]
    simp [hx]
  have hnewNames : ∀ x, x ∈ L → name0 x = names 0 x := by
    intro x hx
    exact (hstable x hx).trans (hcanonical x hx).symm
  have htarget : decode0 id = char := by
    simp [decode0, hnamed]
  have hfaithNew : ∀ j, j < H → ∀ t, t ∈ xs j →
      PreparedParseContexts.faithful (ops j) (decs' j) (names' j) (SignatureArena.encode t) := by
    intro j hj t ht
    by_cases hzero : j = 0
    · subst j
      have hparts := image_faithful ops arenas D H top U 0 rows xs dones decs names state
        hImage hj t ht
      have hdecEq : ∀ q, Uses q (SignatureArena.encode t) → decode0 q = decs 0 q := by
        intro q huse
        have hq : decs 0 q ∈ L := hcovered t (by simpa using ht) q huse
        have hname : names 0 (decs 0 q) = q :=
          faithful_name_at (ops 0) (decs 0) (names 0) (SignatureArena.encode t)
            hparts q huse
        have hidx : L'.idxOf (decs 0 q) = q := by
          rw [hstable (decs 0 q) hq]
          calc
            L.idxOf (decs 0 q) = names 0 (decs 0 q) := (hcanonical (decs 0 q) hq).symm
            _ = q := hname
        have hmem : decs 0 q ∈ L' := by
          rw [hprefixEq]
          exact List.mem_append.mpr (Or.inl hq)
        have hget : L'[q]? = some (decs 0 q) := by
          have hget0 := List.getElem?_idxOf hmem
          rw [hidx] at hget0
          exact hget0
        simp [decode0, hget]
      have hnameEq : ∀ x, x ∈ L → name0 x = names 0 x := hnewNames
      simpa [decs', names', decode0, name0] using
        faithful_rebase (ops 0) (decs 0) decode0 (names 0) name0 L
          (SignatureArena.encode t) hparts hdecEq hnameEq
          (hcovered t (by simpa using ht))
    · have hdecj : decs' j = decs j := by simp [decs', hzero]
      have hnamej : names' j = names j := by simp [names', hzero]
      simpa [hdecj, hnamej] using
        image_faithful ops arenas D H top U j rows xs dones decs names state hImage hj t ht
  have hImage' : ImageWithNoLetter ops arenas D H top U rows xs dones decs' names' state := by
    rcases hImage with ⟨⟨parseImage, family⟩, noletter⟩
    refine ⟨⟨{ parseImage with levels := ?_ }, family⟩, noletter⟩
    intro j hj
    rcases parseImage.levels j hj with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hfaith⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      hfaithNew j hj⟩
  refine ⟨decs', names', hImage', ?_, ?_⟩
  · simpa [decs', decode0] using htarget
  · intro j hj
    by_cases hz : j = 0
    · subst j
      cases hx : xs 0 with
      | none => simp [decs', NativeEditFringes.sequence, DualPatchFringes.form]
      | some t =>
        have hsame : ∀ q, Uses q (SignatureArena.encode t) → decode0 q = decs 0 q := by
          intro q hq
          have hcoveredq := hcovered t (by simp [hx]) q hq
          have hfaith := image_faithful ops arenas D H top U 0 rows xs dones decs names state
            hImage (by omega) t (by simp [hx])
          have hname : names 0 (decs 0 q) = q :=
            faithful_name_at (ops 0) (decs 0) (names 0) (SignatureArena.encode t)
              hfaith q hq
          have hidx : L'.idxOf (decs 0 q) = q := by
            rw [hstable (decs 0 q) hcoveredq]
            calc
              L.idxOf (decs 0 q) = names 0 (decs 0 q) :=
                (hcanonical (decs 0 q) hcoveredq).symm
              _ = q := hname
          have hget : L'[q]? = some (decs 0 q) := by
            have hmem : decs 0 q ∈ L' := by
              rw [hprefixEq]
              exact List.mem_append.mpr (Or.inl hcoveredq)
            have hget0 := List.getElem?_idxOf hmem
            rw [hidx] at hget0
            exact hget0
          simp [decode0, hget]
        have hw := word_rebase (decs 0) decode0 (SignatureArena.encode t) hsame
        simp [decs', NativeEditFringes.sequence, DualPatchFringes.form, hx, hw]
    · simp [decs', hz]

