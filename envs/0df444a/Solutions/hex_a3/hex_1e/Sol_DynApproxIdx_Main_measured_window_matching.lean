-- Prove2me | solution 1 for DynApproxIdx.Main.measured_window_matching
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T23:38:38.291714+00:00
-- url     : https://prove2.me/submissions/28264cdb-c2ae-4646-bafc-dce54716c9cf

import Definitions.hex_90.hex_62.Def_DynApproxIdx_Main_RelocatableWindow
import Theorems.hex_12.hex_5e.Thm_DynApproxIdx_Main_native_exact_short_window_reporting
import Theorems.hex_e5.hex_b7.Thm_DynApproxIdx_Main_native_emit_buffered_query_answer
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

namespace DynApproxIdx.Main.RelocatableWindow
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLiteralSliceEqual (Directory Round)
open NativeApproximatePath (Anchor paths)
open NativeApproximateWindow (Args within)
open NativeEmitQueryBuffer (chosen)

private theorem posBound {k j : ℕ} {P T : List ℕ} {κ : QKind}
    (h : j ∈ queryPositions k P T κ) : j ≤ T.length := by
  cases κ with
  | oneH | allH => exact (Nat.le_add_right _ _).trans h.1
  | oneE | allE => exact h.1

private theorem answerOfList {k : ℕ} {P T out : List ℕ} {κ : QKind}
    (hn : out.Nodup) (he : ∀ j, j ∈ out ↔ j ∈ queryPositions k P T κ) :
    AnswerOK k P T (chosen (reportingKind κ) out) κ := by
  cases κ with
  | allH | allE => exact ⟨hn, he⟩
  | oneH | oneE =>
    cases out with
    | nil =>
      left
      refine ⟨rfl, Set.eq_empty_of_forall_notMem ?_⟩
      intro i hi
      exact List.not_mem_nil ((he i).mpr hi)
    | cons j js => exact Or.inr ⟨j, (he j).mp List.mem_cons_self, rfl⟩

private theorem fullWindow (k : ℕ) (P T : List ℕ) (κ : QKind)
    (hk : k < P.length) (ht : T.length ≤ P.length + 3*k) :
    let out := NativeApproximateWindow.answers k P T κ 0 T.length
    AnswerOK k P T (chosen (reportingKind κ) out) κ ∧ out.length ≤ 4*k+1 ∧
      ∀ j ∈ out, j ≤ T.length := by
  obtain ⟨hn, he⟩ := native_exact_short_window_reporting.2.2 k P T κ 0 T.length
    hk le_rfl (by simpa)
  let out := NativeApproximateWindow.answers k P T κ 0 T.length
  have hits (j : ℕ) : j ∈ out ↔ j ∈ queryPositions k P T κ := by
    rw [← List.mem_toFinset, show out.toFinset = _ from he]
    have hfrag : PMEdits.Main.frag T 0 T.length = T := by simp [PMEdits.Main.frag]
    simp [windowStarts, hfrag, occurrenceStarts]
    exact posBound
  refine ⟨answerOfList hn hits, ?_, fun j h => posBound ((hits j).mp h)⟩
  apply (List.length_filter_le _ _).trans
  unfold ShortWindow.candidates
  split <;> simp only [List.length_map, List.length_range, List.length_nil] <;> omega

private theorem keepScratch (j : ℕ) (hj : j = 37 ∨ 128 ≤ j) :
    j ∉ NativeApproximatePath.scratch := by
  simp only [NativeApproximatePath.scratch, NativePersistentLCE.scratch,
    NativeLiteralSliceEqual.scratch, NativeLiteralSliceEqual.rowCells,
    NativeFragmentSplit.scratch, NativeFragmentEndpoint.scratch, NativeContextRead.scratch,
    Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true]
  repeat' apply And.intro
  all_goals first | trivial | omega

private theorem chooseBranch {R n : ℕ} {u z : NatState} {all : Bool}
    (hR : 1 < R) (mode : u.mem 51 = if all then 1 else 0)
    (trace : BEval R (branch all) u n z) : BEval R program u (1+n) z := by
  have checks : (0 : Expr).small R u.mem ∧ (reg 51).small R u.mem := by
    refine ⟨show 0 < R by omega, Or.inl (by decide), ?_⟩
    rw [mode]
    split <;> omega
  cases all
  · exact Executes.no checks (show u.mem 51 ≤ 0 by simpa using mode) trace
  · exact Executes.yes checks (show 0 < u.mem 51 by simp [mode]) trace

theorem room : program.room := by
  have win := native_exact_short_window_reporting.1.2
  have emit := native_emit_buffered_query_answer.2
  exact ⟨by decide, ⟨win, emit true⟩, ⟨win, emit false⟩⟩

theorem natural : Natural := by
  intro R q da db ta tb k name inv P T rows κ s h
  obtain ⟨hd, hd', hl, ht, hpaths⟩ := h.bounds
  have hq := h.high
  obtain ⟨ha, hn, hpos⟩ := fullWindow k P T κ h.shape.1 h.shape.2
  let out := NativeApproximateWindow.answers k P T κ 0 T.length
  obtain ⟨n, z, hcost, hw, hlen, hbuf, hi, ho, hf⟩ :=
    native_exact_short_window_reporting.1.1 R q da db ta tb k 0 T.length name inv P T rows κ s
      h.low hq hd hd' hl (by omega) hpaths h.shape.1 le_rfl (by simpa using h.shape.2)
      h.parse h.anchor h.args
  have ptr : z.mem 37 = q :=
    (hf 37 (keepScratch 37 (Or.inl rfl)) (Or.inl (by have := h.low; omega))).trans h.anchor.temp
  have ready : NativeEmitQueryBuffer.Input R q out z :=
    ⟨h.low, by dsimp [out]; omega, hbuf, ptr, hlen, fun j hj => (hpos j hj).trans_lt ht⟩
  obtain ⟨m, u, hem, he, hi', ho', hf'⟩ :=
    native_emit_buffered_query_answer.1 R q out (reportingKind κ) z ready
  refine ⟨1+(n+m), u, chosen (reportingKind κ) out, ?_,
    chooseBranch (by omega) h.mode (Executes.seq hw he),
    ha, hi'.trans hi, ?_, ?_⟩
  · have hc : (chosen (reportingKind κ) out).length ≤ out.length := by
      unfold chosen
      split <;> simp
    unfold work
    change out.length ≤ _ at hn
    omega
  · rw [ho', ho]
  · intro j hj hwj
    exact (hf' j (by omega) (by omega)).trans (hf j (keepScratch j (Or.inr hj)) hwj)

theorem physical : Physical := by
  intro sc w q da db ta tb k name inv P T rows κ R η pc entry x
    ready wide empty hx hc hj
  obtain ⟨n, u, out, hn, eval, ans, hi, ho, hf⟩ :=
    natural _ q da db ta tb k name inv P T rows κ _ ready
  obtain ⟨t, ht, hpc, hu, hbefore, hspace⟩ :=
    native_command_link program room sc w wide (FixedScaleController.observe x) u n eval
      R η pc x hx hc ⟨fun _ _ => rfl, rfl, rfl⟩
  let d := run R η x t
  have jump : R[d.pc]? = some (.jmp entry) := hpc.symm ▸ hj
  have hret : run R η x (t+1) = { d with pc := entry } := by
    have hs : run R η x (t+1) = step R η d := Function.iterate_succ_apply' _ _ _
    rw [hs, step, jump]
  refine ⟨t+1, out, Nat.succ_le_succ (ht.trans (Nat.mul_le_mul_left _ hn)), ans, ?_⟩
  have hdin : d.input = [] := hu.input.trans (hi.trans empty)
  rw [hret]
  refine ⟨rfl, hdin, hu.output.trans ho, ?_, ?_, ?_⟩
  · intro j hj hw
    apply BitVec.eq_of_toNat_eq
    exact (hu.mem j (Or.inr hj)).trans (hf j hj hw)
  · intro j hjt
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hjt) with rfl | hlt
    · rintro ⟨⟨a, ha⟩, _⟩
      change R[d.pc]? = some (.read a) at ha
      rw [jump] at ha
      cases ha
    · exact (hbefore j hlt).2.2
  · intro j hjt
    rcases Nat.eq_or_lt_of_le hjt with rfl | hlt
    · rw [hret]
      exact ⟨(hspace t le_rfl).1, (hspace t le_rfl).2.trans
        (add_le_add_right (ENat.natCast_le_natCast.mpr (Nat.le_succ t)) _)⟩
    · exact hspace j (Nat.lt_succ_iff.mp hlt)

end DynApproxIdx.Main.RelocatableWindow

namespace DynApproxIdx.Main.RelocatableWindow
open OrderedNameTable (Node Table orderOps)
open MeasuredSequence (Good Sound flatten)
open FixedScaleController (PassRow rowAt rowAddress)
open NativeLiteralSliceEqual (RowSource Terminal Names Side Round Directory topTag half)
open NativeContextRead (height word treeAt numeric)
open NativeFragmentEndpoint (depth words)
open NativeApproximatePath (paths Anchor)
open RangeTree.RAM (NatState)

private theorem passShape (op : FragmentPass) (xs : List ParseSymbol) :
    (op.apply xs).length ≤ xs.length ∧ fragmentSpelling (op.apply xs) = fragmentSpelling xs := by
  cases op with
  | half L =>
    induction xs using halfLevel.induct L with
    | case1 => exact ⟨le_rfl, rfl⟩
    | case2 x => exact ⟨le_rfl, rfl⟩
    | case3 x y xs h ih =>
      change (halfLevel L _).length ≤ _ ∧ fragmentSpelling (halfLevel L _) = _ at ih
      simpa [FragmentPass.apply, halfLevel, h, fragmentSpelling, ParseSymbol.spell,
        List.append_assoc, (show List.flatMap ParseSymbol.spell (halfLevel L xs) = _ from ih.2)]
        using ih.1.trans (Nat.le_succ xs.length)
    | case4 x y xs h ih =>
      simpa [FragmentPass.apply, halfLevel, h, fragmentSpelling,
        (show List.flatMap ParseSymbol.spell (halfLevel L (y::xs)) = _ from ih.2)] using ih.1
  | runs =>
    induction xs with
    | nil => exact ⟨le_rfl, rfl⟩
    | cons x xs ih =>
      simp only [FragmentPass.apply, runLevel, List.length_map, fragmentSpelling] at *
      rw [parseRuns]
      cases he : parseRuns xs with
      | nil =>
        rw [he] at ih
        simp [ParseSymbol.spell, ← ih.2]
      | cons p ys =>
        obtain ⟨y, n⟩ := p
        rw [he] at ih
        by_cases h : x = y
        · subst y
          simp [List.length_cons, ← ih.2, ParseSymbol.spell, List.replicate_succ]
          simp at ih
          omega
        · simpa [h, ← ih.2, ParseSymbol.spell] using ih.1

private theorem layerShape (ops : ℕ → FragmentPass) (X : List ℕ) (j : ℕ) :
    (symbols ops X j).length ≤ X.length ∧ fragmentSpelling (symbols ops X j) = X := by
  induction j with
  | zero =>
    simp [symbols, fragmentSpelling, List.flatMap_map, ParseSymbol.spell]
  | succ j ih =>
    obtain ⟨hl, hs⟩ := passShape (ops j) (symbols ops X j)
    exact ⟨hl.trans ih.1, hs.trans ih.2⟩

private theorem encoded {a : Node} {h : ℕ} (hg : Good orderOps h a) (decode : ℕ → ParseSymbol) :
    2^h ≤ a.contents.length ∧ height (SignatureArena.encode a) ≤ 2*h ∧
    word decode (SignatureArena.encode a) = (a.contents.map Prod.snd).map decode := by
  induction hg with
  | leaf e =>
    obtain ⟨k, id⟩ := e
    exact ⟨le_rfl, le_rfl, rfl⟩
  | two l r il ir =>
    simp only [MeasuredSequence.pair, MeasuredSequence.Tree.contents, SignatureArena.encode,
      word, height, List.map_append, List.length_append, pow_succ, il.2.2, ir.2.2]
    exact ⟨by omega, by omega, trivial⟩
  | three l r v il ir iv =>
    simp only [MeasuredSequence.triple, MeasuredSequence.Tree.contents, SignatureArena.encode,
      word, height, List.map_append, List.length_append, pow_succ, il.2.2, ir.2.2, iv.2.2,
      List.append_assoc]
    exact ⟨by omega, by omega, trivial⟩

private theorem encodeTable (t : Table) (hg : Sound orderOps t) (decode : ℕ → ParseSymbol) :
    depth (t.map SignatureArena.encode) ≤ 2 * Nat.clog 2 (flatten t).length ∧
    words decode (t.map SignatureArena.encode) = ((flatten t).map Prod.snd).map decode := by
  cases t with
  | none => exact ⟨Nat.zero_le _, rfl⟩
  | some a =>
    obtain ⟨hp, hd, he⟩ := encoded (hg a rfl) decode
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hp.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
    simpa [flatten, depth, words] using And.intro (hd.trans (Nat.mul_le_mul_left 2 hh)) he

private theorem decodeSpells {V : List ParseSymbol} {ids : List ℕ} {xs : List ParseSymbol}
    (h : NumericParsePass.spells V ids xs) :
    ids.map (inverse V) = xs ∧ ∀ x ∈ xs, x ∈ V := by
  induction h with
  | nil => exact ⟨rfl, by simp⟩
  | cons h _ ih =>
    refine ⟨by simp [inverse, h, ← ih.1], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_of_getElem? h
    · exact ih.2 x hx

private theorem namesOf {R : ℕ} {V xs : List ParseSymbol}
    (hV : V.length < R) (h : ∀ x ∈ xs, x ∈ V) :
    Names R (index V) (inverse V) xs := by
  intro x hx
  have hm := h x hx
  exact ⟨(Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr hm)).trans_lt hV,
    by simp [index, inverse, List.getElem?_idxOf hm]⟩

private theorem rowReady {R q d tag H : ℕ} {ops : ℕ → FragmentPass}
    {V : List ParseSymbol} {X : List ℕ} {m : ℕ → ℕ}
    (h : Measured R q d tag H ops V X m) (hV : V.length < R)
    (j : ℕ) (hj : j < H) :
    ∃ a : Side, RowSource R q (rowAddress d j) (index V) (inverse V) (ops j)
      (symbols ops X j) a m ∧ depth a.tree ≤ 2 * Nat.clog 2 X.length := by
  obtain ⟨hl, hh, _⟩ := h.addresses
  obtain ⟨r, t, hr, hroot, hplane, hpop, hmode, hsound, hspell, htree⟩ := h.row j hj
  obtain ⟨hdepth, hword⟩ := encodeTable t hsound (inverse V)
  obtain ⟨he, hmem⟩ := decodeSpells hspell
  have hn := namesOf hV hmem
  have hlen : (flatten t).length = (symbols ops X j).length := by
    simpa using List.Forall₂.length_eq hspell
  have content := hword.trans he
  obtain ⟨hsize, hraw⟩ := layerShape ops X j
  refine ⟨⟨r, t.map SignatureArena.encode, inverse V⟩,
    ⟨by unfold rowAddress; omega, by unfold rowAddress; omega, ?_, hroot, hplane,
      hpop.trans hlen, hmode, content, ?_, hn⟩,
    hdepth.trans (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (hlen.le.trans hsize)))⟩
  · intro i
    simpa only [rowAddress, Nat.mul_zero, Nat.add_zero] using hr i
  · have hb : NativeContextRead.Budget R (index V) (symbols ops X j) := by
      refine ⟨hsize.trans_lt h.raw, by rw [hraw]; exact h.raw, fun x hx => (hn x hx).1, ?_⟩
      intro x hx y hy heq
      exact (hn x hx).2.symm.trans ((congrArg (inverse V) heq).trans (hn y hy).2)
    cases t with
    | none => exact trivial
    | some a =>
      rw [← content] at hb
      exact ⟨htree a rfl, hb⟩

private theorem topReady {R q d tag H : ℕ} {ops : ℕ → FragmentPass}
    {V : List ParseSymbol} {X : List ℕ} {m : ℕ → ℕ}
    (h : Measured R q d tag H ops V X m) (hV : V.length < R) :
    Terminal R q tag (index V) (inverse V) (symbols ops X H) m :=
  ⟨h.addresses.2.2.1, h.addresses.2.2.2, h.terminal.1, h.terminal.2.1,
    namesOf hV h.terminal.2.2⟩

/-- Pair the row sequences by their common pass number. Their binary
depths are bounded by twice the ceiling logarithm of the input lengths. -/
theorem directory {R q da db ta tb H : ℕ} {ops : ℕ → FragmentPass}
    {V : List ParseSymbol} {P T : List ℕ} {m : ℕ → ℕ}
    (hV : V.length < R) (hp : Measured R q da ta H ops V P m)
    (ht : Measured R q db tb H ops V T m) :
    ∃ rs : List Round, rs.length = H ∧
      Directory R q ta tb (index V) (inverse V) m da db
        (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rs ∧
      ∀ r ∈ rs, depth r.a.tree ≤ 2 * Nat.clog 2 P.length ∧
        depth r.b.tree ≤ 2 * Nat.clog 2 T.length := by
  suffices tail : ∀ n j : ℕ, j+n = H → ∃ rs : List Round, rs.length = n ∧
      Directory R q ta tb (index V) (inverse V) m (rowAddress da j) (rowAddress db j)
        (symbols ops P j) (symbols ops T j) rs ∧
      ∀ r ∈ rs, depth r.a.tree ≤ 2 * Nat.clog 2 P.length ∧
        depth r.b.tree ≤ 2 * Nat.clog 2 T.length from tail H 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro j hj
    have := show j = H from hj
    subst j
    exact ⟨[], rfl, ⟨topReady hp hV, topReady ht hV⟩, by simp⟩
  | succ n ih =>
    intro j hj
    obtain ⟨rs, hlen, hd, hbound⟩ := ih (j+1) (by omega)
    obtain ⟨a, ha, hda⟩ := rowReady hp hV j (by omega)
    obtain ⟨b, hb, hdb⟩ := rowReady ht hV j (by omega)
    refine ⟨⟨ops j, a, b⟩ :: rs, by simp [hlen], ⟨ha, hb, ?_⟩, ?_⟩
    · simpa only [rowAddress, Nat.mul_succ, Nat.add_assoc, symbols] using hd
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hda, hdb⟩
      · exact hbound r hr

private theorem depthScale {s n : ℕ} (hs : 1 ≤ s) (hn : n ≤ 4*s) :
    2 * Nat.clog 2 n ≤ 6 * Nat.clog 2 (s+1) := by
  have hp : 1 ≤ Nat.clog 2 (s+1) := Nat.clog_pos (by decide) (by omega)
  have hc : Nat.clog 2 n ≤ Nat.clog 2 (s+1) + 2 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.le_pow_clog (by decide : 1 < 2) (s+1)
    rw [pow_add]
    omega
  omega

theorem preparedInput {R q da db ta tb k H s C : ℕ} {ops : ℕ → FragmentPass}
    {V : List ParseSymbol} {P T : List ℕ} {κ : QKind} {u : NatState}
    (h : Prepared R q da db ta tb k H ops V P T κ u)
    (hs : 1 ≤ s) (hp : P.length ≤ 4*s) (ht : T.length ≤ 4*s)
    (hH : H ≤ C * Nat.clog 2 (s+1)) (hpaths : paths (ShortWindow.canEdit κ) k < R) :
    ∃ rs : List Round,
      Input R q da db ta tb k (index V) (inverse V) P T rs κ u ∧
      rs.length ≤ max 6 C * Nat.clog 2 (s+1) ∧
      ∀ r ∈ rs, depth r.a.tree ≤ max 6 C * Nat.clog 2 (s+1) ∧
        depth r.b.tree ≤ max 6 C * Nat.clog 2 (s+1) := by
  obtain ⟨rs, hlen, hd, hb⟩ := directory h.vocabulary h.pattern h.text
  obtain ⟨ha, ha', _⟩ := h.pattern.addresses
  obtain ⟨_, hb', _⟩ := h.text.addresses
  have hq := h.scratch
  have hscale := Nat.mul_le_mul_right (Nat.clog 2 (s+1)) (le_max_left 6 C)
  refine ⟨rs, ⟨by omega, hq, ⟨by omega, by omega, by omega, h.text.raw, hpaths⟩,
    h.shape, hd, by rw [hlen]; exact h.anchor, h.args, h.mode⟩,
    hlen.le.trans (hH.trans (Nat.mul_le_mul_right _ (le_max_right 6 C))), ?_⟩
  intro r hr
  exact ⟨(hb r hr).1.trans ((depthScale hs hp).trans hscale),
    (hb r hr).2.trans ((depthScale hs ht).trans hscale)⟩

end DynApproxIdx.Main.RelocatableWindow

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

open DynApproxIdx.Main.FlatIndex (isQuery wrap nextPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory)
open DynApproxIdx.Main.NativeRestrictedTrace (OperationResult)
open DynApproxIdx.Main.ReplayArray
private theorem windowRows {L : ℕ} (hL : 1 ≤ L)
    (rs : List NativeLiteralSliceEqual.Round)
    (hd : ∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ L ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ L) :
    NativeLiteralSliceEqual.work rs ≤ 918*L*rs.length + 12 := by
  induction rs with
  | nil => simp [NativeLiteralSliceEqual.work]
  | cons r rs ih =>
    have h := hd r (by simp)
    have h' := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    rw [NativeLiteralSliceEqual.work, List.length_cons, Nat.mul_succ (918*L) rs.length]
    omega

/-- Cost per candidate with the text and pattern directories already built.
The factor for Hamming is one. Only the edit search incurs the script factor. -/
private theorem windowCandidate {m k L : ℕ} (rs : List NativeLiteralSliceEqual.Round) (edit : Bool)
    (hL : 1 ≤ L) (hk : k ≤ L) (hm : Nat.clog 2 (m+1) ≤ L)
    (hr : rs.length ≤ L)
    (hd : ∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ L ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ L) :
    NativeApproximateStart.work m k rs edit + 14 ≤
      2000 * L^4 * NativeApproximatePath.paths edit k := by
  have h2 : L ≤ L^2 := Nat.le_pow (by decide)
  have h3 : L ≤ L^3 := Nat.le_pow (by decide)
  have h4 : L ≤ L^4 := Nat.le_pow (by decide)
  have hs : NativeLiteralSliceEqual.work rs + 14 ≤ 944 * L^2 := by
    have hw := windowRows hL rs hd
    have hb := Nat.mul_le_mul_left (918*L) hr
    rw [mul_assoc 918 L L, ← sq] at hb
    omega
  have hl : NativePersistentLCE.work m rs + 14 ≤ 961 * L^3 := by
    have hb := Nat.mul_le_mul hs hm
    rw [mul_assoc, ← pow_succ, show 2+1 = (3:ℕ) by decide] at hb
    unfold NativePersistentLCE.work
    omega
  have hp : NativeApproximatePath.work m k rs + 10 ≤ 1934 * L^4 := by
    have hb := Nat.mul_le_mul hl (show k+1 ≤ 2*L by omega)
    rw [show 961 * L^3 * (2*L) = 1922 * L^4 by ring] at hb
    unfold NativeApproximatePath.work
    omega
  have he : 1 ≤ NativeApproximatePath.paths edit k := by
    unfold NativeApproximatePath.paths
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact le_rfl
  have hb := Nat.mul_le_mul_right (NativeApproximatePath.paths edit k) hp
  have hle := Nat.le_mul_of_pos_right (L^4) he
  rw [mul_assoc] at hb
  unfold NativeApproximateStart.work
  rw [mul_assoc]
  omega

/-- Includes all script restarts, bounded output emission, compilation
and the final jump. The same estimate covers one-answer and all-answer modes. -/
private theorem windowTicks {m k L t D : ℕ} (rs : List NativeLiteralSliceEqual.Round)
    (κ : QKind) (hL : 1 ≤ L) (hk : k ≤ L) (hm : Nat.clog 2 (m+1) ≤ L)
    (hr : rs.length ≤ L)
    (hd : ∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ L ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ L)
    (ht : t ≤ D * RelocatableWindow.work m k rs κ + 1) :
    t ≤ (D * 10034 + 1) * (L^5 * 3^k) := by
  have hc := windowCandidate rs (ShortWindow.canEdit κ) hL hk hm hr hd
  have hp : NativeApproximatePath.paths (ShortWindow.canEdit κ) k ≤ 3^k := by
    unfold NativeApproximatePath.paths
    split
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (by decide)
  have hmul := Nat.mul_le_mul (show 4*k+1 ≤ 5*L by omega)
    (hc.trans (Nat.mul_le_mul_left _ hp))
  rw [show 5*L*(2000*L^4*3^k) = 10000*(L^5*3^k) by ring] at hmul
  have hbase : L ≤ L^5 * 3^k :=
    (Nat.le_pow (by decide : 0 < 5)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hw : RelocatableWindow.work m k rs κ ≤ 10034*(L^5*3^k) := by
    let x := NativeApproximateStart.work m k rs (ShortWindow.canEdit κ)
    change (4*k+1)*(x+15)+9+3*(4*k+1)+5 ≤ _
    rw [show (4*k+1)*(x+15)+9+3*(4*k+1)+5 = (4*k+1)*(x+14)+4*(4*k+1)+14 by ring]
    unfold x
    omega
  apply ht.trans
  rw [add_mul, one_mul, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (hL.trans hbase)

private theorem windowLog {s k : ℕ} (h : 2^k ≤ s) : (k:ℝ) ≤ Real.logb 2 s := by
  have hh : (2:ℝ)^k ≤ s := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hh
  rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hl

private theorem windowScale {k s m : ℕ} (C : ℕ) (hk : 1 ≤ k)
    (hs : 2^k ≤ s) (hm : m ≤ 4*s) :
    let N := (C+3) * Nat.clog 2 (s+1)
    1 ≤ N ∧ k ≤ N ∧ Nat.clog 2 (m+1) ≤ N ∧ C * Nat.clog 2 (s+1) ≤ N ∧
    (N:ℝ) ≤ (((C:ℝ)+3)*2) * Real.logb 2 s := by
  intro N
  have hsp : 0 < s := (Nat.pow_pos (by decide : 0 < 2)).trans_le hs
  have hl : 1 ≤ Nat.clog 2 (s+1) := Nat.clog_pos (by decide) (by omega)
  have he := Nat.le_pow_clog (by decide : 1 < 2) (s+1)
  have hk' : k ≤ Nat.clog 2 (s+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hs.trans ((Nat.le_succ s).trans he))
  have hm' : Nat.clog 2 (m+1) ≤ Nat.clog 2 (s+1) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  have hN : Nat.clog 2 (s+1) + 2 ≤ N := by unfold N; rw [add_mul]; omega
  refine ⟨by omega,by omega,by omega,Nat.mul_le_mul_right _ (by omega),?_⟩
  have hlog := windowLog (Nat.pow_log_le_self 2 hsp.ne')
  have hklog := windowLog hs
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc : Nat.clog 2 (s+1) ≤ Nat.log 2 s + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s)
  have hc' : (Nat.clog 2 (s+1) : ℝ) ≤ (Nat.log 2 s : ℝ) + 1 := by exact_mod_cast hc
  unfold N
  push_cast
  rw [mul_assoc ((C:ℝ)+3)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem windowFactor {k s : ℕ} {c : ℝ} (hc : 3 ≤ c) (hs : 2^k ≤ s) :
    (3:ℝ)^k ≤ c^k * (Real.logb 2 s)^k / (k.factorial:ℝ) := by
  have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hc k)
    (hf.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (windowLog hs) k))
    (Nat.cast_nonneg _) (pow_nonneg (by linarith) k)

private theorem windowCharge {k i : ℕ} {σ : List Op} {P : List ℕ} {κ : QKind}
    (ho : σ[i]? = some (.qry κ P)) : (P.length:ℝ) ≤ queryCharge k σ i := by
  cases κ <;> simp only [queryCharge, ho] <;> apply le_add_of_nonneg_right <;> positivity

private theorem windowLift {C D k s m t : ℕ} {c : ℝ}
    (rs : List NativeLiteralSliceEqual.Round) (κ : QKind) (hc : 3 ≤ c)
    (hk : 1 ≤ k) (hs : 2^k ≤ s) (hm : m ≤ 4*s)
    (hr : rs.length ≤ C * Nat.clog 2 (s+1))
    (hd : ∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ C * Nat.clog 2 (s+1) ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ C * Nat.clog 2 (s+1))
    (ht : t ≤ D * RelocatableWindow.work m k rs κ + 1) :
    let L := Real.logb 2 s
    let F := c^k * L^k / (k.factorial:ℝ)
    let B := ((D * 10034 + 1:ℕ):ℝ) * (((C:ℝ)+3)*2)^5
    (t:ℝ) ≤ B * F * L^5 := by
  intro L F B
  let N := (C+3)*Nat.clog 2 (s+1)
  obtain ⟨hl,hk',hm',hc',hL⟩ := windowScale C hk hs hm
  have h := windowTicks rs κ hl hk' hm' (hr.trans hc')
    (fun r hr => ⟨((hd r hr).1).trans hc', ((hd r hr).2).trans hc'⟩) ht
  have hb : (N:ℝ)^5 ≤ ((((C:ℝ)+3)*2)*L)^5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hL 5
  have hF : (3:ℝ)^k ≤ F := windowFactor hc hs
  calc
    (t:ℝ) ≤ ((D*10034+1:ℕ):ℝ) * ((N:ℝ)^5 * (3:ℝ)^k) := by exact_mod_cast h
    _ ≤ ((D*10034+1:ℕ):ℝ) * (((((C:ℝ)+3)*2)*L)^5 * F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb hF (by positivity)
        ((pow_nonneg (Nat.cast_nonneg _) _).trans hb)) (Nat.cast_nonneg _)
    _ = _ := by unfold B; ring

private theorem windowCombine {A M F L q : ℝ} {e s m t : ℕ}
    (hA : 0 < A) (hM : 0 ≤ M) (hF : 1 ≤ F) (hL : 1 ≤ L)
    (hs : 1 ≤ (s:ℝ)) (hq : (m:ℝ) ≤ q) (ht : (t:ℝ) ≤ M * F * L^5) :
    let B := A + 1224 + M
    A*s*F*L^e + ((200+1024*s:ℕ):ℝ) + t ≤ B*s*F*L^(max e 5) ∧
    ∀ p : ℕ, (p:ℝ) ≤ A*(F+m)*L^e →
      ((p+t:ℕ):ℝ) ≤ B*(F+q)*L^(max e 5) := by
  intro B
  have hf0 : 0 ≤ F := zero_le_one.trans hF
  have hl0 : 0 ≤ L := zero_le_one.trans hL
  have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq
  have he := pow_le_pow_right₀ hL (le_max_left e 5)
  have he5 := pow_le_pow_right₀ hL (le_max_right e 5)
  have hF' : 1 ≤ L^(max e 5) := one_le_pow₀ hL
  constructor
  · have hsF := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) s) hF
    have hsH := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg s) hf0) hF'
    have hbound : ((200+1024*s:ℕ):ℝ) ≤ 1224*s*F*L^(max e 5) := by
      push_cast
      linarith
    have htime : (t:ℝ) ≤ M*s*F*L^(max e 5) :=
      ht.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hs) hf0)
        he5 (pow_nonneg hl0 _) (by positivity))
    have hbase := mul_le_mul_of_nonneg_left he
      (show 0 ≤ A*s*F by positivity)
    exact (add_le_add (add_le_add hbase hbound) htime).trans (le_of_eq (by unfold B; ring))
  · intro p hp
    have htime : (t:ℝ) ≤ M*(F+q)*L^(max e 5) :=
      ht.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq0) hM)
        he5 (pow_nonneg hl0 _) (by positivity))
    have hprep : (p:ℝ) ≤ (A+1224)*(F+q)*L^(max e 5) :=
      hp.trans (mul_le_mul
        (mul_le_mul (by linarith) (add_le_add_right hq F) (by positivity) (by positivity))
        he (pow_nonneg hl0 _) (by positivity))
    rw [Nat.cast_add]
    exact (add_le_add hprep htime).trans (le_of_eq (by unfold B; ring))

/-- A fixed base and exponent work for every tail exponent. Preparation
time is charged only on successful runs. The space conclusion is unconditional. -/
theorem windowCost (A : ℝ) (C e : ℕ) (c : ℝ) (hA : 0 < A) (hc : 3 ≤ c) :
    ∃ B : ℝ, A ≤ B ∧ ∀ (k s i : ℕ) (σ : List Op) (P : List ℕ) (κ : QKind)
      (rs : List NativeLiteralSliceEqual.Round) (t : ℕ),
      1 ≤ k → 2^k ≤ s → P.length ≤ 4*s → σ[i]? = some (.qry κ P) →
      rs.length ≤ C * Nat.clog 2 (s+1) →
      (∀ r ∈ rs, NativeFragmentEndpoint.depth r.a.tree ≤ C * Nat.clog 2 (s+1) ∧
        NativeFragmentEndpoint.depth r.b.tree ≤ C * Nat.clog 2 (s+1)) →
      t ≤ (RelocatableWindow.program.emit.size+2) *
        RelocatableWindow.work P.length k rs κ + 1 →
      let L := Real.logb 2 s
      let F := c^k * L^k / (k.factorial:ℝ)
      A*s*F*L^e + ((200+1024*s:ℕ):ℝ) + t ≤ B*s*F*L^(max e 5) ∧
      ∀ p : ℕ, (p:ℝ) ≤ A*(F+P.length)*L^e →
        ((p+t:ℕ):ℝ) ≤ B*(F+queryCharge k σ i)*L^(max e 5) := by
  let D := RelocatableWindow.program.emit.size+2
  let M := ((D * 10034 + 1:ℕ):ℝ) * (((C:ℝ)+3)*2)^5
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  refine ⟨A+1224+M, by linarith, ?_⟩
  intro k s i σ P κ rs t hk hs hm ho hr hd ht L F
  have hF : 1 ≤ F := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (windowFactor hc hs)
  have hL : 1 ≤ L := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (windowLog hs)
  have hs' : 1 ≤ s := (Nat.one_le_pow _ 2 (by decide)).trans hs
  have ht' : (t:ℝ) ≤ M * F * L^5 := windowLift (D:=D) rs κ hc hk hs hm hr hd ht
  exact windowCombine hA hM hF hL (by exact_mod_cast hs' : 1 ≤ (s:ℝ))
    (windowCharge ho) ht'

end DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main

theorem solution : RelocatableWindow.Spec := by
  exact ⟨RelocatableWindow.physical, RelocatableWindow.preparedInput, IndexEntry.windowCost⟩

