-- Prove2me | solution 1 for DynApproxIdx.Main.small_threshold_window_handlers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T23:16:45.149752+00:00
-- url     : https://prove2.me/submissions/3748c3b3-5360-48e3-a458-31c7939ed3e3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d6.hex_ca.Thm_DynApproxIdx_Main_logged_index_attempts
import Theorems.hex_43.hex_90.Thm_DynApproxIdx_Main_replay_array_correct
import Theorems.hex_01.hex_6e.Thm_DynApproxIdx_Main_native_fallback_fits_bounded
import Theorems.hex_78.hex_13.Thm_DynApproxIdx_Main_IndexGeometry_maxLen_le_three_scale
import Theorems.hex_b4.hex_3c.Thm_DynApproxIdx_Main_native_raw_query_fixed_workspace
import Theorems.hex_c3.hex_28.Thm_DynApproxIdx_Main_native_command_fixed_store_space

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.ReplayArray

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

/-- The address reduction keeps writes to the replay array below the log and preserves
the scale in cell 129, independently of the values loaded from the log. -/
theorem replaySafe (s : ℕ) :
    CommandStoreFrame.Safe (fun m => m 129 = s) (Finset.range (200+4*s)) replay := by
  have pos (i : ℕ) (m : ℕ → ℕ) (hm : m 129 = s) :
      129 ≠ (addr i).eval m ∧ (addr i).eval m < 200+4*s := by
    change 129 ≠ 160 + m i % (4 * m 129 + 1) ∧ 160 + m i % (4 * m 129 + 1) < _
    rw [hm]
    have := Nat.mod_lt (m i) (by omega : 0 < 4*s+1)
    omega
  have store (m : ℕ → ℕ) (hm : m 129 = s) (a x : ℕ) (h : 129 ≠ a ∧ a < 200+4*s) :
      a < 200+4*s ∧ Function.update m a x 129 = s :=
    ⟨h.2, (Function.update_of_ne h.1 x m).trans hm⟩
  simp only [replay, replayLoop, replayItem, editCmd, insertCmd, eraseCmd, right, left,
    CommandStoreFrame.Safe, Finset.mem_range]
  repeat' constructor
  all_goals
    intro m hm
    first
    | rw [Function.update_of_ne (by decide)]; exact hm
    | apply store m hm; first
      | exact pos _ m hm
      | change (129 : ℕ) ≠ 131 ∧ 131 < 200+4*s
        omega

/-- A run ending at `y` with no earlier completion and at most `B` additional live cells. -/
def Route {w : ℕ} (R : Program) (η : ℕ → BitVec w) (x y : Config w) (B : ℕ) : Prop :=
  ∃ t, run R η x t = y ∧
    (∀ j < t, ¬IsCompleted R (run R η x j)) ∧
    ∀ j ≤ t, usedCells (run R η x j) ≤ usedCells x + (B : ℕ∞)

theorem Route.trans {w : ℕ} {R : Program} {η : ℕ → BitVec w} {x y z : Config w}
    {A B : ℕ} (h : Route R η x y A) (g : Route R η y z B) : Route R η x z (A+B) := by
  obtain ⟨t, hxy, hx, sx⟩ := h
  obtain ⟨u, hyz, hy, sy⟩ := g
  have hrun (j : ℕ) : run R η x (t+j) = run R η y j := by
    rw [Nat.add_comm, run, Function.iterate_add_apply, ← hxy]
    rfl
  refine ⟨t+u, (hrun u).trans hyz, ?_, ?_⟩
  · intro j hj
    by_cases hjt : j < t
    · exact hx j hjt
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hjt), hrun]
      exact hy _ (by omega)
  · intro j hj
    by_cases hjt : j ≤ t
    · exact (sx j hjt).trans (add_le_add_right (ENat.natCast_le_natCast.mpr
        (Nat.le_add_right A B)) _)
    · have hsy := sx t le_rfl
      rw [hxy] at hsy
      rw [← Nat.add_sub_of_le (by omega : t ≤ j), hrun, Nat.cast_add, ← add_assoc]
      exact (sy _ (by omega)).trans (add_le_add_left hsy _)

theorem Route.jump {w : ℕ} {R : Program} {η : ℕ → BitVec w} {x : Config w} {pc entry : ℕ}
    (h : x.pc = pc) (inst : R[pc]? = some (.jmp entry)) :
    Route R η x {x with pc := entry} 0 := by
  have hj : R[x.pc]? = some (.jmp entry) := h.symm ▸ inst
  have hstep : run R η x 1 = {x with pc := entry} := by
    change step R η x = _
    rw [step, hj]
  refine ⟨1, hstep, ?_, ?_⟩
  · intro j hj1
    have := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hj1)
    subst j
    change ¬ IsCompleted R x
    rintro ⟨⟨a, ha⟩, _⟩
    rw [hj] at ha
    cases ha
  · intro j hj1
    rw [Nat.cast_zero, add_zero]
    interval_cases j
    · exact le_rfl
    · rw [hstep]
      exact le_rfl

theorem reserveReplay {A F H q : ℝ} {s : ℕ} (hA : 0 < A) (hs : 2 ≤ s)
    (hF : 1 ≤ F) (hH : 1 ≤ H) (hq : 0 ≤ q) :
    let B := A + FixedScaleDispatch.overhead + 500
    let S := B*s*F*H
    (FixedScaleDispatch.overhead : ℝ) ≤ S ∧
      A*s*F*H + ((128 + (200+4*s) + 136 : ℕ) : ℝ) ≤ S ∧
      A*(F+q)*H ≤ B*(F+q)*H := by
  intro B S
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have ho : (0 : ℝ) ≤ FixedScaleDispatch.overhead := Nat.cast_nonneg _
  have hB : A ≤ B := by unfold B; linarith
  have hB0 := hA.le.trans hB
  have hB' : B * s ≤ S :=
    (le_mul_of_one_le_right (mul_nonneg hB0 (Nat.cast_nonneg _)) hF).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hB0 (Nat.cast_nonneg _)) hF0) hH)
  refine ⟨?_, ?_, ?_⟩
  · have hb : (FixedScaleDispatch.overhead : ℝ) ≤ B := by unfold B; linarith
    exact hb.trans ((le_mul_of_one_le_right hB0 hs1).trans hB')
  · have hsf := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) s) hF
    have hsfh := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hF0) hH
    have hnon := mul_nonneg (mul_nonneg (mul_nonneg ho (Nat.cast_nonneg s)) hF0) hH0
    unfold S B
    push_cast
    linarith
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (add_nonneg hF0 hq)) hH0

theorem capReplay {s sc : ℕ} (hs : 2 ≤ s) (hsc : s ≤ sc) :
    200+24*s < cap sc := by
  have hpow : 5^7 ≤ (sc+3)^7 := Nat.pow_le_pow_left (by omega) _
  calc
    200+24*s < 5^7 * (sc+3) := by omega
    _ ≤ (sc+3)^7 * (sc+3) := Nat.mul_le_mul_right _ hpow
    _ = cap sc := by unfold cap; rw [← pow_succ]

theorem actualHistory (k s : ℕ) (σ : List Op) (w d : ℕ) (hk : 1 ≤ k)
    (hseq : RestrictedSeq k s σ) (hd : NativeFallbackFits.fallbackWidth ≤ d)
    (hw : d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (i : ℕ) (hi : i ≤ σ.length) :
    let sc := s + maxLen k σ + maxWord σ
    let es := NativeDirectFixedScaleInvariant.editHistory σ i
    es.length ≤ 4*s ∧ History (cap sc) es (textAt σ i) ∧ (∀ x ∈ textAt σ i, x < cap sc) := by
  let sc := s + maxLen k σ + maxWord σ
  have hc : sc < cap sc :=
    lt_of_lt_of_le (by omega : sc < sc + 3) (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  refine ⟨(List.length_filter_le _ _).trans ((List.length_take_le i σ).trans
    (hi.trans hseq.2.2.1)), ?_⟩
  induction i with
  | zero => exact ⟨.empty, by simp [textAt]⟩
  | succ i ih =>
    obtain ⟨hist, _⟩ := ih (by omega)
    obtain ⟨o, ho⟩ : ∃ o, σ[i]? = some o := ⟨_, List.getElem?_eq_getElem hi⟩
    have fits := native_fallback_fits_bounded k s σ w d hk hseq hd hw i o ho
    have letters : ∀ x ∈ textAt σ (i+1), x < cap sc :=
      fun x hx => lt_of_le_of_lt (fits.letters x hx) hc
    refine ⟨?_, letters⟩
    have step : textAt σ (i+1) = o.apply (textAt σ i) := by
      simp [textAt, List.take_add_one, ho, List.foldl_append]
    rw [step] at letters ⊢
    have valid := fits.valid
    unfold NativeDirectFixedScaleInvariant.editHistory
    rw [List.take_add_one, ho, List.filter_append]
    cases o with
    | ins p x =>
      exact .ins hist valid (letters x (by simp [Op.apply]))
    | del p => exact .del hist valid
    | qry κ P =>
      simp [NativeDirectFixedScaleInvariant.isEdit, Op.apply]
      exact hist

theorem finishRecovery {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {I : ℕ → Config w → Prop} {bad good : Prop} {re : Config w → Prop}
    {i k t D : ℕ} {T : List ℕ} {o : Op} {S S' B : ℝ} {z y : Config w} {out : List ℕ}
    (hbad : ¬good)
    (hn : ∀ j < t, ¬IsCompleted R (run R η z j))
    (hs : ∀ j ≤ t, LeReal (usedCells (run R η z j)) S)
    (hS : S + D ≤ S')
    (r : Route R η (run R η z t) y D)
    (hc : IsCompleted R y) (hi : I (i+1) y)
    (ho : y.output = z.output ++ out) (ha : OperationResult k T o out) :
    Step R η I bad good re i k T o S' B z := by
  obtain ⟨u, hy, hn', hs'⟩ := r
  have splitRun (j : ℕ) : run R η z (j+t) = run R η (run R η z t) j :=
    Function.iterate_add_apply _ _ _ _
  refine ⟨u+t, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j < t
    · exact hn j h
    rw [show j = j-t+t by omega, splitRun]
    exact hn' _ (by omega)
  · intro j hj
    by_cases h : j ≤ t
    · obtain ⟨m, hm, hms⟩ := hs j h
      exact ⟨m, hm, hms.trans ((le_add_of_nonneg_right (Nat.cast_nonneg D)).trans hS)⟩
    rw [show j = j-t+t by omega, splitRun]
    have bound := hs' (j-t) (by omega)
    obtain ⟨m, hm, hms⟩ := hs t le_rfl
    rw [hm, ← Nat.cast_add] at bound
    generalize usedCells (run R η (run R η z t) (j-t)) = n at bound ⊢
    lift n to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) bound
    have hnm : n ≤ m + D := ENat.natCast_le_natCast.mp bound
    refine ⟨n, rfl, le_trans ?_ hS⟩
    exact le_trans (by exact_mod_cast hnm : (n : ℝ) ≤ ↑m + ↑D) (add_le_add_left hms _)
  · rw [splitRun, hy]
    exact Or.inl ⟨out, hc, hi, ho, ha, fun hg => (hbad hg).elim⟩

section RecoveryLayout

private theorem codeLength (x : Block) (pc : ℕ) : (x.code pc).length = x.size := by
  induction x generalizing pc <;>
    simp_all only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem splitCode {R a b : Program} {pc : ℕ} (h : At R pc (a ++ b)) :
    At R pc a ∧ At R (pc + a.length) b := by
  constructor
  · intro i hi
    exact (h i (by rw [List.length_append]; omega)).trans (List.getElem?_append_left hi)
  · intro i hi
    rw [Nat.add_assoc, h (a.length + i) (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem atHead {R : Program} {pc : ℕ} {op : Instr}
    (h : At R pc [op]) : R[pc]? = some op :=
  h 0 (Nat.zero_lt_succ 0)

open DynApproxIdx.Main.FixedScaleDispatch (commitPc frontPc machine routine decode increment)
open DynApproxIdx.Main.NativeInstallUpdateHandlers (updates goodEntry)
open DynApproxIdx.Main.NativeFallbackGate (accepted)

private theorem dispatchLayout (l p : ℕ) (u q : ℕ → Program) :
    let entry := startPc l p
    let edit := endPc entry
    let ask := edit + (u edit).length
    let R := machine l p u q
    R[entry]? = some (.read 0) ∧ At R edit (u edit) ∧ At R ask (q ask) := by
  let entry := startPc l p
  let edit := endPc entry
  let ask := edit + (u edit).length
  let init := (FixedScaleController.initProgram l p).emit
  let pre := init.code 0 ++ routine entry edit ask
  have hlen : pre.length = edit := by
    have front : (directQueryFront (frontPc entry) ask).length = 34 := rfl
    simp only [pre, routine, List.length_append, List.length_cons, List.length_nil,
      codeLength, front]
    change entry + _ = endPc entry
    simp only [endPc, commitPc, frontPc]
    omega
  have hall : At (machine l p u q) 0 (pre ++ u edit ++ q ask) := by
    intro i _
    rw [Nat.zero_add]
    rfl
  obtain ⟨hl, hq⟩ := splitCode hall
  obtain ⟨hp, hu⟩ := splitCode hl
  rw [Nat.zero_add, hlen] at hu
  rw [Nat.zero_add, List.length_append, hlen] at hq
  refine ⟨?_, hu, hq⟩
  have hr := (splitCode hp).2
  rw [Nat.zero_add, codeLength] at hr
  have hd := (splitCode (splitCode (splitCode (splitCode hr).1).1).1).1
  simp only [decode, Cmd.emit, Block.code, Prim.instr] at hd
  exact atHead (splitCode hd).1

private theorem gateLayout {R good tail : Program} {pc reject : ℕ}
    (h : At R pc (NativeFallbackGate.code flagCell pc reject ++ good ++ tail)) :
    At R (accepted flagCell pc) good := by
  have ha := (splitCode (splitCode h).1).2
  rw [NativeFallbackGate.code, List.length_append, codeLength, ← Nat.add_assoc] at ha
  exact ha

private theorem slotLayout (l p : ℕ) (ed qu : ℕ → Program) :
    let entry := startPc l p
    let edit := goodEntry (endPc entry)
    let ask := accepted flagCell (hardPc l p ed)
    let R := machineOf l p ed qu
    R[entry]? = some (.read 0) ∧ At R edit (ed edit) ∧ At R ask (qu ask) := by
  obtain ⟨hr, hu, hq⟩ := dispatchLayout l p
    (updates (commitPc (startPc l p)) ed)
    (fun hard => NativeFixedScaleResidualHandler.handler NativeFallbackEditFrame.base hard
      (commitPc (startPc l p)) qu)
  exact ⟨hr, gateLayout hu, gateLayout (splitCode hq).1⟩

private theorem wrappedTail {R : Program} {entry pc : ℕ} {small : ℕ → Program}
    (h : At R pc (wrap true entry small pc)) :
    At R (nextPc true entry pc) (small (nextPc true entry pc)) := by
  have ht := (splitCode h).2
  rw [List.length_append, ← Nat.add_assoc] at ht
  exact ht

private theorem recoveryParts {R : Program} {entry dst : ℕ}
    (h : At R dst (recovery entry dst)) :
    At R dst (restore.emit.code dst) ∧
    At R (searchPc dst) (NativeRawSearch.program.emit.code (searchPc dst)) ∧
    R[searchPc dst + NativeRawSearch.program.emit.size]? = some (.jmp entry) := by
  obtain ⟨hb, hj⟩ := splitCode h
  obtain ⟨hr, hs⟩ := splitCode hb
  rw [codeLength] at hs
  rw [List.length_append, codeLength, codeLength, ← Nat.add_assoc] at hj
  exact ⟨hr, hs, atHead hj⟩

/-- After the guarded block and the fast query, the machine contains the recovery
program, the raw search and a jump back to the dispatcher's first read. -/
theorem recoveryLayout (l p : ℕ) (ed qu : ℕ → Program) (κ : QKind) (P : List ℕ) :
    let entry := startPc l p
    let edit := wrap false entry ed
    let query := wrap true entry (extend entry qu)
    let R := machineOf l p edit query
    let pc := nextPc true entry (slotPc l p edit (.qry κ P))
    let dst := pc + (qu pc).length
    R[entry]? = some (.read 0) ∧ At R dst (restore.emit.code dst) ∧
    At R (searchPc dst) (NativeRawSearch.program.emit.code (searchPc dst)) ∧
    R[searchPc dst + NativeRawSearch.program.emit.size]? = some (.jmp entry) := by
  obtain ⟨hr, _, hq⟩ := slotLayout l p
    (wrap false (startPc l p) ed)
    (wrap true (startPc l p) (extend (startPc l p) qu))
  exact ⟨hr, recoveryParts (splitCode (wrappedTail hq)).2⟩

end RecoveryLayout

theorem physicalSearch {w : ℕ} (R : Program) (η : ℕ → BitVec w) (x : Config w)
    (sc pc entry s k : ℕ) (P T : List ℕ) (κ : QKind)
    (he : x.pc = pc) (hi : x.input = [])
    (hr : 200+24*s < cap sc) (hm : P.length ≤ 4*s) (hk : k < cap sc)
    (hpaths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k < cap sc)
    (ready : NativeRawApproximateStart.Ready (cap sc) (161+4*s+P.length) (161+4*s) 160
      P T (ShortWindow.canEdit κ) (observe x))
    (args : NativeRawSearch.Args (observe x) k P.length T.length (reportingKind κ))
    (wide : 8*(NativeRawSearch.program.degree+1)*Nat.clog 2 (sc+3) ≤ w)
    (hc : At R pc (NativeRawSearch.program.emit.code pc))
    (hj : R[pc+NativeRawSearch.program.emit.size]? = some (.jmp entry))
    (hread : R[entry]? = some (.read 0)) :
    ∃ (y : Config w) (out : List ℕ), Route R η x y 136 ∧ IsCompleted R y ∧
      y.pc = entry ∧ y.input = [] ∧ y.coinPos = x.coinPos ∧ y.output = x.output ++ out ∧
      AnswerOK k P T out κ ∧ ∀ j, 128 ≤ j → (j < 160 ∨ 200+8*s ≤ j) → y.mem j = x.mem j := by
  have hx : Matches (observe x) (view x) := ⟨fun _ _ => rfl, rfl, rfl⟩
  obtain ⟨t, out, _, ans, hpc, hin, hout, hfirst, frame⟩ :=
    native_raw_query_fixed_workspace sc w (161+4*s+P.length) (161+4*s) 160 k P T κ
      (observe x) (by omega) (by omega) hk hpaths ready args wide R η pc x he hc hx
  let d := run R η x t
  have prefixRun : Route R η x d 136 := by
    refine ⟨t, rfl, hfirst, ?_⟩
    intro j hj
    simpa using (frame j hj).2.2
  have exitRun : Route R η d {d with pc := entry} 0 := Route.jump hpc hj
  have empty : d.input = [] := hin.trans hi
  refine ⟨{d with pc := entry}, out, prefixRun.trans exitRun, ⟨⟨0, hread⟩, empty⟩,
    rfl, empty, (frame t le_rfl).1, hout, ans, ?_⟩
  intro j hj outside
  apply (frame t le_rfl).2.1 j hj
  simp only [NativeRawSearchSpace.workspace, Finset.mem_Ico]
  omega

private theorem restoreRun {w : ℕ} (rep : ReplaySpec)
    (R : Program) (η : ℕ → BitVec w) (y : Config w)
    (sc pc s k i : ℕ) (σ : List Op) (P : List ℕ) (κ : QKind) (img : Image w)
    (pend : Pending img s k i σ P κ y)
    (hr : 200+24*s < cap sc) (he : (editHistory σ i).length ≤ 4*s)
    (hh : History (cap sc) (editHistory σ i) (textAt σ i))
    (hn : (textAt σ i).length ≤ 4*s) (hnext : textAt σ (i+1) = textAt σ i)
    (hx : ∀ x ∈ textAt σ i, x < cap sc) (hp : ∀ x ∈ P, x < cap sc)
    (wide : 8*(restore.degree+1)*Nat.clog 2 (sc+3) ≤ w)
    (hy : y.pc = pc) (hc : At R pc (restore.emit.code pc)) :
    ∃ x, Route R η y x (128 + (200+4*s)) ∧ x.pc = searchPc pc ∧
      x.input = [] ∧ x.output = y.output ∧ x.coinPos = y.coinPos ∧
      (∀ j, 128 ≤ j → (j < 160 ∨ 200+8*s ≤ j) → x.mem j = y.mem j) ∧
      NativeRawApproximateStart.Ready (cap sc) (161+4*s+P.length) (161+4*s) 160
        P (textAt σ i) (ShortWindow.canEdit κ) (observe x) ∧
      NativeRawSearch.Args (observe x) k P.length (textAt σ i).length (reportingKind κ) := by
  obtain ⟨yi,hdr,lg,pat,h0,h1,h2,h16,h17,h31,h37,h51,_⟩ := pend
  obtain ⟨n,v,ev,vi,vo,vl,vt,vf⟩ := rep.2 (cap sc) s _ _ (observe y) hr he hh lg
  have v51 := (vf 51 (by omega)).trans h51
  let d := v.put 4 (v.mem 51)
  have last : BEval (cap sc) (.set 4 (reg 51)) v 1 d := by
    apply Executes.set
    change Outside 64 51 ∧ v.mem 51 < cap sc
    rw [v51]
    exact ⟨Or.inl (by decide),by split <;> omega⟩
  have safe : CommandStoreFrame.Safe (fun m => m 129 = s) (Finset.range (200+4*s)) restore := by
    refine ⟨replaySafe s,?_⟩
    intro m hm
    rw [Function.update_of_ne (by decide : (129:ℕ) ≠ 4)]
    exact hm
  have room : restore.room := by
    refine ⟨rep.1,?_⟩
    simp [Cmd.room,Expr.need]
  have init : Matches (observe y) (view y) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨t,_,pc',ok,_,pre,space⟩ := native_command_fixed_store_space restore sc w
    (fun m => m 129 = s) (Finset.range (200+4*s)) (observe y) d (n+1)
    lg.1 safe room wide (.seq ev last) R η pc y hy hc init
  let x := run R η y t
  have read (j : ℕ) (hj : Outside 64 j) (ne : j ≠ 4) : (observe x).mem j = v.mem j :=
    (ok.mem j hj).trans (Function.update_of_ne ne _ _)
  have low (j : ℕ) (hj : j < 4 ∨ j = 16 ∨ j = 17 ∨ j = 31 ∨ j = 37) :
      (observe x).mem j = (observe y).mem j :=
    (read j (Or.inl (by omega)) (by omega)).trans (vf j (by omega))
  have arr (j : ℕ) (hj : 128 ≤ j) (ne : j ≠ 131) (free : j < 160 ∨ 160+4*s+1 ≤ j) :
      (observe x).mem j = (observe y).mem j :=
    (read j (Or.inr hj) (by omega)).trans (vf j (by omega))
  refine ⟨x, ⟨t,rfl,fun j hj => (pre j hj).2.2,?_⟩,pc',ok.input.trans (vi.trans yi),
    ok.output.trans vo,(space t le_rfl).1,?_,?_,?_⟩
  · intro j hj
    simpa only [Finset.card_range] using (space j hj).2.2
  · intro j hj free
    apply BitVec.eq_of_toNat_eq
    by_cases h : j = 131
    · subst j
      rw [hnext] at hdr
      exact (read 131 (Or.inr (by decide)) (by decide)).trans (vl.trans hdr.2.1.symm)
    exact arr j hj h (by omega)
  · refine ⟨⟨(low 16 (by omega)).trans h16,(low 17 (by omega)).trans h17,
      (low 31 (by omega)).trans h31,by omega,by omega,le_rfl,by omega,hp,hx,?_,?_⟩,
      (low 37 (by omega)).trans h37⟩
    · intro j hj
      exact (arr (161+4*s+j) (by omega) (by omega) (by omega)).trans (pat j hj)
    · intro j hj
      exact (read (160+j) (Or.inr (by omega)) (by omega)).trans (vt j hj)
  · refine ⟨(low 0 (by omega)).trans h0,(low 1 (by omega)).trans h1,(low 2 (by omega)).trans h2,?_⟩
    exact (ok.mem 4 (Or.inl (by decide))).trans (by simp [d,NatState.put,v51])

private theorem scale {c : ℝ} {k s : ℕ} (hc : 1 < c) (hk : 1 ≤ k) (hks : 2^k ≤ s) :
    1 ≤ Real.logb 2 s ∧ 1 ≤ c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ) := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^k) hks)
  have hL : (k : ℝ) ≤ Real.logb 2 s := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) sp).2
    rw [Real.rpow_natCast]
    exact_mod_cast hks
  have h1 : (1 : ℝ) ≤ Real.logb 2 s := le_trans (by exact_mod_cast hk) hL
  refine ⟨h1, (one_le_div (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).2 ?_⟩
  calc
    (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s)^k := pow_le_pow_left₀ (by positivity) hL k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem chargePos (k : ℕ) (σ : List Op) (i : ℕ) : 0 ≤ queryCharge k σ i := by
  unfold queryCharge
  split
  · split <;> positivity
  · exact le_rfl

private theorem residual {k n : ℕ} {P : List ℕ} {κ : QKind}
    (h : directCount k n P.length κ = none) : P.length ≤ n+k := by
  cases κ <;> simp [directCount] at h <;> split_ifs at h <;> simp_all <;> omega

private def widthNeeded : ℕ := max NativeFallbackFits.fallbackWidth
  (max (8*(restore.degree+1)) (8*(NativeRawSearch.program.degree+1)))

private theorem widen {x : ℕ∞} {A B : ℝ} (h : LeReal x A) (le : A ≤ B) :
    LeReal x B := by
  obtain ⟨m,hm,ha⟩ := h
  exact ⟨m,hm,ha.trans le⟩

private theorem restart {w s k i entry sc M X E N C : ℕ} {σ : List Op}
    {img : Image w} {y : Config w} {bad : Prop}
    (κ : QKind) (P : List ℕ) (u : Config w)
    (pend : Pending img s k i σ P κ y)
    (up : u.pc = entry) (ui : u.input = []) (uc : u.coinPos = y.coinPos)
    (h : ∀ j, 128 ≤ j → (j < 160 ∨ 200+8*s ≤ j) → u.mem j = y.mem j) :
    Invariant (combined img bad sc M X E N C) σ k entry (i+1) u := by
  obtain ⟨_,hdr,_,_,_,_,_,_,_,_,_,_,mem⟩ := pend
  refine ⟨up,ui,?_,Or.inl ?_⟩
  · have eq (j) (hj : 128 ≤ j) (hb : j < 160) := congrArg BitVec.toNat (h j hj (Or.inl hb))
    exact ⟨(eq 128 le_rfl (by decide)).trans hdr.1,
      (eq 131 (by decide) (by decide)).trans hdr.2.1,(eq 130 (by decide) (by decide)).trans hdr.2.2⟩
  · rw [uc]
    exact mem u.mem h

set_option maxHeartbeats 3200000 in
theorem installRecovery {c a A : ℝ} {e l p d : ℕ} {ed qu : ℕ → Program}
    (hc : 192 ≤ c) (rep : ReplaySpec) (core : Core c e a l p ed qu A d) :
    FlatIndex.Small c e a l p ed (extend (startPc l p) qu) (A + overhead + 500)
      (max d widthNeeded) := by
  obtain ⟨hA,fast⟩ := core
  refine ⟨by positivity,?_⟩
  intro k hk s σ hseq low w hw
  let entry := startPc l p
  let edit := wrap false entry ed
  let query := wrap true entry (extend entry qu)
  let R := machineOf l p edit query
  let L := Real.logb 2 s
  let F := c^k * L^k / (Nat.factorial k : ℝ)
  let B := A + overhead + 500
  let S := B*s*F*L^e
  let sc := s + maxLen k σ + maxWord σ
  have sm : d*Nat.clog 2 (sc+3) ≤ w := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hw
  obtain ⟨fault,img,tail,stable,init,flag,act⟩ := fast k hk s σ hseq low w sm
  have large : widthNeeded * Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) hw
  have fd : NativeFallbackFits.fallbackWidth ≤ widthNeeded := le_max_left _ _
  have wr : 8*(restore.degree+1)*Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))) large
  have ws : 8*(NativeRawSearch.program.degree+1)*Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))) large
  have h2 := hseq.2.1
  have hks : k < s := (show k < 2 ^ k from Nat.lt_two_pow_self).trans_le h2
  have hs : 2 ≤ s := by omega
  have hr := capReplay hs (show s ≤ sc by unfold sc; omega)
  have length : maxLen k σ+k+1 ≤ 4*s+1 := by
    have := IndexGeometry.maxLen_le_three_scale k s σ hseq
    omega
  obtain ⟨hL,hF⟩ := scale (by linarith : 1 < c) hk h2
  have hH : 1 ≤ L^e := one_le_pow₀ hL
  have pad := reserveReplay hA hs hF hH (le_refl (0:ℝ))
  have sp : A*s*F*L^e ≤ S :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) pad.2.1
  refine ⟨0,0,overhead,fault,img,?_,le_rfl,tail,stable,init,flag,?_⟩
  · simp only [Nat.mul_zero,Nat.zero_add]
    exact pad.1
  intro η i o v hi hv
  obtain ⟨cell,act'⟩ := act η i o v hi hv
  refine ⟨widen cell sp,?_⟩
  intro u hd coin hn z hz
  obtain ⟨t,pre,space,result⟩ := act' u hd coin hn z hz
  rcases result with ⟨out,done,inv,ho,hans,ht⟩ | ⟨κ,P,rfl,bad,out,hpc,pend⟩
  · refine ⟨t,pre,fun j hj => widen (space j hj) sp,
      Or.inl ⟨out,done,⟨inv.1,inv.2.1,inv.2.2.1,Or.inl inv.2.2.2⟩,ho,hans,?_⟩⟩
    intro good
    exact (ht good).trans (reserveReplay hA hs hF hH (chargePos k σ i)).2.2
  · have fit := native_fallback_fits_bounded k s σ w widthNeeded hk hseq fd large i _ hi
    obtain ⟨he,hist,hx⟩ := actualHistory k s σ w widthNeeded hk hseq fd large i fit.index.2.1.le
    have ht := Nat.le_of_lt_succ (fit.lengths.1.trans_le length)
    obtain ⟨hp,hpaths,limit⟩ := fit.query κ P rfl
    have hm := Nat.le_of_lt_succ ((limit (residual (hn κ P rfl))).trans_le length)
    have hnext : textAt σ (i+1) = textAt σ i := by
      simp [textAt,List.take_add_one,hi,List.foldl_append,Op.apply]
    obtain ⟨hread,hc,hsearch,hj⟩ := recoveryLayout l p ed qu κ P
    let y := run R η z t
    obtain ⟨x,route,xpc,xi,xo,xc,xf,ready,args⟩ :=
      restoreRun rep R η y sc _ s k i σ P κ (img η) pend hr he hist ht hnext hx hp wr hpc hc
    obtain ⟨b,ans,finalRun,done,bpc,bi,bc,bo,ansOK,bf⟩ := physicalSearch R η x
      sc _ entry s k P (textAt σ i) κ xpc xi hr hm fit.threshold.1 hpaths ready args
      ws hsearch hj hread
    refine finishRecovery (fun good => good bad) pre space pad.2.1
      (route.trans finalRun) done ?_ ?_ ansOK
    · exact restart κ P b pend bpc bi (bc.trans xc) (fun j hj g => (bf j hj g).trans (xf j hj g))
    · exact bo.trans (congrArg (fun r => r ++ ans) (xo.trans out))

end DynApproxIdx.Main.ReplayArray

open DynApproxIdx.Main.ReplayArray

theorem solution : FlatIndex.SmallSpec := by
  obtain ⟨c,hc,e,H⟩ := logged_index_attempts
  refine ⟨c,hc,e,?_⟩
  intro a ha
  obtain ⟨l,p,ed,qu,A,d,h⟩ := H a ha
  exact ⟨l,p,ed,_,_,_,installRecovery hc replay_array_correct h⟩
