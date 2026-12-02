-- Prove2me | solution 1 for GL2QFT.Circuits.coherentTrials_batchPrinter
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T17:17:47.382785+00:00
-- url     : https://prove2.me/submissions/545905ac-87a3-4c45-b5f4-1ed3b9d78019

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling GL2QFT.Circuits.TrialBatch ShorCleanCodesRL ShorCleanSemanticsRL


namespace TrialBatchPrinter
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

-- The shift transducer and its correctness proof come from the mission's
-- accepted left-frame construction (21aff624-ebec-4fa3-b807-0dcfd5ddf4fa).
private def takeWhileTrueT : Transducer where
  Q := Bool
  initial := true
  next q b := (q && b, if q && b then [true] else [])
  finish _ := []

private lemma takeWhileTrueT_false (xs : List Bool) : takeWhileTrueT.run false xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [] ++ takeWhileTrueT.run false xs = []
      rw [ih]; rfl

private lemma takeWhileTrueT_run (xs : List Bool) :
    takeWhileTrueT.run true xs = xs.takeWhile id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · change [] ++ takeWhileTrueT.run false xs = (false :: xs).takeWhile id
        rw [takeWhileTrueT_false]
        simp
      · change [true] ++ takeWhileTrueT.run true xs = (true :: xs).takeWhile id
        rw [ih]
        simp

private lemma takeWhile_encNat (n : ℕ) :
    (encNat n).takeWhile id = List.replicate n true := by
  induction n with
  | zero => simp [encNat]
  | succ n _ => simp [encNat, List.replicate_succ]

private def toEncodedBoolListT : Transducer where
  Q := Unit
  initial := ()
  next _ b := ((), [true, b, false])
  finish _ := []

private lemma toEncodedBoolListT_run (xs : List Bool) :
    toEncodedBoolListT.run () xs = encodeList encodeBool xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [true, b, false] ++ toEncodedBoolListT.run () xs = quote (encodeBool b) ++ encodeList encodeBool xs
      rw [ih]
      simp [encodeBool, quote]

private def encFin12 (p : Fin 12) : List Bool := List.replicate p.val true ++ [false]

private lemma encFin12_injective : Function.Injective encFin12 := by
  intro a b h
  have hl := congrArg List.length h
  simp only [encFin12, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at hl
  exact Fin.ext (by omega)

private lemma encFin12_length (p : Fin 12) : (encFin12 p).length ≤ 12 := by
  simp only [encFin12, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private def frameNext (x : Fin 12 × Bool) : Fin 12 :=
  match x.1.val, x.2 with
  | 0, true => 1
  | 0, false => 2
  | 1, true => 1
  | 1, false => 2
  | 2, true => 2
  | 2, false => 3
  | 3, true => 4
  | 3, false => 8
  | 4, true => 5
  | 4, false => 8
  | 5, true => 6
  | 5, false => 8
  | 6, true => 7
  | 6, false => 8
  | 7, true => 7
  | 7, false => 10
  | 8, true => 9
  | 8, false => 3
  | 9, true => 9
  | 9, false => 3
  | 10, true => 11
  | 10, false => 8
  | 11, true => 11
  | 11, false => 8
  | _, _ => 0

private def frameShouldShift (p : Fin 12) : Bool :=
  p == 0 || p == 8 || p == 10

private abbrev FrameAcc := Fin 12 × (List Bool × List Bool)

private abbrev ebFrame : FrameAcc → List Bool :=
  encodePair encFin12 (encodePair (id : Str → Str) (id : Str → Str))

private def frameStep (x : FrameAcc × Bool) : FrameAcc :=
  let s := x.1
  let b := x.2
  (frameNext (s.1, b), (s.2.1, b :: (if frameShouldShift s.1 then s.2.1 ++ s.2.2 else s.2.2)))

private noncomputable def frameStepProgram :
    PolyProgram (encodePair ebFrame encodeBool) ebFrame frameStep := by
  let ps := PolyProgram.fst ebFrame encodeBool
  let pb := PolyProgram.snd ebFrame encodeBool
  let pp := ps.comp (PolyProgram.fst encFin12 (encodePair (id : Str → Str) (id : Str → Str)))
  let pro := ps.comp (PolyProgram.snd encFin12 (encodePair (id : Str → Str) (id : Str → Str)))
  let pr := pro.comp (PolyProgram.fst (id : Str → Str) (id : Str → Str))
  let po := pro.comp (PolyProgram.snd (id : Str → Str) (id : Str → Str))
  let nextP := (pp.fanout pb).comp
    (PolyProgram.boolFunction (encodePair encFin12 encodeBool) encFin12 frameNext
      (encodePair_injective encFin12_injective encodeBool_injective))
  let needS := pp.comp
    (PolyProgram.boolFunction encFin12 encodeBool frameShouldShift encFin12_injective)
  let appOut := (pr.fanout po).comp PolyProgram.append
  let emitTail := PolyProgram.ite needS po appOut
  let newOut := (pb.fanout emitTail).comp PolyProgram.cons
  exact (nextP.fanout (pr.fanout newOut)).congr _ (fun _ => rfl)

private lemma frameStep_bound (pre : List Bool) (s : FrameAcc) :
    (pre.foldl (fun b a => frameStep (b, a)) s).2.1 = s.2.1 ∧
    (pre.foldl (fun b a => frameStep (b, a)) s).2.2.length ≤
      s.2.2.length + pre.length * (1 + s.2.1.length) := by
  induction pre generalizing s with
  | nil => simp
  | cons b pre ih =>
      obtain ⟨h1, h2⟩ := ih (frameStep (s, b))
      refine ⟨h1, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have hlen : (frameStep (s, b)).2.2.length ≤ s.2.2.length + (1 + s.2.1.length) := by
        simp only [frameStep, List.length_cons]
        split_ifs <;> simp <;> omega
      have hs1 : (frameStep (s, b)).2.1 = s.2.1 := rfl
      rw [hs1] at h2
      nlinarith

private noncomputable def shiftFrameFold :
    PolyProgram (encodePair (encodeList encodeBool) ebFrame) ebFrame
      (fun x => x.1.foldl (fun b a => frameStep (b, a)) x.2) :=
  PolyProgram.listFold frameStepProgram false (Polynomial.X ^ 2 + 2 * Polynomial.X + 26)
    (fun as s pre suf he => by
      obtain ⟨_, hlen⟩ := frameStep_bound pre s
      have hpre : pre.length ≤ as.length := by rw [he, List.length_append]; omega
      have has : as.length ≤ (encodeList encodeBool as).length := EncodedList.length_le encodeBool as
      have hf : (encFin12 (pre.foldl (fun b a => frameStep (b, a)) s).1).length ≤ 12 :=
        encFin12_length _
      have hr : (pre.foldl (fun b a => frameStep (b, a)) s).2.1 = s.2.1 :=
        (frameStep_bound pre s).1
      set L := (encodePair (encodeList encodeBool) ebFrame (as, s)).length
      have hL1 : (encodeList encodeBool as).length ≤ L := by
        dsimp [L]; simp [encodePair_length]; omega
      have hL2 : 2 * s.2.1.length + 1 + s.2.2.length ≤ L := by
        dsimp [L]; simp [ebFrame, encodePair_length]; omega
      simp only [ebFrame, encodePair_length, id_eq] at hf ⊢
      rw [hr]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_ofNat]
      nlinarith)

private def shiftFrameFun (p : Str × Str) : Str :=
  let ones := p.1.takeWhile id
  let acc := p.2.foldl (fun b a => frameStep (b, a)) ((0 : Fin 12), (ones, []))
  acc.2.2.reverse

private noncomputable def shiftFrameProgram :
    PolyProgram (encodePair (id : Str → Str) (id : Str → Str)) id shiftFrameFun := by
  let ex := encodePair (id : Str → Str) (id : Str → Str)
  let p1 := PolyProgram.fst (id : Str → Str) (id : Str → Str)
  let p2 := PolyProgram.snd (id : Str → Str) (id : Str → Str)
  let ones := p1.comp (takeWhileTrueT.program.of_word (eb := id) (f := List.takeWhile id)
    takeWhileTrueT_run)
  let encS := p2.comp (toEncodedBoolListT.program.of_word (eb := encodeList encodeBool) (f := id)
    toEncodedBoolListT_run)
  let init := (PolyProgram.constant ex encFin12 (0 : Fin 12)).fanout
    (ones.fanout (PolyProgram.constant ex (id : Str → Str) []))
  let fld := (encS.fanout init).comp shiftFrameFold
  let getOut := fld.comp ((PolyProgram.snd encFin12 (encodePair (id : Str → Str) (id : Str → Str))).comp
    (PolyProgram.snd (id : Str → Str) (id : Str → Str)))
  exact (getOut.comp PolyProgram.reverse).congr _ (fun _ => rfl)

private lemma replicate_true_append_cons (m : ℕ) (r : List Bool) :
    List.replicate m true ++ true :: r = true :: (List.replicate m true ++ r) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private lemma replicate_true_assoc_eq (a b : ℕ) (r : List Bool) :
    List.replicate a true ++ true :: (List.replicate b true ++ r) =
      List.replicate b true ++ true :: (List.replicate a true ++ r) := by
  have hL : ∀ x y : ℕ,
      List.replicate x true ++ true :: (List.replicate y true ++ r) =
        List.replicate (x + 1 + y) true ++ r := fun x y => by
    rw [List.replicate_add, List.replicate_add, List.replicate_succ]
    simp [List.append_assoc]
  rw [hL a b, hL b a, show a + 1 + b = b + 1 + a by omega]

@[simp]
private lemma shiftEmb_val (off m n : ℕ) (h : off + m ≤ n) (i : Fin m) :
    (shiftEmb off m n h i).val = off + i.val := rfl

private lemma frame_foldl_shift_encNat (aW n : ℕ) (p0 p1 pDone : Fin 12)
    (h0t : frameNext (p0, true) = p1) (h0f : frameNext (p0, false) = pDone)
    (h1t : frameNext (p1, true) = p1) (h1f : frameNext (p1, false) = pDone)
    (hs0 : frameShouldShift p0 = true) (hs1 : frameShouldShift p1 = false)
    (revOut : List Bool) :
    (encNat n).foldl (fun b a => frameStep (b, a)) (p0, (List.replicate aW true, revOut)) =
      (pDone, (List.replicate aW true, (encNat (aW + n)).reverse ++ revOut)) := by
  have htail : ∀ (m : ℕ) (r : List Bool),
      (List.replicate m true ++ [false]).foldl (fun b a => frameStep (b, a))
        (p1, (List.replicate aW true, r)) =
        (pDone, (List.replicate aW true, false :: (List.replicate m true ++ r))) := by
    intro m r
    induction m generalizing r with
    | zero => simp [frameStep, hs1, h1f]
    | succ m ih =>
        rw [List.replicate_succ, List.cons_append, List.foldl_cons]
        have hstep : frameStep ((p1, (List.replicate aW true, r)), true) =
            (p1, (List.replicate aW true, true :: r)) := by
          simp [frameStep, hs1, h1t]
        rw [hstep, ih (true :: r)]
        rw [replicate_true_append_cons]
        rfl
  cases n with
  | zero =>
      simp [encNat, frameStep, hs0, h0f]
  | succ n =>
      rw [encNat, List.replicate_succ, List.cons_append, List.foldl_cons]
      have hfirst : frameStep ((p0, (List.replicate aW true, revOut)), true) =
          (p1, (List.replicate aW true, true :: (List.replicate aW true ++ revOut))) := by
        simp [frameStep, hs0, h0t]
      rw [hfirst, htail n]
      have hrep : List.replicate (aW + (n + 1)) true =
          List.replicate aW true ++ true :: List.replicate n true := by
        rw [show aW + (n + 1) = aW + (n + 1) by rfl, List.replicate_add, List.replicate_succ,
          replicate_true_append_cons]
      simp only [encNat, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_replicate, List.cons_append, Prod.mk.injEq, true_and]
      rw [hrep, List.append_assoc]
      exact congrArg (false :: ·) (replicate_true_assoc_eq n aW revOut)

private lemma frame_foldl_copy_encNat (aW n : ℕ) (p0 pDone : Fin 12)
    (ht : frameNext (p0, true) = p0) (hf : frameNext (p0, false) = pDone)
    (hs : frameShouldShift p0 = false) (revOut : List Bool) :
    (encNat n).foldl (fun b a => frameStep (b, a)) (p0, (List.replicate aW true, revOut)) =
      (pDone, (List.replicate aW true, (encNat n).reverse ++ revOut)) := by
  have haux : ∀ (m : ℕ) (r : List Bool),
      (List.replicate m true ++ [false]).foldl (fun b a => frameStep (b, a))
        (p0, (List.replicate aW true, r)) =
        (pDone, (List.replicate aW true, false :: (List.replicate m true ++ r))) := by
    intro m r
    induction m generalizing r with
    | zero => simp [frameStep, hs, hf]
    | succ m ih =>
        rw [List.replicate_succ, List.cons_append, List.foldl_cons]
        have hstep : frameStep ((p0, (List.replicate aW true, r)), true) =
            (p0, (List.replicate aW true, true :: r)) := by
          simp [frameStep, hs, ht]
        rw [hstep, ih (true :: r), replicate_true_append_cons]
        rfl
  simpa [encNat] using haux n revOut

private lemma frame_foldl_instr {aW W : ℕ} (ins : Instr W) (revOut : List Bool) :
    (encInstr ins).foldl (fun b a => frameStep (b, a)) (3, (List.replicate aW true, revOut)) =
      (3, (List.replicate aW true,
        (encInstr (mapInstr (shiftEmb aW W (aW + W) le_rfl) ins)).reverse ++ revOut)) := by
  have h1 := fun i r => frame_foldl_shift_encNat aW i 8 9 3 rfl rfl rfl rfl rfl rfl r
  have h2 := fun i r => frame_foldl_shift_encNat aW i 10 11 8 rfl rfl rfl rfl rfl rfl r
  cases ins with
  | h i =>
      change ([false] ++ encNat i.val).foldl (fun b a => frameStep (b, a)) _ = _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hs : frameStep ((3, (List.replicate aW true, revOut)), false) =
          (8, (List.replicate aW true, false :: revOut)) := by
        simp [frameStep, frameShouldShift, frameNext]
      rw [hs, h1 i.val (false :: revOut)]
      simp [encInstr, encNat, mapInstr, List.append_assoc]
  | s i =>
      change ([true, false] ++ encNat i.val).foldl (fun b a => frameStep (b, a)) _ = _
      rw [List.foldl_append]
      have hs : ([true, false]).foldl (fun b a => frameStep (b, a)) (3, (List.replicate aW true, revOut)) =
          (8, (List.replicate aW true, false :: true :: revOut)) := by
        simp [frameStep, frameShouldShift, frameNext]
      rw [hs, h1 i.val (false :: true :: revOut)]
      simp [encInstr, encNat, mapInstr, List.append_assoc]
  | t i =>
      change ([true, true, false] ++ encNat i.val).foldl (fun b a => frameStep (b, a)) _ = _
      rw [List.foldl_append]
      have hs : ([true, true, false]).foldl (fun b a => frameStep (b, a))
            (3, (List.replicate aW true, revOut)) =
          (8, (List.replicate aW true, false :: true :: true :: revOut)) := by
        simp [frameStep, frameShouldShift, frameNext]
      rw [hs, h1 i.val (false :: true :: true :: revOut)]
      simp [encInstr, encNat, mapInstr, List.append_assoc]
  | x i =>
      change ([true, true, true, false] ++ encNat i.val).foldl (fun b a => frameStep (b, a)) _ = _
      rw [List.foldl_append]
      have hs : ([true, true, true, false]).foldl (fun b a => frameStep (b, a))
            (3, (List.replicate aW true, revOut)) =
          (8, (List.replicate aW true, false :: true :: true :: true :: revOut)) := by
        simp [frameStep, frameShouldShift, frameNext]
      rw [hs, h1 i.val (false :: true :: true :: true :: revOut)]
      simp [encInstr, encNat, mapInstr, List.append_assoc]
  | cnot i j hij =>
      change ([true, true, true, true, false] ++ encNat i.val ++ encNat j.val).foldl
        (fun b a => frameStep (b, a)) _ = _
      rw [List.foldl_append, List.foldl_append]
      have hs : ([true, true, true, true, false]).foldl (fun b a => frameStep (b, a))
            (3, (List.replicate aW true, revOut)) =
          (10, (List.replicate aW true, false :: true :: true :: true :: true :: revOut)) := by
        simp [frameStep, frameShouldShift, frameNext]
      rw [hs, h2 i.val (false :: true :: true :: true :: true :: revOut), h1 j.val _]
      simp [encInstr, encNat, mapInstr, List.append_assoc]

private lemma frame_foldl_layer {aW W : ℕ} (cl : List (Instr W)) (revOut : List Bool) :
    (cl.map encInstr).flatten.foldl (fun b a => frameStep (b, a))
        (3, (List.replicate aW true, revOut)) =
      (3, (List.replicate aW true,
        ((mapCirc (shiftEmb aW W (aW + W) le_rfl) cl).map encInstr).flatten.reverse ++ revOut)) := by
  induction cl generalizing revOut with
  | nil => simp [mapCirc]
  | cons ins cl ih =>
      simp only [List.map_cons, List.flatten_cons, List.foldl_append, mapCirc, List.reverse_append,
        List.append_assoc]
      rw [frame_foldl_instr ins revOut, ih]
      simp [mapCirc]

private lemma shiftFrameFun_correct {aW W : ℕ} (cl : List (Instr W)) :
    shiftFrameFun (encNat aW, encNat W ++ encLayer cl) =
      encNat (aW + W) ++ encLayer (mapCirc (shiftEmb aW W (aW + W) le_rfl) cl) := by
  simp only [shiftFrameFun, takeWhile_encNat, encLayer, encStr, mapCirc, List.length_map]
  have hw := frame_foldl_shift_encNat aW W 0 1 2 rfl rfl rfl rfl rfl rfl []
  have hlen := frame_foldl_copy_encNat aW cl.length 2 3 rfl rfl rfl ((encNat (aW + W)).reverse ++ [])
  have hlay := frame_foldl_layer (aW := aW) cl ((encNat cl.length).reverse ++ ((encNat (aW + W)).reverse ++ []))
  simp only [List.foldl_append]
  rw [hw, hlen, hlay]
  simp [mapCirc, List.append_assoc]


private def ones (s : Str) : Str := s.take (s.findIdx Bool.not)
private def rest (s : Str) : Str := s.drop (s.findIdx Bool.not + 1)

private lemma first_false (n : ℕ) (s : Str) :
    (List.replicate n true ++ false :: s).findIdx Bool.not = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,List.findIdx_cons,ih]

private lemma unary_ones (n : ℕ) (s : Str) : ones (encNat n ++ s) = List.replicate n true := by
  simp [ones,encNat,List.append_assoc,first_false]
private lemma unary_rest (n : ℕ) (s : Str) : rest (encNat n ++ s) = s := by
  simp [rest,encNat,List.append_assoc,first_false,List.drop_append]
private lemma ones_enc (n : ℕ) : ones (encNat n) = List.replicate n true := by
  simpa using unary_ones n []

private def unary (lim : Str) (n : ℕ) : Str := ((lim.take n).map (fun _ => true)) ++ [false]

private lemma unary_eq (lim : Str) {n : ℕ} (h : n ≤ lim.length) : unary lim n = encNat n := by
  simp [unary,encNat,List.map_const',min_eq_left h]

private def packet (lim ct cd : Str) (p : Piece) : Str × Str :=
  if p.1=0 then
    if p.2.1<lim.length ∧ p.2.2<lim.length ∧ p.2.1≠p.2.2 then
      ([true],encNat 4 ++ unary lim p.2.1 ++ unary lim p.2.2)
    else ([],[])
  else
    let cs := if p.1=1 then ct else cd
    if p.2.1+(ones cs).length ≤ lim.length then
      let shifted := shiftFrameFun (unary lim p.2.1,cs)
      (ones (rest shifted), rest (rest shifted))
    else ([],[])

private def info {b : ℕ} (cs : List (Instr b)) : Str × Str :=
  (List.replicate cs.length true, (cs.map encInstr).flatten)

private lemma shift_info {t T off : ℕ} (c : List (Instr t)) (h : off+t ≤ T) :
    info (mapCirc (shiftEmb off t (off+t) le_rfl) c) = info (mapCirc (shiftEmb off t T h) c) := by
  unfold info mapCirc
  simp only [List.length_map,List.map_map,Prod.mk.injEq,true_and]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

private lemma split_info {b : ℕ} (c : List (Instr b)) :
    (ones (encLayer c), rest (encLayer c)) = info c := by
  simp [encLayer,encStr,info,unary_ones,unary_rest]

private lemma packet_eq {t d T : ℕ} (c : List (Instr t)) (r : List (Instr d))
    (lim : Str) (hlim : lim.length=T) (p : Piece) :
    packet lim (encNat t ++ encLayer c) (encNat d ++ encLayer r) p = info (emit T c r p) := by
  subst T
  have shift {b : ℕ} (g : List (Instr b)) (off : ℕ) :
      (if off+(ones (encNat b ++ encLayer g)).length ≤ lim.length then
        let sh := shiftFrameFun (unary lim off,encNat b ++ encLayer g)
        (ones (rest sh),rest (rest sh))
      else ([],[])) = info (place lim.length off g) := by
    simp only [unary_ones,List.length_replicate,place]
    split_ifs with h
    · rw [unary_eq lim (by omega),shiftFrameFun_correct,unary_rest,split_info]
      exact shift_info g h
    · rfl
  by_cases h0 : p.1=0
  · simp only [packet,emit,h0,if_true]
    by_cases h : p.2.1<lim.length ∧ p.2.2<lim.length ∧ p.2.1≠p.2.2
    · simp [h,info,encInstr,unary_eq lim h.1.le,unary_eq lim h.2.1.le,List.append_assoc]
    · simp [h,info]
  · by_cases h1 : p.1=1
    · simpa only [packet,emit,if_neg h0,if_pos h1] using shift c p.2.1
    · simpa only [packet,emit,if_neg h0,if_neg h1] using shift r p.2.1

private def limit (m w rs trial decoder : Str) : Str :=
  m ++ w ++ (rs.flatMap (fun _ => trial)) ++ decoder

private lemma len_reps (xs ys : Str) : (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private def render (p : Str × Str × Str × Str × Str) : Str :=
  let m := ones p.1
  let w := ones p.2.1
  let reps := ones p.2.2.1
  let ct := p.2.2.2.1
  let cd := p.2.2.2.2
  let lim := limit m w reps (ones ct) (ones cd)
  let ops := plan m.length w.length reps.length (ones ct).length
  let pieces := ops.map (packet lim ct cd)
  unary lim lim.length ++ pieces.flatMap Prod.fst ++ [false] ++ pieces.flatMap Prod.snd

private lemma info_fst {α : Type} {T : ℕ} (ops : List α) (f : α → List (Instr T)) :
    ops.flatMap (fun p => (info (f p)).1) = List.replicate (ops.flatMap f).length true := by
  induction ops with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.replicate_add,ih]; rfl
private lemma info_snd {α : Type} {T : ℕ} (ops : List α) (f : α → List (Instr T)) :
    ops.flatMap (fun p => (info (f p)).2) = ((ops.flatMap f).map encInstr).flatten := by
  induction ops with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.flatten_append,ih]; rfl

private lemma render_eq (m W M t d : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    render (encNat m,encNat W,encNat M,encNat t ++ encLayer c,encNat d ++ encLayer r) =
          encNat (wires m W M t d) ++ encLayer (circuit m W M c r) := by
  let lim := limit (List.replicate m true) (List.replicate W true) (List.replicate M true)
    (List.replicate t true) (List.replicate d true)
  have hl : lim.length = wires m W M t d := by simp [lim,limit,wires,start,len_reps,Nat.add_assoc]
  simp only [render,ones_enc,unary_ones,List.length_replicate]
  change unary lim lim.length ++ _ ++ [false] ++ _ = _
  rw [unary_eq lim le_rfl,hl]
  let f := emit (wires m W M t d) c r
  have he : packet lim (encNat t ++ encLayer c) (encNat d ++ encLayer r) = fun p => info (f p) :=
    funext (packet_eq c r lim hl)
  rw [he]
  simp only [List.flatMap_map,Function.comp_def,info_fst,info_snd,circuit,encLayer,encStr,
    List.length_map,encNat,List.append_assoc,f]

section RunningTime
variable {α : Type} [Coding α]

@[local fun_prop] private lemma appP {β : Type} [Coding β] [Inhabited β]
    {a b : α → List β} (ha : Poly a) (hb : Poly b) : Poly (fun x => a x ++ b x) :=
  Poly.comp Poly.list_append (Poly.pair ha hb)
@[local fun_prop] private lemma addP {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x+b x) := Poly.comp Poly.nat_add (Poly.pair ha hb)
@[local fun_prop] private lemma mulP {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x*b x) := Poly.comp Poly.nat_mul (Poly.pair ha hb)
@[local fun_prop] private lemma rangeP {β : Type} [Coding β] [Inhabited β]
    {a : α → List β} (ha : Poly a) : Poly (fun x => List.range (a x).length) :=
  Poly.comp (f := fun z : List β => List.range z.length) Poly.list_indices ha
@[local fun_prop] private lemma onesP : Poly ones :=
  Poly.comp (f := fun z : Str × ℕ => z.1.take z.2)
    (g := fun s : Str => (s,s.findIdx Bool.not)) QMCNumericRuntime.parser_take_poly
    (Poly.pair Poly.identity (Poly.list_findIdx (Poly.comp Poly.bool_not Poly.snd) Poly.identity))
@[local fun_prop] private lemma restP : Poly rest := by
  apply Poly.comp (f := fun z : Str × ℕ => z.1.drop z.2)
    (g := fun s : Str => (s,s.findIdx Bool.not+1)) QMCNumericRuntime.parser_drop_poly
  apply Poly.pair Poly.identity
  exact addP (Poly.list_findIdx (Poly.comp Poly.bool_not Poly.snd) Poly.identity) (Automatic.Poly.const 1)
@[local fun_prop] private lemma unaryP {l : α → Str} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => unary (l x) (n x)) := by
  unfold unary
  apply appP _ (Automatic.Poly.const [false])
  apply Poly.list_map (Automatic.Poly.const true)
  exact Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)
@[local fun_prop] private lemma shiftedP : Poly shiftFrameFun := by
  let l := (PolyProgram.fst (encodeList encodeBool) (encodeList encodeBool)).comp BooleanLists.unpackProgram
  let r := (PolyProgram.snd (encodeList encodeBool) (encodeList encodeBool)).comp BooleanLists.unpackProgram
  exact ⟨((l.fanout r).comp shiftFrameProgram).comp BooleanLists.packProgram⟩
@[local fun_prop] private lemma andP {a b : α → Prop} [DecidablePred a] [DecidablePred b]
    (ha : Poly (fun x => decide (a x))) (hb : Poly (fun x => decide (b x))) :
    Poly (fun x => decide (a x ∧ b x)) := by
  convert! Poly.comp Poly.bool_and (Poly.pair ha hb) using 1
  funext x
  by_cases ha : a x <;> by_cases hb : b x <;> simp [ha,hb]
@[local fun_prop] private lemma neP {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x ≠ b x)) := by
  simp only [ne_eq,decide_not]
  exact Poly.comp Poly.bool_not (Poly.nat_eq_comp ha hb)
@[local fun_prop] private lemma singleP {β : Type} [Coding β] {a : α → β} (ha : Poly a) :
    Poly (fun x => [a x]) := Poly.comp Poly.list_cons (Poly.pair ha (Automatic.Poly.const []))
@[local fun_prop] private lemma twiceRangeP {w : α → Str} (hw : Poly w) :
    Poly (fun x => List.range (2*(w x).length)) := by
  simpa only [List.length_append,two_mul] using (rangeP (appP hw hw))
@[local fun_prop] private lemma packetP {l a b : α → Str} {p : α → Piece}
    (hl : Poly l) (ha : Poly a) (hb : Poly b) (hp : Poly p) :
    Poly (fun x => packet (l x) (a x) (b x) (p x)) := by
  unfold packet
  dsimp only
  apply Poly.ite_prop <;> first | fun_prop | (apply Poly.ite_prop <;> fun_prop)
@[local fun_prop] private lemma startP {m w i t : α → ℕ}
    (hm : Poly m) (hw : Poly w) (hi : Poly i) (ht : Poly t) :
    Poly (fun x => start (m x) (w x) (i x) (t x)) := by unfold start; fun_prop
@[local fun_prop] private lemma copiesP {a b : α → ℕ} {js : α → List ℕ}
    (ha : Poly a) (hb : Poly b) (hj : Poly js) :
    Poly (fun x => copies (a x) (b x) (js x)) := by unfold copies; apply Poly.list_map <;> fun_prop
@[local fun_prop] private lemma planP {m w rs : α → Str} {t : α → ℕ}
    (hm : Poly m) (hw : Poly w) (hrs : Poly rs) (ht : Poly t) :
    Poly (fun x => plan (m x).length (w x).length (rs x).length (t x)) := by
  have hd : Poly (fun x => List.range (2*(w x).length)) := by
    simpa only [List.length_append,two_mul] using (rangeP (appP hw hw))
  unfold plan
  dsimp only
  fun_prop
@[local fun_prop] private lemma limitP {m w rs t d : α → Str} (hm : Poly m) (hw : Poly w)
    (hrs : Poly rs) (ht : Poly t) (hd : Poly d) :
    Poly (fun x => limit (m x) (w x) (rs x) (t x) (d x)) := by unfold limit; fun_prop
private lemma renderP : Poly render := by unfold render; dsimp only; fun_prop
end RunningTime
end TrialBatchPrinter
open TrialBatchPrinter

theorem solution :
    ∃ f : Str × Str × Str × Str × Str → Str, OAI.MetricKMedian.Binary.Automatic.Poly f ∧
      ∀ m W M t d (c : List (Instr t)) (r : List (Instr d)),
        f (encNat m,encNat W,encNat M,encNat t ++ encLayer c,encNat d ++ encLayer r) =
          encNat (wires m W M t d) ++ encLayer (circuit m W M c r) := by
  exact ⟨render,renderP,render_eq⟩
