-- Prove2me | solution 1 for AMRangeAvoid.Characterization.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:16:02.74136+00:00
-- url     : https://prove2.me/submissions/81c9f9d3-320a-474d-846c-40e69d0f8311

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_23.hex_c3.Thm_AMRangeAvoid_Characterization_Aux_polyTime_pair
import Theorems.hex_3d.hex_12.Thm_AMRangeAvoid_Characterization_Aux_circuit_compiler
import Theorems.hex_2f.hex_6e.Thm_AMRangeAvoid_Characterization_Aux_lengthPoly_unary
import Theorems.hex_1a.hex_d2.Thm_AMRangeAvoid_Characterization_Aux_circuitEval_polyTime
import Theorems.hex_b2.hex_05.Thm_AMRangeAvoid_Characterization_Aux_decodeSSLB_code



namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)
theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some
theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩
def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none
theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]
theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi
theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'
def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)
theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]
theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))
def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))
theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]
theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)
theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)
theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits
theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega
theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat
def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)
theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]
theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)
end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.G37
theorem readUnary_rep (n : ℕ) (rest : Bits) :
    readUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]
theorem readFrame_frame (a rest : Bits) : readFrame (frame a ++ rest) = some (a, rest) := by
  have : frame a ++ rest = List.replicate a.length true ++ false :: (a ++ rest) := by
    simp [frame]
  rw [this]
  simp [readFrame, readUnary_rep]
theorem tupleCode_cons (a : Bits) (l : List Bits) : tupleCode (a :: l) = frame a ++ tupleCode l := by
  simp [tupleCode]
theorem readFrames_tupleCode (l : List Bits) (rest : Bits) :
    readFrames l.length (tupleCode l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, readFrames, tupleCode_cons, List.append_assoc, readFrame_frame]
    simp [ih]
theorem readFrames_tupleCode' (l : List Bits) :
    readFrames l.length (tupleCode l) = some (l, []) := by
  simpa using readFrames_tupleCode l []
theorem wordBits_length {n : ℕ} (w : Word n) : (wordBits w).length = n := by
  simp [wordBits]
theorem wordBits_bitsWord {n : ℕ} (b : Bits) (h : b.length = n) : wordBits (bitsWord n b) = b := by
  apply List.ext_getElem
  · simp [wordBits, h]
  · intro i h1 h2
    simp [wordBits, bitsWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem bitsWord_wordBits {n : ℕ} (w : Word n) : bitsWord n (wordBits w) = w := by
  funext i
  simp [wordBits, bitsWord, List.getD_eq_getElem?_getD]
theorem ofFn_getD (l : Bits) (k : ℕ) (h : l.length = k) :
    List.ofFn (fun i : Fin k => l.getD i false) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
def mOf (c : Bits) : ℕ := ((readUnary c).map Prod.fst).getD 0
theorem readUnary_spec : ∀ (c : Bits) (n : ℕ) (rest : Bits), readUnary c = some (n, rest) →
    c = List.replicate n true ++ false :: rest
  | [], n, rest, h => by simp [readUnary] at h
  | false :: bs, n, rest, h => by
    simp [readUnary] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | true :: bs, n, rest, h => by
    simp only [readUnary] at h
    cases hb : readUnary bs with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨k, r⟩ := p
      simp [hb] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readUnary_spec bs k r hb]
      simp [List.replicate_succ]
theorem readCircuit_frame (c rest : Bits) (C : Circuit) (h : readCircuit c = some (C, rest)) :
    ∃ r, readFrame c = some (List.replicate C.inputs false, r) := by
  unfold readCircuit at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨slots, r1⟩, hf, h⟩ := h
  simp only at h
  split_ifs at h with h1
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨ng, r2⟩, _, h⟩ := h
  simp only at h
  obtain ⟨⟨gs, r3⟩, _, h⟩ := h
  simp only at h
  obtain ⟨⟨no, r4⟩, _, h⟩ := h
  simp only at h
  obtain ⟨⟨os, r5⟩, _, h⟩ := h
  simp only at h
  split_ifs at h with h2
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨r1, ?_⟩
  rw [hf]
  congr
  simp only [List.any_eq_true, id_eq, not_exists, not_and, Bool.not_eq_true] at h1
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa using h1 _ (List.getElem_mem hi)
theorem mOf_readFrame {c slots r : Bits} (h : readFrame c = some (slots, r)) : mOf c = slots.length := by
  unfold readFrame at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨n, rest⟩, hu, h⟩ := h
  simp only at h
  split_ifs at h with hn
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [mOf, hu, hn]
theorem mOf_decode {c : Bits} {C : Circuit} (h : decodeCircuit c = some C) : mOf c = C.inputs := by
  unfold decodeCircuit at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨C', rest⟩, hr, h⟩ := h
  simp only at h
  split_ifs at h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  obtain ⟨r, hf⟩ := readCircuit_frame c rest C' hr
  rw [mOf_readFrame hf]; simp
section core
variable (acc : Bits → Bits → Bool) (gx : Bits → Bits) (m W : ℕ)
def Tset (y : Bits) : Prop := ∃ w : Word W, acc (gx y) (wordBits w) = true
def pval (zb : Bits) : Bool :=
  acc (gx (zb.take (m + 1))) ((zb.drop (2 * (m + 1))).take W) &&
    acc (gx ((zb.drop (m + 1)).take (m + 1))) (zb.drop (2 * (m + 1) + W))
theorem pval_append (ys wb : Bits) (hy : ys.length = 2 * (m + 1)) (hw : wb.length = 2 * W) :
    pval acc gx m W (ys ++ wb) =
      (acc (gx (ys.take (m + 1))) (wb.take W) && acc (gx (ys.drop (m + 1))) (wb.drop W)) := by
  unfold pval
  have h1 : (ys ++ wb).take (m + 1) = ys.take (m + 1) := by
    rw [List.take_append_of_le_length (by omega)]
  have h2 : (ys ++ wb).drop (2 * (m + 1)) = wb := by
    rw [List.drop_append_of_le_length (by omega), ← hy, List.drop_length]; rfl
  have h3 : ((ys ++ wb).drop (m + 1)).take (m + 1) = ys.drop (m + 1) := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    rw [List.take_of_length_le (by simp; omega)]
  have h4 : (ys ++ wb).drop (2 * (m + 1) + W) = wb.drop W := by
    rw [← List.drop_drop, h2]
  rw [h1, h2, h3, h4]
theorem mem_iff (P : Circuit)
    (hPev : ∀ z : Word (2 * (m + 1) + 2 * W), P.eval (wordBits z) = [pval acc gx m W (wordBits z)])
    (s : Word (2 * (m + 1))) :
    (∃ w : Word (2 * W), (P.eval (wordBits s ++ wordBits w)).getD 0 false = true) ↔
      Tset acc gx W ((wordBits s).take (m + 1)) ∧ Tset acc gx W ((wordBits s).drop (m + 1)) := by
  have key : ∀ w : Word (2 * W), P.eval (wordBits s ++ wordBits w) =
      [acc (gx ((wordBits s).take (m + 1))) ((wordBits w).take W) &&
        acc (gx ((wordBits s).drop (m + 1))) ((wordBits w).drop W)] := by
    intro w
    have hl : (wordBits s ++ wordBits w).length = 2 * (m + 1) + 2 * W := by
      simp [wordBits_length]
    have := hPev (bitsWord _ (wordBits s ++ wordBits w))
    rw [wordBits_bitsWord _ hl] at this
    rw [this, pval_append acc gx m W _ _ (wordBits_length s) (wordBits_length w)]
  constructor
  · rintro ⟨w, hw⟩
    rw [key] at hw
    simp only [List.getD_cons_zero, Bool.and_eq_true] at hw
    have hl1 : ((wordBits w).take W).length = W := by simp [wordBits_length]; omega
    have hl2 : ((wordBits w).drop W).length = W := by simp [wordBits_length]; omega
    refine ⟨⟨bitsWord W ((wordBits w).take W), ?_⟩, ⟨bitsWord W ((wordBits w).drop W), ?_⟩⟩
    · rw [wordBits_bitsWord _ hl1]; exact hw.1
    · rw [wordBits_bitsWord _ hl2]; exact hw.2
  · rintro ⟨⟨w1, h1⟩, ⟨w2, h2⟩⟩
    have hl : (wordBits w1 ++ wordBits w2).length = 2 * W := by simp [wordBits_length]; omega
    refine ⟨bitsWord (2 * W) (wordBits w1 ++ wordBits w2), ?_⟩
    rw [key, wordBits_bitsWord _ hl]
    have e1 : (wordBits w1 ++ wordBits w2).take W = wordBits w1 := by
      rw [List.take_append_of_le_length (by simp [wordBits_length])]
      exact List.take_of_length_le (by simp [wordBits_length])
    have e2 : (wordBits w1 ++ wordBits w2).drop W = wordBits w2 := by
      rw [List.drop_append_of_le_length (by simp [wordBits_length])]
      rw [List.drop_of_length_le (by simp [wordBits_length])]; rfl
    rw [e1, e2]; simp [h1, h2]
abbrev inst (P C : Circuit) : SSLBInstance := ⟨2 * (m + 1), 2 * W, 2 ^ (2 * m), P, C⟩
theorem yes_case (P C : Circuit)
    (hPev : ∀ z : Word (2 * (m + 1) + 2 * W), P.eval (wordBits z) = [pval acc gx m W (wordBits z)])
    (hall : ∀ y : Bits, y.length = m + 1 → Tset acc gx W y) :
    4 * (inst m W P C).threshold ≤ (inst m W P C).elements.card := by
  have : (inst m W P C).elements = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro s
    change Word (2 * (m + 1)) at s
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hs : (wordBits s).length = 2 * (m + 1) := wordBits_length (n := 2 * (m + 1)) s
    exact (mem_iff acc gx m W P hPev s).2
      ⟨hall _ (by simp [hs]), hall _ (by simp [hs]; omega)⟩
  rw [this, Finset.card_univ]
  show 4 * 2 ^ (2 * m) ≤ Fintype.card (Fin (2 * (m + 1)) → Bool)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
  omega
theorem no_case (P C : Circuit) (D : Circuit) (hDin : D.inputs = m)
    (hPev : ∀ z : Word (2 * (m + 1) + 2 * W), P.eval (wordBits z) = [pval acc gx m W (wordBits z)])
    (hCin : C.inputs = 2 * m)
    (hCev : ∀ u : Bits, u.length = 2 * m → C.eval u = D.eval (u.take m) ++ D.eval (u.drop m))
    (hT : ∀ y : Bits, y.length = m + 1 → Tset acc gx W y → y ∈ D.image) :
    (inst m W P C).elements.card ≤ (inst m W P C).threshold ∧
      ∀ s ∈ (inst m W P C).elements, wordBits s ∈ (inst m W P C).cover.image := by
  have himg : ∀ s ∈ (inst m W P C).elements, ∃ u : Bits, u.length = 2 * m ∧ C.eval u = wordBits s := by
    intro s hs
    change Word (2 * (m + 1)) at s
    have hs0 : ∃ w : Word (2 * W), (P.eval (wordBits s ++ wordBits w)).getD 0 false = true :=
      (Finset.mem_filter.mp hs).2
    obtain ⟨h1, h2⟩ := (mem_iff acc gx m W P hPev s).1 hs0
    have hs : (wordBits s).length = 2 * (m + 1) := wordBits_length (n := 2 * (m + 1)) s
    obtain ⟨u1, hu1⟩ := hT _ (by simp [hs]) h1
    obtain ⟨u2, hu2⟩ := hT _ (by simp [hs]; omega) h2
    have l1 : (wordBits u1).length = m := by rw [wordBits_length, hDin]
    have l2 : (wordBits u2).length = m := by rw [wordBits_length, hDin]
    refine ⟨wordBits u1 ++ wordBits u2, by simp [l1, l2]; omega, ?_⟩
    rw [hCev _ (by simp [l1, l2]; omega)]
    have e1 : (wordBits u1 ++ wordBits u2).take m = wordBits u1 := by
      rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (by omega)
    have e2 : (wordBits u1 ++ wordBits u2).drop m = wordBits u2 := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl
    rw [e1, e2, hu1, hu2, List.take_append_drop]
  constructor
  ·
    have hsub : (inst m W P C).elements ⊆
        Finset.univ.image (fun u : Word C.inputs => bitsWord (2 * (m + 1)) (C.eval (wordBits u))) := by
      intro s hs
      obtain ⟨u, hu, hev⟩ := himg s hs
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨bitsWord C.inputs u, ?_⟩
      rw [wordBits_bitsWord _ (by rw [hu, hCin]), hev, bitsWord_wordBits]
    calc (inst m W P C).elements.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Word C.inputs)).card := Finset.card_image_le
      _ = (inst m W P C).threshold := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hCin]
  · intro s hs
    obtain ⟨u, hu, hev⟩ := himg s hs
    refine ⟨bitsWord C.inputs u, ?_⟩
    show C.eval _ = _
    rw [wordBits_bitsWord _ (by rw [hu, hCin]), hev]
end core
end AMRangeAvoid.Characterization.Aux.G37

namespace AMRangeAvoid.Characterization.Aux.G37
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime AMRangeAvoid.Characterization.Clib
def dec (k : ℕ) (b : Bits) : List Bits :=
  (readFrames k b).elim [] (fun p => if p.2.isEmpty then p.1 else [])
theorem dec_tupleCode (l : List Bits) : dec l.length (tupleCode l) = l := by
  simp [dec, readFrames_tupleCode']
section clib
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem dec_ptime (k : ℕ) : ComputableTidilyInPolyTime (dec k) encBits (encList encBits) := by
  unfold dec
  have h := readFrames_ptime k
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (List Bits × Bits) => if p.2.2.isEmpty then p.2.1 else [])
      (encPair encBits (encPair (encList encBits) encBits)) (encList encBits) := by
    fun_prop
  exact optionElimWithInput h (const []) hb
@[fun_prop] theorem dec_w (k : ℕ) {l : γ → Bits} (hl : ComputableTidilyInPolyTime l encIn encBits) :
    ComputableTidilyInPolyTime (fun x => dec k (l x)) encIn (encList encBits) :=
  (dec_ptime k).comp hl
@[fun_prop] theorem tupleCode_w {l : γ → List Bits}
    (hl : ComputableTidilyInPolyTime l encIn (encList encBits)) :
    ComputableTidilyInPolyTime (fun x => tupleCode (l x)) encIn encBits :=
  tupleCode_ptime.comp hl
@[fun_prop] theorem natCode_w {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encNat) :
    ComputableTidilyInPolyTime (fun x => natCode (n x)) encIn encBits :=
  natCode_ptime.comp hn
theorem getD_w {l : γ → List Bits} (hl : ComputableTidilyInPolyTime l encIn (encList encBits))
    (i : ℕ) : ComputableTidilyInPolyTime (fun x => (l x).getD i []) encIn encBits :=
  (listGetD (encA := encBits) (encL := encList encBits) []).comp (hl.prod (const i))
theorem mOf_eq (c : Bits) : mOf c = (readUnary c).elim 0 Prod.fst := by
  unfold mOf; cases readUnary c <;> rfl
theorem mOf_ptime : ComputableTidilyInPolyTime mOf encBits encUnary := by
  have h : ComputableTidilyInPolyTime (fun c => (readUnary c).elim 0 Prod.fst) encBits encUnary := by
    have hb : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
        (encPair encBits (encPair encUnary encBits)) encUnary := by fun_prop
    exact optionElimWithInput readUnary_ptime (const 0) hb
  simpa [← mOf_eq] using h
@[fun_prop] theorem mOf_w {l : γ → Bits} (hl : ComputableTidilyInPolyTime l encIn encBits) :
    ComputableTidilyInPolyTime (fun x => mOf (l x)) encIn encUnary :=
  mOf_ptime.comp hl
end clib
end AMRangeAvoid.Characterization.Aux.G37

namespace AMRangeAvoid.Characterization.Aux.G37
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime AMRangeAvoid.Characterization.Clib
theorem polyTime_id : PolyTime (fun b => b) := polyTime_of_tidy id'
def ext (k : ℕ) (φ : Bits → Bits) (ψ : List Bits → Bits) (b : Bits) : Bits :=
  tupleCode (dec k b ++ [φ (ψ (dec k b))])
theorem ext_apply (φ : Bits → Bits) (ψ : List Bits → Bits) (L : List Bits) (k : ℕ) (hk : L.length = k) :
    ext k φ ψ (tupleCode L) = tupleCode (L ++ [φ (ψ L)]) := by
  subst hk; simp [ext, dec_tupleCode]
theorem ext_ptime (k : ℕ) {φ : Bits → Bits} (hφ : PolyTime φ) {ψ : List Bits → Bits}
    (hψ : ComputableTidilyInPolyTime ψ (encList encBits) encBits) : PolyTime (ext k φ ψ) := by
  have h1 : PolyTime (fun b => tupleCode [b, φ (ψ (dec k b))]) :=
    polyTime_pair polyTime_id
      (polyTime_comp (f := fun b => ψ (dec k b)) (polyTime_of_tidy (hψ.comp (dec_ptime k))) hφ)
  have hR : ComputableTidilyInPolyTime
      (fun c => tupleCode (dec k ((dec 2 c).getD 0 []) ++ [(dec 2 c).getD 1 []])) encBits encBits := by
    have h0 := getD_w (dec_ptime 2) 0
    have h1 := getD_w (dec_ptime 2) 1
    fun_prop
  have := polyTime_comp h1 (polyTime_of_tidy hR)
  convert this using 1
  funext b
  have e := dec_tupleCode [b, φ (ψ (dec k b))]
  simp only [List.length_cons, List.length_nil] at e
  simp [ext, e]
def psi0 (L : List Bits) : Bits := L.getD 0 []
def psiP (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], List.replicate (2 * (mOf (L.getD 1 []) + 1) + 2 * (L.getD 2 []).length) true,
    [true]]
def psiC (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], List.replicate (2 * mOf (L.getD 1 [])) true,
    List.replicate (2 * (mOf (L.getD 1 []) + 1)) true]
def finR (L : List Bits) : Bits :=
  natCode (2 * (mOf (L.getD 1 []) + 1)) ++ natCode (2 * (L.getD 2 []).length) ++
    natCode (2 ^ (2 * mOf (L.getD 1 []))) ++ L.getD 3 [] ++ L.getD 4 []
def red (f U FP FC : Bits → Bits) (x : Bits) : Bits :=
  finR (dec 5 (ext 4 FC psiC (ext 3 FP psiP (ext 2 U psi0 (ext 1 f psi0 (tupleCode [x]))))))
def psiG1 (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], (L.getD 1 []).take (mOf (L.getD 2 []) + 1)]
def psiG2 (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], ((L.getD 1 []).drop (mOf (L.getD 2 []) + 1)).take (mOf (L.getD 2 []) + 1)]
def psiV1 (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], L.getD 4 [],
    ((L.getD 1 []).drop (2 * (mOf (L.getD 2 []) + 1))).take (L.getD 3 []).length]
def psiV2 (L : List Bits) : Bits :=
  tupleCode [L.getD 0 [], L.getD 5 [],
    (L.getD 1 []).drop (2 * (mOf (L.getD 2 []) + 1) + (L.getD 3 []).length)]
def finP (L : List Bits) : Bits := [(L.getD 6 []).getD 0 false && (L.getD 7 []).getD 0 false]
def hPfun (f U gp Vp : Bits → Bits) (b : Bits) : Bits :=
  finP (dec 8 (ext 7 Vp psiV2 (ext 6 Vp psiV1 (ext 5 gp psiG2 (ext 4 gp psiG1
    (ext 3 U psi0 (ext 2 f psi0 b)))))))
def psiE1 (L : List Bits) : Bits := tupleCode [L.getD 2 [], (L.getD 1 []).take (mOf (L.getD 2 []))]
def psiE2 (L : List Bits) : Bits := tupleCode [L.getD 2 [], (L.getD 1 []).drop (mOf (L.getD 2 []))]
def finC (L : List Bits) : Bits := L.getD 3 [] ++ L.getD 4 []
def hCfun (f E : Bits → Bits) (b : Bits) : Bits :=
  finC (dec 5 (ext 4 E psiE2 (ext 3 E psiE1 (ext 2 f psi0 b))))
section fmt
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem psi0_ptime : ComputableTidilyInPolyTime psi0 (encList encBits) encBits := getD_w (encIn := encList encBits) id' 0
theorem psiP_ptime : ComputableTidilyInPolyTime psiP (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; unfold psiP; fun_prop
theorem psiC_ptime : ComputableTidilyInPolyTime psiC (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; unfold psiC; fun_prop
theorem finR_ptime : ComputableTidilyInPolyTime finR (encList encBits) encBits := by
  have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; have h3 := getD_w (encIn := encList encBits) id' 3; have h4 := getD_w (encIn := encList encBits) id' 4
  have hm : ComputableTidilyInPolyTime (fun L : List Bits => mOf (L.getD 1 [])) (encList encBits) encUnary := by
    fun_prop
  have e1 : ComputableTidilyInPolyTime (fun L : List Bits => 2 * (mOf (L.getD 1 []) + 1))
      (encList encBits) encNat := unary_to_binary.comp (by fun_prop)
  have e2 : ComputableTidilyInPolyTime (fun L : List Bits => 2 * (L.getD 2 []).length)
      (encList encBits) encNat := unary_to_binary.comp (by fun_prop)
  have e3 : ComputableTidilyInPolyTime (fun L : List Bits => 2 ^ (2 * mOf (L.getD 1 [])))
      (encList encBits) encNat := binary_two_pow.comp (by fun_prop)
  unfold finR; fun_prop
theorem psiG1_ptime : ComputableTidilyInPolyTime psiG1 (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; unfold psiG1; fun_prop
theorem psiG2_ptime : ComputableTidilyInPolyTime psiG2 (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; unfold psiG2; fun_prop
theorem psiV1_ptime : ComputableTidilyInPolyTime psiV1 (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; have h3 := getD_w (encIn := encList encBits) id' 3; have h4 := getD_w (encIn := encList encBits) id' 4
  unfold psiV1; fun_prop
theorem psiV2_ptime : ComputableTidilyInPolyTime psiV2 (encList encBits) encBits := by
  have h0 := getD_w (encIn := encList encBits) id' 0; have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; have h3 := getD_w (encIn := encList encBits) id' 3; have h5 := getD_w (encIn := encList encBits) id' 5
  unfold psiV2; fun_prop
theorem finP_ptime : ComputableTidilyInPolyTime finP (encList encBits) encBits := by
  have h6 := getD_w (encIn := encList encBits) id' 6; have h7 := getD_w (encIn := encList encBits) id' 7; unfold finP; fun_prop
theorem psiE1_ptime : ComputableTidilyInPolyTime psiE1 (encList encBits) encBits := by
  have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; unfold psiE1; fun_prop
theorem psiE2_ptime : ComputableTidilyInPolyTime psiE2 (encList encBits) encBits := by
  have h1 := getD_w (encIn := encList encBits) id' 1; have h2 := getD_w (encIn := encList encBits) id' 2; unfold psiE2; fun_prop
theorem finC_ptime : ComputableTidilyInPolyTime finC (encList encBits) encBits := by
  have h3 := getD_w (encIn := encList encBits) id' 3; have h4 := getD_w (encIn := encList encBits) id' 4; unfold finC; fun_prop
end fmt
end AMRangeAvoid.Characterization.Aux.G37

namespace AMRangeAvoid.Characterization.Aux.G37
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime AMRangeAvoid.Characterization.Clib
theorem dec_tupleCode' (L : List Bits) (k : ℕ) (hk : L.length = k) : dec k (tupleCode L) = L := by
  subst hk; exact dec_tupleCode L
theorem red_eval (f U FP FC : Bits → Bits) (x : Bits) :
    red f U FP FC x = natCode (2 * (mOf (f x) + 1)) ++ natCode (2 * (U x).length) ++
      natCode (2 ^ (2 * mOf (f x))) ++
      FP (tupleCode [x, List.replicate (2 * (mOf (f x) + 1) + 2 * (U x).length) true,
        List.replicate 1 true]) ++
      FC (tupleCode [x, List.replicate (2 * mOf (f x)) true,
        List.replicate (2 * (mOf (f x) + 1)) true]) := by
  unfold red
  rw [ext_apply _ _ _ 1 (by simp), ext_apply _ _ _ 2 (by simp), ext_apply _ _ _ 3 (by simp),
    ext_apply _ _ _ 4 (by simp), dec_tupleCode' _ 5 (by simp)]
  simp [finR, psi0, psiP, psiC]
theorem hP_eval (f U gp Vp : Bits → Bits) (g : Bits → Bits → Bits) (run : Bits → Bits → Bits → Bool)
    (hgp : ∀ x y, gp (tupleCode [x, y]) = g x y)
    (hVp : ∀ x r w, Vp (tupleCode [x, r, w]) = [run x r w]) (x zb : Bits) :
    hPfun f U gp Vp (tupleCode [x, zb]) = [pval (run x) (g x) (mOf (f x)) (U x).length zb] := by
  unfold hPfun
  rw [ext_apply _ _ _ 2 (by simp), ext_apply _ _ _ 3 (by simp), ext_apply _ _ _ 4 (by simp),
    ext_apply _ _ _ 5 (by simp), ext_apply _ _ _ 6 (by simp), ext_apply _ _ _ 7 (by simp),
    dec_tupleCode' _ 8 (by simp)]
  simp [finP, psi0, psiG1, psiG2, psiV1, psiV2, hgp, hVp, pval]
theorem hC_eval (f E : Bits → Bits) (x u : Bits) (D : Circuit) (hD : decodeCircuit (f x) = some D)
    (hE : ∀ c u (D : Circuit), decodeCircuit c = some D → E (tupleCode [c, u]) = D.eval u) :
    hCfun f E (tupleCode [x, u]) = D.eval (u.take D.inputs) ++ D.eval (u.drop D.inputs) := by
  unfold hCfun
  rw [ext_apply _ _ _ 2 (by simp), ext_apply _ _ _ 3 (by simp), ext_apply _ _ _ 4 (by simp),
    dec_tupleCode' _ 5 (by simp)]
  simp [finC, psi0, psiE1, psiE2, hE _ _ D hD, mOf_decode hD]
theorem fin_ptime {fn : List Bits → Bits} (k : ℕ)
    (h : ComputableTidilyInPolyTime fn (encList encBits) encBits) : PolyTime (fun b => fn (dec k b)) :=
  polyTime_of_tidy (h.comp (dec_ptime k))
theorem single_ptime : PolyTime (fun x => tupleCode [x]) := by
  have := polyTime_of_tidy frame_ptime
  convert this using 1
  funext x; simp [tupleCode]
theorem pcomp {f g h : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) (e : ∀ x, h x = g (f x)) :
    PolyTime h := by
  have hh : h = fun x => g (f x) := funext e
  rw [hh]; exact polyTime_comp hf hg
theorem red_ptime {f U FP FC : Bits → Bits} (hf : PolyTime f) (hU : PolyTime U) (hFP : PolyTime FP)
    (hFC : PolyTime FC) : PolyTime (red f U FP FC) :=
  pcomp (pcomp (pcomp (pcomp (pcomp single_ptime (ext_ptime 1 hf psi0_ptime) (fun _ => rfl))
    (ext_ptime 2 hU psi0_ptime) (fun _ => rfl)) (ext_ptime 3 hFP psiP_ptime) (fun _ => rfl))
    (ext_ptime 4 hFC psiC_ptime) (fun _ => rfl)) (fin_ptime 5 finR_ptime) (fun _ => rfl)
theorem hP_ptime {f U gp Vp : Bits → Bits} (hf : PolyTime f) (hU : PolyTime U) (hgp : PolyTime gp)
    (hVp : PolyTime Vp) : PolyTime (hPfun f U gp Vp) :=
  pcomp (pcomp (pcomp (pcomp (pcomp (pcomp (ext_ptime 2 hf psi0_ptime) (ext_ptime 3 hU psi0_ptime)
    (fun _ => rfl)) (ext_ptime 4 hgp psiG1_ptime) (fun _ => rfl)) (ext_ptime 5 hgp psiG2_ptime)
    (fun _ => rfl)) (ext_ptime 6 hVp psiV1_ptime) (fun _ => rfl)) (ext_ptime 7 hVp psiV2_ptime)
    (fun _ => rfl)) (fin_ptime 8 finP_ptime) (fun _ => rfl)
theorem hC_ptime {f E : Bits → Bits} (hf : PolyTime f) (hE : PolyTime E) : PolyTime (hCfun f E) :=
  pcomp (pcomp (pcomp (ext_ptime 2 hf psi0_ptime) (ext_ptime 3 hE psiE1_ptime) (fun _ => rfl))
    (ext_ptime 4 hE psiE2_ptime) (fun _ => rfl)) (fin_ptime 5 finC_ptime) (fun _ => rfl)
end AMRangeAvoid.Characterization.Aux.G37

namespace AMRangeAvoid.Characterization.Aux.G37
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime AMRangeAvoid.Characterization.Clib
theorem readFrames2 (x y : Bits) : readFrames 2 (tupleCode [x, y]) = some ([x, y], []) :=
  readFrames_tupleCode' [x, y]
theorem readFrames3 (x y z : Bits) : readFrames 3 (tupleCode [x, y, z]) = some ([x, y, z], []) :=
  readFrames_tupleCode' [x, y, z]
theorem eval_length (D : Circuit) (u : Bits) : (D.eval u).length = D.outputs.length := by
  simp [Circuit.eval]
theorem main37 (problem : PromiseProblem) (V : AMVerifier) (hV : WitnessesAM problem V)
    (hred : SearchReducesToAvoid (TargetedHitting problem V)) : PromiseReduces problem SSLB := by
  obtain ⟨hVeff, hcompl, -⟩ := hV
  obtain ⟨f, g, hf, hg, hfg⟩ := hred
  have hE := circuitEval_polyTime
  have hU : PolyTime (fun b => List.replicate (V.response.value b.length) true) :=
    lengthPoly_unary V.response
  have hPp := hP_ptime hf hU hg hVeff
  have hCp := hC_ptime hf hE
  obtain ⟨FP, hFP, hFPs⟩ := circuit_compiler _ hPp
  obtain ⟨FC, hFC, hFCs⟩ := circuit_compiler _ hCp
  have hgp : ∀ x y : Bits, (fun b => match readFrames 2 b with
      | some ([x, y], []) => g x y
      | _ => []) (tupleCode [x, y]) = g x y := by
    intro x y; simp only [readFrames2]
  have hVp : ∀ x r w : Bits, V.program (tupleCode [x, r, w]) = [V.run x r w] := by
    intro x r w; simp only [AMVerifier.program, readFrames3]
  have hE' : ∀ (c u : Bits) (D : Circuit), decodeCircuit c = some D →
      (fun b => match readFrames 2 b with
        | some ([c, u], []) => match decodeCircuit c with
          | some C => C.eval u
          | none => []
        | _ => []) (tupleCode [c, u]) = D.eval u := by
    intro c u D hD; simp only [readFrames2, hD]
  have key : ∀ x : Bits, ∃ D : Circuit, ∃ P C : Circuit,
      decodeCircuit (f x) = some D ∧ D.outputs.length = D.inputs + 1 ∧
      red f (fun b => List.replicate (V.response.value b.length) true) FP FC x =
        (inst D.inputs (V.response.value x.length) P C).code ∧
      decodeSSLB (red f (fun b => List.replicate (V.response.value b.length) true) FP FC x) =
        some (inst D.inputs (V.response.value x.length) P C) ∧
      (∀ z : Word (2 * (D.inputs + 1) + 2 * V.response.value x.length),
        P.eval (wordBits z) = [pval (V.run x) (g x) D.inputs (V.response.value x.length) (wordBits z)]) ∧
      C.inputs = 2 * D.inputs ∧
      (∀ u : Bits, u.length = 2 * D.inputs → C.eval u = D.eval (u.take D.inputs) ++ D.eval (u.drop D.inputs)) := by
    intro x
    obtain ⟨D, hD, hDout, -, -⟩ := hfg x
    have hm : mOf (f x) = D.inputs := mOf_decode hD
    obtain ⟨P, hPcode, hPvalid, hPin, hPout, hPev⟩ :=
      hFPs x (2 * (D.inputs + 1) + 2 * V.response.value x.length) 1
    obtain ⟨C, hCcode, hCvalid, hCin, hCout, hCev⟩ := hFCs x (2 * D.inputs) (2 * (D.inputs + 1))
    have hred_eq : red f (fun b => List.replicate (V.response.value b.length) true) FP FC x =
        (inst D.inputs (V.response.value x.length) P C).code := by
      rw [red_eval]
      simp only [hm, List.length_replicate, hPcode, hCcode, SSLBInstance.code, List.append_assoc]
    have hvalid : (inst D.inputs (V.response.value x.length) P C).valid = true := by
      simp only [SSLBInstance.valid, hPvalid, hCvalid, hPin, hPout, hCin, hCout, ceilLog2,
        Nat.clog_pow 2 _ (by norm_num), Bool.and_true, decide_eq_true_eq]
      simp
    refine ⟨D, P, C, hD, hDout, hred_eq, by rw [hred_eq]; exact decodeSSLB_code _ hvalid, ?_, hCin, ?_⟩
    · intro z
      rw [hPev z, hP_eval f _ _ V.program g V.run hgp hVp x (wordBits z), hm, List.length_replicate]
      exact ofFn_getD _ 1 rfl
    · intro u hu
      have hw := wordBits_bitsWord u hu
      have := hCev (bitsWord (2 * D.inputs) u)
      rw [hw, hC_eval f _ x u D hD hE'] at this
      rw [this]
      apply ofFn_getD
      simp [eval_length, hDout]; ring
  refine ⟨red f (fun b => List.replicate (V.response.value b.length) true) FP FC,
    red_ptime hf hU hFP hFC, ?_, ?_⟩
  · intro x hx
    obtain ⟨D, P, C, hD, hDout, -, hdec, hPev, -, -⟩ := key x
    obtain ⟨D', hD', -, hglen, -⟩ := hfg x
    rw [hD] at hD'; cases hD'
    refine ⟨_, hdec, by simp, yes_case _ _ _ _ P C hPev ?_⟩
    intro y hy
    have hl : (g x y).length = V.random.value x.length := hglen y (by rw [hy, hDout])
    obtain ⟨w, hw⟩ := hcompl x hx (bitsWord _ (g x y))
    rw [wordBits_bitsWord _ hl] at hw
    exact ⟨w, hw⟩
  · intro x hx
    obtain ⟨D, P, C, hD, hDout, -, hdec, hPev, hCin, hCev⟩ := key x
    obtain ⟨D', hD', -, -, hgrel⟩ := hfg x
    rw [hD] at hD'; cases hD'
    have h := no_case (V.run x) (g x) D.inputs (V.response.value x.length) P C D rfl hPev hCin hCev
      (by
        intro y hy hT
        by_contra hni
        obtain ⟨-, hall⟩ := hgrel y hx (by rw [hy, hDout]) hni
        obtain ⟨w, hw⟩ := hT
        rw [hall w] at hw
        exact Bool.false_ne_true hw)
    exact ⟨_, hdec, by simp, h.1, h.2⟩
end AMRangeAvoid.Characterization.Aux.G37

open AMRangeAvoid.Characterization

theorem solution (problem : PromiseProblem) (V : AMVerifier)
    (hV : WitnessesAM problem V)
    (hred : SearchReducesToAvoid (TargetedHitting problem V)) :
    PromiseReduces problem SSLB :=
  AMRangeAvoid.Characterization.Aux.G37.main37 problem V hV hred
