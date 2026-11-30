-- Prove2me | solution 1 for MSCAlg.parse_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:42:20.823977+00:00
-- url     : https://prove2.me/submissions/78f9743b-1abd-449f-9395-1d553dc58f73

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

open ChvatalOneHard398.SAT.Bridge

namespace PARSE
open ChvatalOneHard398.SAT.Codec

def tok (T : List (List Sym)) (i : ℕ) : List Sym := T[i]?.getD []

def chunk (idx : List (List Sym)) (s : ℕ) (L : List (List Sym)) : List (List (List Sym)) :=
  (List.range idx.length).map (fun i => (L.drop (i * s)).take s)

def parseEdge (b : List (List Sym)) : (ℕ × ℕ) × Tab :=
  ((symNat (tok b 0), symNat (tok b 1)), (splitT [] (b.drop 2)).map (fun r => r.map symRat))

def nOf (T : List (List Sym)) : ℕ := symNat (tok T 0)
def qOf (T : List (List Sym)) : ℕ := symNat (tok T 1)
def mOf (T : List (List Sym)) : ℕ := symNat (tok T (3 + nOf T))
def sOf (T : List (List Sym)) : ℕ := 2 + qOf T * (qOf T + 1)
def RpOf (T : List (List Sym)) : List (List Sym) := T.drop (4 + nOf T)
def EBOf (T : List (List Sym)) : List (List Sym) := (RpOf T).take (mOf T * sOf T)
def FBOf (T : List (List Sym)) : List (List Sym) :=
  ((RpOf T).drop (mOf T * sOf T)).take (nOf T * qOf T)
def labOf (T : List (List Sym)) : List (List Sym) := (T.drop 3).take (nOf T)
def epsOf (T : List (List Sym)) : List Sym := tok (RpOf T) (mOf T * sOf T + nOf T * qOf T + 1)

def parseTok (T : List (List Sym)) : RawIn :=
  ((nOf T, qOf T), ((chunk (labOf T) (qOf T) (FBOf T)).map (fun r => r.map symRat),
    ((chunk ((RpOf T).take (mOf T)) (sOf T) (EBOf T)).map parseEdge, symRat (epsOf T))))

def parseIn (w : List Sym) : RawIn := parseTok (splitT 3 (w ++ [3]))

theorem nat_mul_poly {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hf hg)

theorem tok_poly {α : Type} [Coding α] {T : α → List (List Sym)} {i : α → ℕ}
    (hT : Poly T) (hi : Poly i) : Poly (fun a => tok (T a) (i a)) :=
  Poly.list_getD_comp [] hT hi

theorem chunk_poly {α : Type} [Coding α] {idx L : α → List (List Sym)} {s : α → ℕ}
    (hidx : Poly idx) (hs : Poly s) (hL : Poly L) :
    Poly (fun a => chunk (idx a) (s a) (L a)) := by
  unfold chunk
  have hf : Poly (fun y : α × ℕ => ((L y.1).drop (y.2 * s y.1)).take (s y.1)) :=
    take_poly (drop_poly (Poly.comp hL Poly.fst) (nat_mul_poly Poly.snd (Poly.comp hs Poly.fst)))
      (Poly.comp hs Poly.fst)
  exact Poly.list_map (f := fun a i => ((L a).drop (i * s a)).take (s a)) hf
    (Poly.comp (f := fun xs : List (List Sym) => List.range xs.length) Poly.list_indices hidx)

theorem nOf_poly : Poly nOf := Poly.comp (f := symNat) symNat_poly (tok_poly Poly.identity (Automatic.Poly.const 0))
theorem qOf_poly : Poly qOf := Poly.comp (f := symNat) symNat_poly (tok_poly Poly.identity (Automatic.Poly.const 1))
theorem mOf_poly : Poly mOf :=
  Poly.comp (f := symNat) symNat_poly (tok_poly Poly.identity (nat_add_poly (Automatic.Poly.const 3) nOf_poly))
theorem sOf_poly : Poly sOf :=
  nat_add_poly (Automatic.Poly.const 2) (nat_mul_poly qOf_poly (nat_add_poly qOf_poly (Automatic.Poly.const 1)))
theorem RpOf_poly : Poly RpOf :=
  drop_poly Poly.identity (nat_add_poly (Automatic.Poly.const 4) nOf_poly)
theorem EBOf_poly : Poly EBOf := take_poly RpOf_poly (nat_mul_poly mOf_poly sOf_poly)
theorem FBOf_poly : Poly FBOf :=
  take_poly (drop_poly RpOf_poly (nat_mul_poly mOf_poly sOf_poly)) (nat_mul_poly nOf_poly qOf_poly)
theorem labOf_poly : Poly labOf := take_poly (drop_poly Poly.identity (Automatic.Poly.const 3)) nOf_poly
theorem epsOf_poly : Poly epsOf :=
  tok_poly RpOf_poly (nat_add_poly (nat_add_poly (nat_mul_poly mOf_poly sOf_poly)
    (nat_mul_poly nOf_poly qOf_poly)) (Automatic.Poly.const 1))

theorem rows_poly : Poly (fun R : List (List (List Sym)) => R.map (fun r => r.map symRat)) :=
  Poly.list_map (f := fun (_ : List (List (List Sym))) (r : List (List Sym)) => r.map symRat)
    (Poly.list_map (f := fun _ u => symRat u) (Poly.comp symRat_poly Poly.snd) Poly.snd)
    Poly.identity

theorem parseEdge_poly : Poly parseEdge := by
  unfold parseEdge
  exact Poly.pair (Poly.pair (Poly.comp symNat_poly (tok_poly Poly.identity (Automatic.Poly.const 0)))
      (Poly.comp symNat_poly (tok_poly Poly.identity (Automatic.Poly.const 1))))
    (Poly.comp rows_poly (Poly.comp (splitT_poly [] nil_eq_poly)
      (drop_poly Poly.identity (Automatic.Poly.const 2))))

theorem parseTok_poly : Poly parseTok := by
  unfold parseTok
  refine Poly.pair (Poly.pair nOf_poly qOf_poly) (Poly.pair ?_ (Poly.pair ?_ ?_))
  · exact Poly.comp rows_poly (chunk_poly labOf_poly qOf_poly FBOf_poly)
  · exact Poly.list_map (f := fun _ b => parseEdge b) (Poly.comp parseEdge_poly Poly.snd)
      (chunk_poly (take_poly RpOf_poly mOf_poly) sOf_poly EBOf_poly)
  · exact Poly.comp symRat_poly epsOf_poly

theorem parseIn_poly : Poly parseIn := by
  unfold parseIn
  exact Poly.comp parseTok_poly (Poly.comp (splitT_poly 3 (sym_eq_poly 3))
    (append_poly Poly.identity (Automatic.Poly.const [3])))

theorem length_flatMap_const {β γ : Type} (f : β → List γ) (c : ℕ) :
    ∀ xs : List β, (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      length_flatMap_const f c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [Nat.succ_mul]; ring

theorem chunk_flatMap {β γ : Type} (f : β → List γ) (s : ℕ) :
    ∀ xs : List β, (∀ x ∈ xs, (f x).length = s) →
      (List.range xs.length).map (fun i => ((xs.flatMap f).drop (i * s)).take s) = xs.map f
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := chunk_flatMap f s xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    congr 1
    · simp [List.flatMap_cons, ← hx]
    · rw [← ih]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.flatMap_cons]
      rw [show (i + 1) * s = (f x).length + i * s by rw [hx]; ring, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      simp

theorem tab_rows {q : ℕ} (A : Fin q → Fin q → ℚ) :
    (splitT [] ((rowsL A).flatMap (fun r => r.map encRat ++ [[]]))).map (fun r => r.map symRat)
      = tabOf A := by
  rw [splitT_flatMap ([] : List Sym) (fun r => r.map encRat) (rowsL A) (by
      intro r _ hm
      rw [List.mem_map] at hm
      obtain ⟨q, _, hq⟩ := hm
      exact encRat_ne_nil q hq)]
  simp [rowsL, tabOf, List.ofFn_eq_map, List.map_map, Function.comp_def, symRat_encRat]

def blk {n q : ℕ} (Φ : Instance n q ℚ) (e : Fin n × Fin n) : List (List Sym) :=
  encNat e.1.val :: encNat e.2.val ::
    (rowsL (Φ.interaction e.1 e.2)).flatMap (fun r => r.map encRat ++ [[]])

def EBt {n q : ℕ} (Φ : Instance n q ℚ) : List (List Sym) := (edgesSorted Φ).flatMap (blk Φ)
def FBt {n q : ℕ} (Φ : Instance n q ℚ) : List (List Sym) :=
  (List.finRange n).flatMap (fun v => (List.ofFn (Φ.field v)).map encRat)
def preT {n q : ℕ} (Φ : Instance n q ℚ) : List (List Sym) :=
  [encNat n, encNat q, encNat n] ++ (List.finRange n).map (fun v => encNat v.val) ++
    [encNat (edges Φ).card]

def toks {n q : ℕ} (Φ : Instance n q ℚ) (ε : ℚ) : List (List Sym) :=
  preT Φ ++ (EBt Φ ++ (FBt Φ ++ [[], encRat ε]))

theorem blk_length {n q : ℕ} (Φ : Instance n q ℚ) (e : Fin n × Fin n) :
    (blk Φ e).length = 2 + q * (q + 1) := by
  rw [blk, List.length_cons, List.length_cons,
    length_flatMap_const _ (q + 1) _ (by intro r hr; simp [rowsL] at hr ⊢; obtain ⟨a, rfl⟩ := hr; simp)]
  simp [rowsL]; ring

theorem EBt_length {n q : ℕ} (Φ : Instance n q ℚ) :
    (EBt Φ).length = (edgesSorted Φ).length * (2 + q * (q + 1)) :=
  length_flatMap_const _ _ _ (fun e _ => blk_length Φ e)

theorem FBt_length {n q : ℕ} (Φ : Instance n q ℚ) : (FBt Φ).length = n * q := by
  rw [FBt, length_flatMap_const _ q _ (by intro v _; simp)]
  simp

theorem preT_length {n q : ℕ} (Φ : Instance n q ℚ) : (preT Φ).length = 4 + n := by
  simp [preT]; ring

theorem toks_no3 {n q : ℕ} (Φ : Instance n q ℚ) (ε : ℚ) : ∀ t ∈ toks Φ ε, (3 : Sym) ∉ t := by
  have hN : ∀ k, (3 : Sym) ∉ encNat k := fun k => not_mem_of_lt (encNat_lt k) 3 (by decide)
  intro t ht
  simp only [toks, preT, EBt, FBt, blk, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_flatMap, List.not_mem_nil, or_false] at ht
  aesop (add norm simp [hN, three_not_mem_encRat])

theorem edgesSorted_length {n q : ℕ} (Φ : Instance n q ℚ) :
    (edgesSorted Φ).length = (edges Φ).card := by
  simp [edgesSorted]

theorem blk_enc {n q : ℕ} (Φ : Instance n q ℚ) (e : Fin n × Fin n) :
    (blk Φ e).flatMap (fun t => t ++ [3]) =
      encNat e.1.val ++ [3] ++ encNat e.2.val ++ [3] ++ encMatrix (Φ.interaction e.1 e.2) := by
  have key : encMatrix (Φ.interaction e.1 e.2) = matL (rowsL (Φ.interaction e.1 e.2)) :=
    encMat_eq (Φ.interaction e.1 e.2)
  rw [key, matL_eq]
  simp [blk, List.flatMap_cons]

theorem enc_toks {n q : ℕ} (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (ε : ℚ) :
    inputEncoding Φ ε ++ [3] = (toks Φ ε).flatMap (fun t => t ++ [3]) := by
  simp only [inputEncoding, encInstance, hact, Fin.sort_univ, Finset.card_univ, Fintype.card_fin,
    toks, preT, EBt, FBt, encVec_eq, vecL, List.flatMap_append, List.flatMap_assoc, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, blk_enc, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, edgesSorted]

theorem parseTok_toks {n q : ℕ} (Φ : Instance n q ℚ) (ε : ℚ) :
    parseTok (toks Φ ε) = rawOf Φ ε := by
  have hpre := preT_length Φ
  have hE := EBt_length Φ
  have hF := FBt_length Φ
  have hn : nOf (toks Φ ε) = n := by
    simp [nOf, tok, toks, preT, symNat_encNat]
  have hq : qOf (toks Φ ε) = q := by
    simp [qOf, tok, toks, preT, symNat_encNat]
  have hm : mOf (toks Φ ε) = (edgesSorted Φ).length := by
    rw [mOf, hn, tok, toks, List.getElem?_append_left (by omega), show 3 + n = n + 1 + 1 + 1 by omega]
    simp [preT, symNat_encNat, edgesSorted_length]
  have hs : sOf (toks Φ ε) = 2 + q * (q + 1) := by rw [sOf, hq]
  have hR : RpOf (toks Φ ε) = EBt Φ ++ (FBt Φ ++ [[], encRat ε]) := by
    rw [RpOf, hn, toks, ← hpre, List.drop_left]
  have hEB : EBOf (toks Φ ε) = EBt Φ := by
    rw [EBOf, hR, hm, hs, ← hE, List.take_left]
  have hFB : FBOf (toks Φ ε) = FBt Φ := by
    rw [FBOf, hR, hm, hs, hn, hq, ← hE, List.drop_left, ← hF, List.take_left]
  have hlab : (labOf (toks Φ ε)).length = n := by
    rw [labOf, hn, List.length_take, List.length_drop]
    simp [toks, preT]
  have hidx : ((RpOf (toks Φ ε)).take (mOf (toks Φ ε))).length = (edgesSorted Φ).length := by
    rw [List.length_take, hR, hm]
    simp only [List.length_append, hE]
    have : (edgesSorted Φ).length ≤ (edgesSorted Φ).length * (2 + q * (q + 1)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have heps : epsOf (toks Φ ε) = encRat ε := by
    rw [epsOf, hR, hm, hs, hn, hq, tok, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hE, hF, show ∀ a b : ℕ, a + b + 1 - a - b = 1 from fun a b => by omega]
  unfold parseTok
  rw [hn, hq, hFB, hEB, heps, symRat_encRat]
  simp only [rawOf, edgeL]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp only
    unfold chunk
    have hc := chunk_flatMap (fun v => (List.ofFn (Φ.field v)).map encRat) q (List.finRange n)
      (by intro v _; simp)
    simp only [List.length_finRange] at hc
    rw [hlab, FBt, hc]
    simp only [List.map_map]
    apply List.map_congr_left
    intro u _
    simp [List.ofFn_eq_map, List.map_map, Function.comp_def, symRat_encRat]
  · simp only
    unfold chunk
    rw [hidx, hs, EBt, chunk_flatMap _ _ (edgesSorted Φ) (fun e _ => blk_length Φ e), List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, parseEdge, blk, tok, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, symNat_encNat, List.drop_succ_cons, List.drop_zero]
    rw [tab_rows]

theorem parseIn_correct {n q : ℕ} (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (ε : ℚ) :
    parseIn (inputEncoding Φ ε) = rawOf Φ ε := by
  have h := splitT_flatMap (3 : Sym) id (toks Φ ε) (toks_no3 Φ ε)
  simp only [id, List.map_id] at h
  rw [parseIn, enc_toks Φ hact ε, h, parseTok_toks Φ ε]

end PARSE

theorem parse_exists : ∃ parseIn : List Sym → RawIn, Poly parseIn ∧
    ∀ {n q : ℕ} (Φ : Instance n q ℚ), Φ.active = Finset.univ → ∀ ε : ℚ,
      parseIn (inputEncoding Φ ε) = rawOf Φ ε :=
  ⟨PARSE.parseIn, PARSE.parseIn_poly, fun Φ hact ε => PARSE.parseIn_correct Φ hact ε⟩

end MSCAlg

end

open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.Bridge in
theorem solution : ∃ parseIn : List Sym → MSCAlg.RawIn, Poly parseIn ∧
    ∀ {n q : ℕ} (Φ : Instance n q ℚ), Φ.active = Finset.univ → ∀ ε : ℚ,
      parseIn (inputEncoding Φ ε) = MSCAlg.rawOf Φ ε :=
  MSCAlg.parse_exists
