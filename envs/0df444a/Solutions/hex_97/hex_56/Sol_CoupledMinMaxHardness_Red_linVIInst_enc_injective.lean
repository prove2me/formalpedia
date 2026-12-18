-- Prove2me | solution 1 for CoupledMinMaxHardness.Red.linVIInst_enc_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:17.933842+00:00
-- url     : https://prove2.me/submissions/2fb4c011-634e-4210-9e1d-eebdd55b2522

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

/-!
# Polynomial-time printers and parsers for the CoupledMinMaxHardness binary codes

Parsers, printers, prefix-freeness and injectivity for the codes `encNat`, `encInt`, `encRat`,
`encList`, `encVec`, `encMat`, `encPiece`, `encGate`, `encCircuit` and the instance codes of
`CoupledMinMaxHardness` (Bernasconi, Castiglioni, Celli, Farina, arXiv:2411.03248v3, Appendix A).
Polynomial-time certificates use the calculus of complexitylib; rationals are carried in the
encoding `Encoding.encRat` of `BuhaiPapers.Background`, whose arithmetic is certified there.
-/

set_option autoImplicit false

namespace CoupledMinMaxHardness.Codec
open Turing.MultiTapeTM

/-! ### Parsers of naturals, integers, rationals -/

theorem encNat_eq_frame (n : ℕ) : encNat n = frame n.bits := rfl

/-- Value of the leading `encNat` code. -/
def natV (w : List Bool) : ℕ := ofBits (unframe w)
/-- What follows the leading `encNat` code. -/
def natR (w : List Bool) : List Bool := dropFrame w

theorem natV_spec (n : ℕ) (r : List Bool) : natV (encNat n ++ r) = n := by
  simp only [natV, encNat_eq_frame, unframe_frame_append]
  exact LinearChoresCLS.Codec.ofBits_bits n

theorem natR_spec (n : ℕ) (r : List Bool) : natR (encNat n ++ r) = r := by
  simp only [natR, encNat_eq_frame, dropFrame_frame_append]

/-- Value of the leading `encInt` code. -/
def intV (w : List Bool) : ℤ := if w.headD false then -((natV w.tail : ℕ) : ℤ) else (natV w.tail : ℤ)
/-- What follows the leading `encInt` code. -/
def intR (w : List Bool) : List Bool := natR w.tail

theorem intV_spec (z : ℤ) (r : List Bool) : intV (encInt z ++ r) = z := by
  simp only [intV, encInt, List.cons_append, List.headD_cons, List.tail_cons, natV_spec]
  by_cases h : z < 0
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

theorem intR_spec (z : ℤ) (r : List Bool) : intR (encInt z ++ r) = r := by
  simp only [intR, encInt, List.cons_append, List.tail_cons, natR_spec]

/-- Value of the leading `encRat` code. -/
def ratV (w : List Bool) : ℚ :=
  if w.headD false then -((natV w.tail : ℚ) / (natV (intR w) : ℚ))
  else (natV w.tail : ℚ) / (natV (intR w) : ℚ)
/-- What follows the leading `encRat` code. -/
def ratR (w : List Bool) : List Bool := natR (intR w)

theorem ratV_spec (q : ℚ) (r : List Bool) : ratV (encRat q ++ r) = q := by
  unfold ratV intR
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.headD_cons,
    List.tail_cons, natV_spec, natR_spec]
  by_cases h : q.num < 0
  · simp only [h, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by
        rw [Int.cast_natCast], h2]
      push_cast; ring
    rw [this, neg_div, neg_neg, Rat.num_div_den]
  · simp only [h, decide_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by
        rw [Int.cast_natCast], h2]
    simp only [Bool.false_eq_true, if_false]
    rw [this, Rat.num_div_den]

theorem ratR_spec (q : ℚ) (r : List Bool) : ratR (encRat q ++ r) = r := by
  unfold ratR intR
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.tail_cons, natR_spec]

theorem natR_le (w : List Bool) : (natR w).length ≤ w.length := length_dropFrame_le w
theorem intR_le (w : List Bool) : (intR w).length ≤ w.length := by
  unfold intR; exact (natR_le _).trans (by simp)
theorem ratR_le (w : List Bool) : (ratR w).length ≤ w.length := by
  unfold ratR; exact (natR_le _).trans (intR_le _)

theorem encNat_ne (n : ℕ) : encNat n ≠ [] := by simp [encNat]
theorem encRat_ne (q : ℚ) : encRat q ≠ [] := by simp [encRat, encInt]
theorem encList_ne {α : Type} (f : α → List Bool) (l : List α) : encList f l ≠ [] := by
  simp [encList, encNat]

/-! ### Lists -/

/-- Parse an `encList` code with an item parser `val`/`rest`: the items and what follows. The
number of items read is capped by the length of the remaining word. -/
def listC {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) (u : List Bool) :
    List β × List Bool :=
  LinearChoresCLS.Codec.parseN val rest (min (natR u).length (natV u)) (natR u)

theorem length_le_sum {β : Type} (enc : β → List Bool) (hne : ∀ b, enc b ≠ []) (l : List β) :
    l.length ≤ (l.flatMap enc).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := List.length_pos_of_ne_nil (hne b); omega

theorem listC_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool) (hne : ∀ b, enc b ≠ [])
    (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) :
    listC val rest (encList enc xs ++ r) = (xs, r) := by
  unfold listC
  simp only [encList, List.append_assoc, natR_spec, natV_spec]
  have hlen : xs.length ≤ (xs.flatMap enc ++ r).length := by
    rw [List.length_append]; have := length_le_sum enc hne xs; omega
  rw [min_eq_right hlen]
  unfold LinearChoresCLS.Codec.parseN
  rw [LinearChoresCLS.Codec.parseN_spec val rest enc hval hrest xs [] r]; simp

theorem listC_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (hshrink : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (listC val rest w).2.length ≤ w.length :=
  (LinearChoresCLS.Codec.parseN_rest_le _ _ hshrink _ _).trans (natR_le _)

/-- Parse a vector (list) of rationals. -/
def vecP : List Bool → List ℚ × List Bool := listC ratV ratR

/-- The vector of rationals coded at the start of a word. -/
def parseVecL (w : List Bool) : List ℚ := (vecP w).1

/-- Code of a list of rationals (`encVec` on lists). -/
def encVecL (l : List ℚ) : List Bool := encList encRat l

theorem encVec_eq {d : ℕ} (z : Fin d → ℚ) : encVec z = encVecL (List.ofFn z) := rfl

theorem vecP_spec (l : List ℚ) (r : List Bool) : vecP (encVecL l ++ r) = (l, r) :=
  listC_spec ratV ratR _ encRat_ne ratV_spec ratR_spec l r

theorem parseVecL_enc {d : ℕ} (z : Fin d → ℚ) (r : List Bool) :
    parseVecL (encVec z ++ r) = List.ofFn z := by
  simp [parseVecL, encVec_eq, vecP_spec]

theorem parseVecL_enc' {d : ℕ} (z : Fin d → ℚ) : parseVecL (encVec z) = List.ofFn z := by
  simpa using parseVecL_enc z []

theorem vecP_le (w : List Bool) : (vecP w).2.length ≤ w.length := listC_le _ _ ratR_le w

theorem flatMap_map' {α β γ : Type} (f : α → β) (g : β → List γ) (l : List α) :
    (l.map f).flatMap g = l.flatMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Code of a matrix given as its list of rows. -/
def encMatL (rows : List (List ℚ)) : List Bool := encList encVecL rows

/-- The rows of a matrix. -/
def rowsL {m n : ℕ} (M : Fin m → Fin n → ℚ) : List (List ℚ) := List.ofFn fun i => List.ofFn (M i)

theorem encMat_eq {m n : ℕ} (M : Fin m → Fin n → ℚ) : encMat M = encMatL (rowsL M) := by
  simp only [encMat, encMatL, rowsL, encList, List.length_ofFn, encVec_eq]
  congr 1
  have : (List.ofFn fun i => List.ofFn (M i)) = (List.ofFn M).map List.ofFn := by
    rw [List.map_ofFn]; rfl
  rw [this, flatMap_map']

/-- Parse a matrix as a list of rows. -/
def rowsP : List Bool → List (List ℚ) × List Bool :=
  listC (fun u => (vecP u).1) (fun u => (vecP u).2)

theorem rowsP_spec (rows : List (List ℚ)) (r : List Bool) :
    rowsP (encMatL rows ++ r) = (rows, r) :=
  listC_spec _ _ encVecL (fun l => encList_ne _ _) (fun b r => by simp [vecP_spec])
    (fun b r => by simp [vecP_spec]) rows r

theorem rowsP_le (w : List Bool) : (rowsP w).2.length ≤ w.length := listC_le _ _ vecP_le w

/-- A pair of vectors coded one after the other (`encVec x ++ encVec y`). -/
def pairP (w : List Bool) : List ℚ × List ℚ := ((vecP w).1, (vecP (vecP w).2).1)

theorem pairP_spec {d : ℕ} (x y : Fin d → ℚ) (r : List Bool) :
    pairP (encVec x ++ encVec y ++ r) = (List.ofFn x, List.ofFn y) := by
  simp [pairP, encVec_eq, vecP_spec]

theorem pairP_ans {d : ℕ} (x y : Fin d → ℚ) :
    pairP (encAnsPair (some (x, y))).tail = (List.ofFn x, List.ofFn y) := by
  simpa [encAnsPair] using pairP_spec x y []

/-! ### LinVI instances -/

/-- Parse a LinVI instance: the dimension (capped by the input length), the rows of `D`, and `c`. -/
def parseLinVI (w : List Bool) : ℕ × List (List ℚ) × List ℚ :=
  (min w.length (natV w), (rowsP (natR w)).1, (vecP (rowsP (natR w)).2).1)

theorem linVI_d_le (I : LinVIInst) : I.d ≤ I.enc.length := by
  have h1 := length_le_sum (fun r : Fin I.d → ℚ => encVec r) (fun _ => encList_ne _ _)
    (List.ofFn I.D)
  simp only [List.length_ofFn] at h1
  simp only [LinVIInst.enc, encMat, encList, List.length_append, List.length_ofFn]
  omega

theorem parseLinVI_enc (I : LinVIInst) (r : List Bool) :
    parseLinVI (I.enc ++ r) = (I.d, rowsL I.D, List.ofFn I.c) := by
  have hd := linVI_d_le I
  simp only [parseLinVI, LinVIInst.enc, List.append_assoc, natV_spec, natR_spec, encMat_eq,
    rowsP_spec, encVec_eq, vecP_spec]
  simp only [LinVIInst.enc, List.length_append, encMat_eq, encVec_eq] at hd
  congr 1
  simp only [List.length_append]; omega

/-! ### Prefix codes and injectivity -/

/-- `f` is a prefix code: a code followed by anything determines the coded value and the rest. -/
def PrefixCode {α : Type} (f : α → List Bool) : Prop :=
  ∀ (a b : α) (r r' : List Bool), f a ++ r = f b ++ r' → a = b ∧ r = r'

theorem PrefixCode.injective {α : Type} {f : α → List Bool} (h : PrefixCode f) :
    Function.Injective f :=
  fun a b hab => (h a b [] [] (by simpa using hab)).1

theorem PrefixCode.of_parser {α : Type} {f : α → List Bool} (val : List Bool → α)
    (rest : List Bool → List Bool) (hv : ∀ a r, val (f a ++ r) = a)
    (hr : ∀ a r, rest (f a ++ r) = r) : PrefixCode f :=
  fun a b r r' h => ⟨by rw [← hv a r, h, hv], by rw [← hr a r, h, hr]⟩

theorem encNat_prefix : PrefixCode encNat := .of_parser natV natR natV_spec natR_spec
theorem encInt_prefix : PrefixCode encInt := .of_parser intV intR intV_spec intR_spec
theorem encRat_prefix : PrefixCode encRat := .of_parser ratV ratR ratV_spec ratR_spec

theorem flatMap_prefix {α : Type} {f : α → List Bool} (hf : PrefixCode f) :
    ∀ (a b : List α) (r r' : List Bool), a.length = b.length →
      a.flatMap f ++ r = b.flatMap f ++ r' → a = b ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: a, y :: b, r, r', hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := hf x y _ _ h
    obtain ⟨rfl, h2⟩ := flatMap_prefix hf a b r r' (by simpa using hl) h1
    exact ⟨rfl, h2⟩

theorem encList_prefix {α : Type} {f : α → List Bool} (hf : PrefixCode f) :
    PrefixCode (encList f) := by
  intro a b r r' h
  simp only [encList, List.append_assoc] at h
  obtain ⟨hl, h⟩ := encNat_prefix a.length b.length _ _ h
  exact flatMap_prefix hf a b r r' hl h

theorem PrefixCode.comp_inj {α β : Type} {f : α → List Bool} (hf : PrefixCode f) {g : β → α}
    (hg : Function.Injective g) : PrefixCode (fun b => f (g b)) :=
  fun a b r r' h => ⟨hg (hf _ _ _ _ h).1, (hf _ _ _ _ h).2⟩

theorem encVec_prefix (d : ℕ) : PrefixCode (fun v : Fin d → ℚ => encVec v) := by
  intro a b r r' h
  obtain ⟨h1, h2⟩ := encList_prefix encRat_prefix (List.ofFn a) (List.ofFn b) r r' h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem encMat_prefix (m n : ℕ) : PrefixCode (fun M : Fin m → Fin n → ℚ => encMat M) := by
  intro a b r r' h
  obtain ⟨h1, h2⟩ := encList_prefix (encVec_prefix n) (List.ofFn a) (List.ofFn b) r r' h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem encVec_injective (d : ℕ) : Function.Injective (fun v : Fin d → ℚ => encVec v) :=
  (encVec_prefix d).injective

theorem encPiece_prefix (d : ℕ) : PrefixCode (fun h : RPiece d => encPiece h) := by
  rintro ⟨B, b1, b2, c⟩ ⟨B', b1', b2', c'⟩ r r' h
  simp only [encPiece, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encMat_prefix d d B B' _ _ h
  obtain ⟨rfl, h2⟩ := encVec_prefix d b1 b1' _ _ h1
  obtain ⟨rfl, h3⟩ := encVec_prefix d b2 b2' _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix c c' _ _ h3
  exact ⟨rfl, h4⟩

/-- Parse a gate (any tag `≥ 5` reads as `scale`). -/
def gateV (w : List Bool) : Gate :=
  match natV w with
  | 0 => .input (natV (natR w))
  | 1 => .const (ratV (natR w))
  | 2 => .add (natV (natR w)) (natV (natR (natR w)))
  | 3 => .mul (natV (natR w)) (natV (natR (natR w)))
  | 4 => .max (natV (natR w)) (natV (natR (natR w)))
  | _ => .scale (ratV (natR w)) (natV (ratR (natR w)))

/-- What follows a gate code. -/
def gateR (w : List Bool) : List Bool :=
  match natV w with
  | 0 => natR (natR w)
  | 1 => ratR (natR w)
  | 2 => natR (natR (natR w))
  | 3 => natR (natR (natR w))
  | 4 => natR (natR (natR w))
  | _ => natR (ratR (natR w))

theorem gateV_spec (g : Gate) (r : List Bool) : gateV (encGate g ++ r) = g := by
  cases g <;> simp [gateV, encGate, List.append_assoc, natV_spec, natR_spec, ratV_spec,
    ratR_spec]

theorem gateR_spec (g : Gate) (r : List Bool) : gateR (encGate g ++ r) = r := by
  cases g <;> simp [gateR, encGate, List.append_assoc, natV_spec, natR_spec, ratV_spec,
    ratR_spec]

theorem encGate_prefix : PrefixCode encGate := .of_parser gateV gateR gateV_spec gateR_spec

theorem encGate_ne (g : Gate) : encGate g ≠ [] := by
  cases g <;> simp [encGate, encNat]

theorem encCircuit_prefix : PrefixCode encCircuit := by
  rintro ⟨g, o⟩ ⟨g', o'⟩ r r' h
  simp only [encCircuit, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encList_prefix encGate_prefix g g' _ _ h
  obtain ⟨rfl, h2⟩ := encList_prefix encNat_prefix o o' _ _ h1
  exact ⟨rfl, h2⟩

theorem mmcore_prefix : PrefixCode MMCore.enc := by
  rintro ⟨d, f, gr, g1, g2⟩ ⟨d', f', gr', g1', g2'⟩ r r' h
  simp only [MMCore.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encCircuit_prefix f f' _ _ h1
  obtain ⟨rfl, h3⟩ := encCircuit_prefix gr gr' _ _ h2
  obtain ⟨rfl, h4⟩ := encList_prefix (encPiece_prefix d) g1 g1' _ _ h3
  obtain ⟨rfl, h5⟩ := encList_prefix (encPiece_prefix d) g2 g2' _ _ h4
  exact ⟨rfl, h5⟩

theorem linVIInst_prefix : PrefixCode LinVIInst.enc := by
  rintro ⟨d, D, c⟩ ⟨d', D', c'⟩ r r' h
  simp only [LinVIInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encMat_prefix d d D D' _ _ h1
  obtain ⟨rfl, h3⟩ := encVec_prefix d c c' _ _ h2
  exact ⟨rfl, h3⟩

theorem lmmInst_prefix : PrefixCode LMMInst.enc := by
  rintro ⟨c, a1, a2, a3, a4, a5⟩ ⟨c', b1, b2, b3, b4, b5⟩ r r' h
  simp only [LMMInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := mmcore_prefix c c' _ _ h
  obtain ⟨rfl, h2⟩ := encRat_prefix a1 b1 _ _ h1
  obtain ⟨rfl, h3⟩ := encRat_prefix a2 b2 _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix a3 b3 _ _ h3
  obtain ⟨rfl, h5⟩ := encRat_prefix a4 b4 _ _ h4
  obtain ⟨rfl, h6⟩ := encRat_prefix a5 b5 _ _ h5
  exact ⟨rfl, h6⟩

theorem gdaInst_prefix : PrefixCode GDAInst.enc := by
  rintro ⟨c, a1, a2, a3, a4⟩ ⟨c', b1, b2, b3, b4⟩ r r' h
  simp only [GDAInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := mmcore_prefix c c' _ _ h
  obtain ⟨rfl, h2⟩ := encRat_prefix a1 b1 _ _ h1
  obtain ⟨rfl, h3⟩ := encRat_prefix a2 b2 _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix a3 b3 _ _ h3
  obtain ⟨rfl, h5⟩ := encRat_prefix a4 b4 _ _ h4
  exact ⟨rfl, h5⟩

theorem qviInst_prefix : PrefixCode QVIInst.enc := by
  rintro ⟨d, n, F, A, b, a1, a2, a3, a4⟩ ⟨d', n', F', A', b', b1, b2, b3, b4⟩ r r' h
  simp only [QVIInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encNat_prefix n n' _ _ h1
  obtain ⟨rfl, h3⟩ := encCircuit_prefix F F' _ _ h2
  obtain ⟨rfl, h4⟩ := encCircuit_prefix A A' _ _ h3
  obtain ⟨rfl, h5⟩ := encCircuit_prefix b b' _ _ h4
  obtain ⟨rfl, h6⟩ := encRat_prefix a1 b1 _ _ h5
  obtain ⟨rfl, h7⟩ := encRat_prefix a2 b2 _ _ h6
  obtain ⟨rfl, h8⟩ := encRat_prefix a3 b3 _ _ h7
  obtain ⟨rfl, h9⟩ := encRat_prefix a4 b4 _ _ h8
  exact ⟨rfl, h9⟩

theorem linVIInst_enc_injective : Function.Injective LinVIInst.enc := linVIInst_prefix.injective
theorem lmmInst_enc_injective : Function.Injective LMMInst.enc := lmmInst_prefix.injective
theorem gdaInst_enc_injective : Function.Injective GDAInst.enc := gdaInst_prefix.injective
theorem qviInst_enc_injective : Function.Injective QVIInst.enc := qviInst_prefix.injective
theorem mmcore_enc_injective : Function.Injective MMCore.enc := mmcore_prefix.injective
theorem encCircuit_injective : Function.Injective encCircuit := encCircuit_prefix.injective

/-- The two vectors of a pair answer are determined by its code. -/
theorem encAnsPair_some_inj {d : ℕ} {x y x' y' : Fin d → ℚ}
    (h : encAnsPair (some (x, y)) = encAnsPair (some (x', y'))) : x = x' ∧ y = y' := by
  simp only [encAnsPair, List.cons.injEq, true_and] at h
  have h' : encVec x ++ (encVec y ++ []) = encVec x' ++ (encVec y' ++ []) := by simpa using h
  obtain ⟨rfl, h2⟩ := encVec_prefix d x x' _ _ h'
  obtain ⟨rfl, -⟩ := encVec_prefix d y y' _ _ h2
  exact ⟨rfl, rfl⟩

theorem encAnsPair_some_ne_none {d : ℕ} (p : (Fin d → ℚ) × (Fin d → ℚ)) :
    encAnsPair (some p) ≠ encAnsPair (d := d) none := by
  simp [encAnsPair]

end CoupledMinMaxHardness.Codec

theorem solution : Function.Injective CoupledMinMaxHardness.LinVIInst.enc :=
  CoupledMinMaxHardness.Codec.linVIInst_enc_injective
