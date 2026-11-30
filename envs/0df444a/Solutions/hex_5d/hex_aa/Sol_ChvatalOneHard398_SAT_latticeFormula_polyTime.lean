-- Prove2me | solution 1 for ChvatalOneHard398.SAT.latticeFormula_polyTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:53:15.553631+00:00
-- url     : https://prove2.me/submissions/3bb36747-44a4-4bb9-959a-dc8d8b9eadff

import Mathlib
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
import Theorems.hex_e3.hex_de.Thm_ChvatalOneHard398_SAT_Bridge_polyTime_of_poly
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem poly_of_enc {α β : Type} [Coding α] [Coding β] (f : α → β)
    (h : ∀ a, enc (f a) = enc a) : Poly f :=
  ⟨(PolyProgram.identity enc).recode id (fun _ => rfl) (fun a => (h a).symm)⟩
theorem foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp
theorem enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x
theorem enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x
theorem enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h
theorem enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h
theorem size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_succ, pow_add]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith
theorem div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_nat_div {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp div_base (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mod {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp mod_base (Poly.pair ha hb)
theorem sum_base : Poly (fun l : List ℕ => l.sum) := by
  have := FptBridge.poly_foldl_grow (α := List ℕ) (β := ℕ) (γ := ℕ) (op := fun _ g b => g + b)
    (xs := fun l => l) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) 1 0
    (by intro a g b; simp only [enc_nat, Polynomial.eval_zero]; have := size_add g b; omega)
  simpa [List.sum_eq_foldl_nat] using this
@[fun_prop] theorem poly_list_sum {l : α → List ℕ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp sum_base h
theorem bits_base : Poly (Nat.bits : ℕ → List Bool) := Poly.of_program PolyProgram.natAsList
theorem size_base : Poly Nat.size := Poly.of_program PolyProgram.natSize
@[fun_prop] theorem poly_bits {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).bits) :=
  Poly.comp bits_base h
@[fun_prop] theorem poly_size {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).size) :=
  Poly.comp size_base h
theorem testBit_eq_bits_getD (n i : ℕ) : n.testBit i = n.bits.getD i false := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]
@[fun_prop] theorem poly_testBit {n i : α → ℕ} (hn : Poly n) (hi : Poly i) :
    Poly (fun x => (n x).testBit (i x)) := by
  have : (fun x => (n x).testBit (i x)) = fun x => ((n x).bits)[i x]?.getD false := by
    funext x; rw [testBit_eq_bits_getD, List.getD_eq_getElem?_getD]
  rw [this]; fun_prop
theorem bitValue_pow (n : ℕ) : QMCNumericRuntime.bitValue (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => simp [QMCNumericRuntime.bitValue]
  | succ n ih => simp [List.replicate_succ, QMCNumericRuntime.bitValue, ih, pow_succ]; ring
@[fun_prop] theorem poly_pow_length {β : Type} [Coding β] [Inhabited β] {l : α → List β} (h : Poly l) :
    Poly (fun x => 2 ^ (l x).length) := by
  have : (fun x => 2 ^ (l x).length) =
      fun x => QMCNumericRuntime.bitValue ((l x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← bitValue_pow]; simp
  rw [this]
  have hb := QMCNumericRuntime.bitValue_poly
  fun_prop
theorem int_add_base : Poly (fun x : ℤ × ℤ => x.1 + x.2) := Poly.of_program PolyProgram.intAdd
theorem int_sub_base : Poly (fun x : ℤ × ℤ => x.1 - x.2) := Poly.of_program PolyProgram.intSub
theorem int_mul_base : Poly (fun x : ℤ × ℤ => x.1 * x.2) := Poly.of_program PolyProgram.intMul
theorem int_neg_base : Poly (fun x : ℤ => -x) := Poly.of_program PolyProgram.intNeg
theorem int_ofNat_base : Poly (fun x : ℕ => (x : ℤ)) := Poly.of_program PolyProgram.intOfNat
theorem int_abs_base : Poly (fun x : ℤ => x.natAbs) := Poly.of_program PolyProgram.intAbs
theorem int_lt_base : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := Poly.of_program PolyProgram.intLT
theorem int_eq_base : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := Poly.of_program PolyProgram.intEQ
@[fun_prop] theorem poly_int_add {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x + b x) := Poly.comp int_add_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_sub {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x - b x) := Poly.comp int_sub_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_mul {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x * b x) := Poly.comp int_mul_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_neg {a : α → ℤ} (ha : Poly a) : Poly (fun x => -a x) :=
  Poly.comp int_neg_base ha
@[fun_prop] theorem poly_int_ofNat {a : α → ℕ} (ha : Poly a) : Poly (fun x => (a x : ℤ)) :=
  Poly.comp int_ofNat_base ha
@[fun_prop] theorem poly_int_natAbs {a : α → ℤ} (ha : Poly a) : Poly (fun x => (a x).natAbs) :=
  Poly.comp int_abs_base ha
@[fun_prop] theorem poly_int_lt {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x < b x)) := Poly.comp int_lt_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_eq {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x = b x)) := Poly.comp int_eq_base (Poly.pair ha hb)
theorem int_emod_nat (z : ℤ) (D : ℕ) (hD : 0 < D) : z % (D:ℤ) = if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hneg : ¬ (0 ≤ -(n:ℤ)) := by omega
    rw [if_neg hneg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hn' : (n:ℤ) = D * (n / D : ℕ) + (n % D : ℕ) := by exact_mod_cast (Nat.div_add_mod n D).symm
    have hs : n % D < D := Nat.mod_lt _ hD
    split_ifs with h0
    · rw [h0] at hn'
      have : -(n:ℤ) = D * (-((n / D : ℕ) : ℤ)) := by rw [hn']; ring
      rw [this, Int.mul_emod_right]
    · have : -(n:ℤ) = ((D - n % D : ℕ) : ℤ) + D * (-((n / D : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub hs.le]; rw [hn']; ring
      rw [this, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt <;> omega
theorem int_emod_nat' (z : ℤ) (D : ℕ) : z % (D:ℤ) = if D = 0 then z else if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  by_cases h : D = 0
  · subst h; simp
  · rw [if_neg h]; exact int_emod_nat z D (Nat.pos_of_ne_zero h)
@[fun_prop] theorem poly_int_emod {z : α → ℤ} {D : α → ℕ} (hz : Poly z) (hD : Poly D) :
    Poly (fun x => z x % (D x : ℤ)) := by
  have : (fun x => z x % (D x : ℤ)) = fun x => if D x = 0 then z x else if 0 ≤ z x then
      (((z x).natAbs % D x : ℕ) : ℤ) else (if (z x).natAbs % D x = 0 then 0 else ((D x - (z x).natAbs % D x : ℕ) : ℤ)) := by
    funext x; exact int_emod_nat' _ _
  rw [this]
  have h0 : Poly (fun x => decide (0 ≤ z x)) := by
    have : (fun x => decide (0 ≤ z x)) = fun x => !decide (z x < 0) := by
      funext x; by_cases hx : z x < 0 <;> simp [hx] <;> omega
    rw [this]; fun_prop
  fun_prop
@[fun_prop] theorem poly_int_toNat {z : α → ℤ} (hz : Poly z) : Poly (fun x => (z x).toNat) := by
  have : (fun x => (z x).toNat) = fun x => if decide (z x < 0) then 0 else (z x).natAbs := by
    funext x; split_ifs with h
    · simp at h; omega
    · simp at h; omega
  rw [this]; fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
theorem Poly.of_enc_eq {α β β' : Type} [Coding α] [Coding β] [Coding β'] {f : α → β} {g : α → β'} (hg : Poly g)
    (h : ∀ a, enc (f a) = enc (g a)) : Poly f :=
  ⟨hg.program.recode id (fun _ => rfl) (fun a => (h a).symm)⟩
def insSorted (s : List ℕ) (x : ℕ) : List ℕ := s.filter (· < x) ++ [x] ++ s.filter (x < ·)
def sdN (l : List ℕ) : List ℕ := l.toFinset.sort (· ≤ ·)
theorem insSorted_pairwise (s : List ℕ) (x : ℕ) (hs : s.Pairwise (· < ·)) :
    (insSorted s x).Pairwise (· < ·) := by
  unfold insSorted
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hs.filter _, by simp, ?_⟩, hs.filter _, ?_⟩
  · intro a ha b hb; simp at ha hb; omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq] at ha hb
    rcases ha with ⟨_, ha⟩ | rfl <;> omega
theorem mem_insSorted (s : List ℕ) (x y : ℕ) : y ∈ insSorted s x ↔ y ∈ s ∨ y = x := by
  unfold insSorted
  simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro ((⟨h, _⟩ | h) | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · rcases lt_trichotomy y x with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h, h1⟩
    · exact Or.inl (Or.inr h)
theorem foldl_insSorted (l s : List ℕ) (hs : s.Pairwise (· < ·)) :
    (l.foldl insSorted s).Pairwise (· < ·) ∧ ∀ y, y ∈ l.foldl insSorted s ↔ y ∈ s ∨ y ∈ l := by
  induction l generalizing s with
  | nil => simp [hs]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (insSorted s x) (insSorted_pairwise s x hs)
    refine ⟨h1, fun y => ?_⟩
    simp only [List.foldl_cons, h2, mem_insSorted, List.mem_cons]
    tauto
theorem foldl_insSorted_eq (l : List ℕ) : l.foldl insSorted [] = sdN l := by
  obtain ⟨h1, h2⟩ := foldl_insSorted l [] List.Pairwise.nil
  unfold sdN
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact h1.imp (fun h => le_of_lt h)
  · exact Finset.pairwise_sort _ _
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact h1.imp (fun h => ne_of_lt h)
    · exact Finset.sort_nodup _ _
    · ext y; simp [h2]
theorem poly_sdN_base : Poly sdN := by
  have hfun : sdN = fun l => l.foldl (fun s x => insSorted s x) [] := by
    funext l; rw [← foldl_insSorted_eq]
  rw [hfun]
  have hstep : Poly (fun p : List ℕ × (List ℕ × ℕ) => insSorted p.2.1 p.2.2) := by
    unfold insSorted; fun_prop
  refine foldl_inv (op := fun (_ : List ℕ) s x => insSorted s x) (xs := fun l => l)
    (g0 := fun _ => []) hstep (by fun_prop) (by fun_prop)
    (fun a _ g => g.Pairwise (· < ·) ∧ ∀ y ∈ g, y ∈ a) (fun a => by simp) ?_
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro a k g b ⟨hg1, hg2⟩ hb
    refine ⟨insSorted_pairwise g b hg1, fun y hy => ?_⟩
    rcases (mem_insSorted g b y).1 hy with h | h
    · exact hg2 y h
    · exact h ▸ hb
  · intro a k g ⟨hg1, hg2⟩ _
    have hlen : g.length ≤ a.length := by
      have hnd : g.Nodup := hg1.imp (fun h => ne_of_lt h)
      rw [← List.toFinset_card_of_nodup hnd]
      calc g.toFinset.card ≤ a.toFinset.card := Finset.card_le_card (by
              intro y hy; simp at hy ⊢; exact hg2 y hy)
        _ ≤ a.length := List.toFinset_card_le a
    have hel := enc_list_le g (enc a).length (fun v hv => enc_list_mem a v (hg2 v hv))
    have hal := enc_list_length a
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    calc (enc g).length ≤ g.length * (2 * (enc a).length + 1) := hel
      _ ≤ (enc a).length * (2 * (enc a).length + 1) := Nat.mul_le_mul_right _ (hlen.trans hal)
variable {α : Type} [Coding α]
theorem proj {β γ δ : Type} [Coding β] [Coding γ] [Coding δ] {v : β → γ} {p : γ → δ} {h : α → β}
    (hv : Poly v) (hp : Poly p) (hh : Poly h) : Poly (fun x => p (v (h x))) :=
  Poly.comp (f := p) (g := fun x => v (h x)) hp (Poly.comp (f := v) (g := h) hv hh)
@[fun_prop] theorem poly_sdN {l : α → List ℕ} (h : Poly l) : Poly (fun x => sdN (l x)) :=
  Poly.comp poly_sdN_base h
instance codingFinsetNat : Coding (Finset ℕ) := ⟨fun s => enc (s.sort (· ≤ ·))⟩
instance codingLiteral : Coding Literal := ⟨fun l => enc (l.var, l.pos)⟩
instance codingClause : Coding Clause := ⟨fun T => enc (orderedLiterals T)⟩
instance codingGate : Coding Gate := ⟨fun g => enc (g.inputs, g.outputs, g.table)⟩
instance codingFunctional : Coding Functional := ⟨fun X => enc (X.free, X.choices, X.gates, X.fixings)⟩
instance codingFormula : Coding Formula := ⟨fun F => enc (F.N, F.clauses)⟩
instance codingResidueResult : Coding ResidueResult := ⟨fun z => enc (z.model, z.digits, z.quotient)⟩
instance : Inhabited Formula := ⟨⟨0, []⟩⟩
theorem finset_sort_base : Poly (fun s : Finset ℕ => s.sort (· ≤ ·)) := poly_of_enc _ (fun _ => rfl)
theorem list_toFinset_base : Poly (fun l : List ℕ => l.toFinset) :=
  Poly.of_enc_eq (f := fun l : List ℕ => l.toFinset) (g := sdN) poly_sdN_base (fun _ => rfl)
@[fun_prop] theorem poly_finset_sort {s : α → Finset ℕ} (h : Poly s) :
    Poly (fun x => (s x).sort (· ≤ ·)) :=
  Poly.comp (f := fun s : Finset ℕ => s.sort (· ≤ ·)) (g := s) finset_sort_base h
@[fun_prop] theorem poly_list_toFinset {l : α → List ℕ} (h : Poly l) :
    Poly (fun x => (l x).toFinset) := Poly.comp (f := fun l : List ℕ => l.toFinset) (g := l) list_toFinset_base h
theorem lit_view : Poly (fun l : Literal => (l.var, l.pos)) := poly_of_enc _ (fun _ => rfl)
theorem lit_mk_base : Poly (fun p : ℕ × Bool => (⟨p.1, p.2⟩ : Literal)) := poly_of_enc _ (fun _ => rfl)
@[fun_prop] theorem poly_lit_var {l : α → Literal} (h : Poly l) : Poly (fun x => (l x).var) :=
  proj (v := fun l : Literal => (l.var, l.pos)) (p := fun q => q.1) lit_view Poly.fst h
@[fun_prop] theorem poly_lit_pos {l : α → Literal} (h : Poly l) : Poly (fun x => (l x).pos) :=
  proj (v := fun l : Literal => (l.var, l.pos)) (p := fun q => q.2) lit_view Poly.snd h
@[fun_prop] theorem poly_lit_mk {v : α → ℕ} {b : α → Bool} (hv : Poly v) (hb : Poly b) :
    Poly (fun x => (⟨v x, b x⟩ : Literal)) :=
  Poly.comp (f := fun p : ℕ × Bool => (⟨p.1, p.2⟩ : Literal)) (g := fun x => (v x, b x)) lit_mk_base (Poly.pair hv hb)
def litKey (l : Literal) : ℕ := 2 * l.var + if l.pos then 1 else 0
def litOfKey (k : ℕ) : Literal := ⟨k / 2, decide (k % 2 = 1)⟩
theorem orderedLiterals_toFinset (l : List Literal) :
    orderedLiterals l.toFinset = (sdN (l.map litKey)).map litOfKey := by
  unfold orderedLiterals sdN litKey litOfKey
  congr 2
  ext k; simp
theorem poly_litKey : Poly litKey := by unfold litKey; fun_prop
theorem poly_litOfKey : Poly litOfKey := by unfold litOfKey; fun_prop
theorem clause_ordered_base : Poly (fun T : Clause => orderedLiterals T) := poly_of_enc _ (fun _ => rfl)
theorem clause_toFinset_base : Poly (fun l : List Literal => l.toFinset) := by
  have hk := poly_litKey
  have ho := poly_litOfKey
  have : Poly (fun l : List Literal => (sdN (l.map litKey)).map litOfKey) := by fun_prop
  exact Poly.of_enc_eq (f := fun l : List Literal => l.toFinset) (g := fun l : List Literal => (sdN (l.map litKey)).map litOfKey) this (fun l => by
    show enc (orderedLiterals l.toFinset) = _
    rw [orderedLiterals_toFinset])
@[fun_prop] theorem poly_orderedLiterals {T : α → Clause} (h : Poly T) :
    Poly (fun x => orderedLiterals (T x)) :=
  Poly.comp (f := fun T : Clause => orderedLiterals T) (g := T) clause_ordered_base h
@[fun_prop] theorem poly_clause_toFinset {l : α → List Literal} (h : Poly l) :
    Poly (fun x => (l x).toFinset) :=
  Poly.comp (f := fun l : List Literal => l.toFinset) (g := l) clause_toFinset_base h
theorem gate_view : Poly (fun g : Gate => (g.inputs, g.outputs, g.table)) := poly_of_enc _ (fun _ => rfl)
theorem gate_mk_base : Poly (fun p : List ℕ × ℕ × List (List Bool) => (⟨p.1, p.2.1, p.2.2⟩ : Gate)) :=
  poly_of_enc _ (fun _ => rfl)
@[fun_prop] theorem poly_gate_inputs {g : α → Gate} (h : Poly g) : Poly (fun x => (g x).inputs) :=
  proj (v := fun g : Gate => (g.inputs, g.outputs, g.table)) (p := fun q => q.1) gate_view Poly.fst h
@[fun_prop] theorem poly_gate_outputs {g : α → Gate} (h : Poly g) : Poly (fun x => (g x).outputs) :=
  proj (v := fun g : Gate => (g.inputs, g.outputs, g.table)) (p := fun q => q.2.1) gate_view
    (by fun_prop) h
@[fun_prop] theorem poly_gate_table {g : α → Gate} (h : Poly g) : Poly (fun x => (g x).table) :=
  proj (v := fun g : Gate => (g.inputs, g.outputs, g.table)) (p := fun q => q.2.2) gate_view
    (by fun_prop) h
@[fun_prop] theorem poly_gate_mk {i : α → List ℕ} {o : α → ℕ} {t : α → List (List Bool)}
    (hi : Poly i) (ho : Poly o) (ht : Poly t) : Poly (fun x => (⟨i x, o x, t x⟩ : Gate)) :=
  Poly.comp (f := fun p : List ℕ × ℕ × List (List Bool) => (⟨p.1, p.2.1, p.2.2⟩ : Gate))
    (g := fun x => (i x, o x, t x)) gate_mk_base (by fun_prop)
theorem fun_view : Poly (fun X : Functional => (X.free, X.choices, X.gates, X.fixings)) :=
  poly_of_enc _ (fun _ => rfl)
theorem fun_mk_base : Poly (fun p : ℕ × List (Finset ℕ) × List Gate × List (ℕ × Bool) =>
    (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : Functional)) := poly_of_enc _ (fun _ => rfl)
@[fun_prop] theorem poly_fun_free {X : α → Functional} (h : Poly X) : Poly (fun x => (X x).free) :=
  proj (v := fun X : Functional => (X.free, X.choices, X.gates, X.fixings)) (p := fun q => q.1)
    fun_view (by fun_prop) h
@[fun_prop] theorem poly_fun_choices {X : α → Functional} (h : Poly X) : Poly (fun x => (X x).choices) :=
  proj (v := fun X : Functional => (X.free, X.choices, X.gates, X.fixings)) (p := fun q => q.2.1)
    fun_view (by fun_prop) h
@[fun_prop] theorem poly_fun_gates {X : α → Functional} (h : Poly X) : Poly (fun x => (X x).gates) :=
  proj (v := fun X : Functional => (X.free, X.choices, X.gates, X.fixings)) (p := fun q => q.2.2.1)
    fun_view (by fun_prop) h
@[fun_prop] theorem poly_fun_fixings {X : α → Functional} (h : Poly X) : Poly (fun x => (X x).fixings) :=
  proj (v := fun X : Functional => (X.free, X.choices, X.gates, X.fixings)) (p := fun q => q.2.2.2)
    fun_view (by fun_prop) h
@[fun_prop] theorem poly_fun_mk {f : α → ℕ} {c : α → List (Finset ℕ)} {g : α → List Gate}
    {z : α → List (ℕ × Bool)} (hf : Poly f) (hc : Poly c) (hg : Poly g) (hz : Poly z) :
    Poly (fun x => (⟨f x, c x, g x, z x⟩ : Functional)) :=
  Poly.comp (f := fun p : ℕ × List (Finset ℕ) × List Gate × List (ℕ × Bool) =>
    (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : Functional)) (g := fun x => (f x, c x, g x, z x)) fun_mk_base
    (by fun_prop)
theorem formula_view : Poly (fun F : Formula => (F.N, F.clauses)) := poly_of_enc _ (fun _ => rfl)
theorem formula_mk_base : Poly (fun p : ℕ × List Clause => (⟨p.1, p.2⟩ : Formula)) :=
  poly_of_enc _ (fun _ => rfl)
@[fun_prop] theorem poly_formula_N {F : α → Formula} (h : Poly F) : Poly (fun x => (F x).N) :=
  proj (v := fun F : Formula => (F.N, F.clauses)) (p := fun q => q.1) formula_view Poly.fst h
@[fun_prop] theorem poly_formula_clauses {F : α → Formula} (h : Poly F) :
    Poly (fun x => (F x).clauses) :=
  proj (v := fun F : Formula => (F.N, F.clauses)) (p := fun q => q.2) formula_view Poly.snd h
@[fun_prop] theorem poly_formula_mk {n : α → ℕ} {c : α → List Clause} (hn : Poly n) (hc : Poly c) :
    Poly (fun x => (⟨n x, c x⟩ : Formula)) :=
  Poly.comp (f := fun p : ℕ × List Clause => (⟨p.1, p.2⟩ : Formula)) (g := fun x => (n x, c x))
    formula_mk_base (Poly.pair hn hc)
theorem rr_view : Poly (fun z : ResidueResult => (z.model, z.digits, z.quotient)) :=
  poly_of_enc _ (fun _ => rfl)
theorem rr_mk_base : Poly (fun p : Functional × List ℕ × IntLinear => (⟨p.1, p.2.1, p.2.2⟩ : ResidueResult)) :=
  poly_of_enc _ (fun _ => rfl)
@[fun_prop] theorem poly_rr_model {z : α → ResidueResult} (h : Poly z) : Poly (fun x => (z x).model) :=
  proj (v := fun z : ResidueResult => (z.model, z.digits, z.quotient)) (p := fun q => q.1) rr_view
    (by fun_prop) h
@[fun_prop] theorem poly_rr_digits {z : α → ResidueResult} (h : Poly z) : Poly (fun x => (z x).digits) :=
  proj (v := fun z : ResidueResult => (z.model, z.digits, z.quotient)) (p := fun q => q.2.1) rr_view
    (by fun_prop) h
@[fun_prop] theorem poly_rr_quotient {z : α → ResidueResult} (h : Poly z) :
    Poly (fun x => (z x).quotient) :=
  proj (v := fun z : ResidueResult => (z.model, z.digits, z.quotient)) (p := fun q => q.2.2) rr_view
    (by fun_prop) h
@[fun_prop] theorem poly_rr_mk {m : α → Functional} {d : α → List ℕ} {q : α → IntLinear}
    (hm : Poly m) (hd : Poly d) (hq : Poly q) : Poly (fun x => (⟨m x, d x, q x⟩ : ResidueResult)) :=
  Poly.comp (f := fun p : Functional × List ℕ × IntLinear => (⟨p.1, p.2.1, p.2.2⟩ : ResidueResult))
    (g := fun x => (m x, d x, q x)) rr_mk_base (by fun_prop)
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
variable {α : Type} [Coding α]
theorem poly_bit_base : Poly (fun b : Bool => bit b) := by
  have : (fun b : Bool => bit b) = fun b => if b then (bit true) else (bit false) := by
    funext b; cases b <;> rfl
  rw [this]; fun_prop
@[fun_prop] theorem poly_encNat {n : α → ℕ} (h : Poly n) : Poly (fun x => encNat (n x)) := by
  have hb := poly_bit_base
  have : (fun x => encNat (n x)) = fun x => (n x).bits.map (fun b => bit b) := by
    funext x; unfold encNat; rw [QMCNumericRuntime.encodeNat_eq_bits]
  rw [this]; fun_prop
@[fun_prop] theorem poly_frame {w : α → List Sym} (h : Poly w) : Poly (fun x => frame (w x)) := by
  unfold frame; fun_prop
@[fun_prop] theorem poly_encList {β : Type} [Coding β] [Inhabited β] {e : β → List Sym} (he : Poly e)
    {xs : α → List β} (h : Poly xs) : Poly (fun x => encList e (xs x)) := by
  unfold encList
  have : Poly (fun p : α × β => frame (e p.2)) := by fun_prop
  fun_prop
@[fun_prop] theorem poly_encBool {b : α → Bool} (h : Poly b) : Poly (fun x => encBool (b x)) := by
  unfold encBool; fun_prop
theorem poly_encLiteral : Poly encLiteral := by unfold encLiteral; fun_prop
theorem poly_encClause : Poly encClause := by
  have := poly_encLiteral
  unfold encClause; fun_prop
theorem poly_encFormula : Poly encFormula := by
  have := poly_encClause
  unfold encFormula; fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def arithGate (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d l : ℕ) : Gate :=
  ⟨[r.getD l zeroID, u, if l = 0 then zeroID else d + 10 * (l - 1) + 1], 2,
    truthTable 3 (digitFunction s (theta.testBit l))⟩
theorem dim_append (X : Functional) (gs : List Gate) :
    ({X with gates := X.gates ++ gs} : Functional).dim = X.dim + (gs.map Gate.size).sum := by
  simp [Functional.dim, List.map_append, List.sum_append]; omega
theorem arithGate_size (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d l : ℕ) :
    (arithGate s theta r u zeroID d l).size = 10 := by
  simp [arithGate, Gate.size]
theorem sum_arith_sizes (s : Bool) (theta : ℕ) (r : List ℕ) (u zeroID d n : ℕ) :
    (((List.range n).map (arithGate s theta r u zeroID d)).map Gate.size).sum = 10 * n := by
  simp [List.map_map, Function.comp_def, arithGate_size, mul_comm]
theorem arith_fold (X : Functional) (r : List ℕ) (u theta zeroID : ℕ) (s : Bool) (n : ℕ) :
    List.foldl
      (fun b a =>
        ((pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).1,
          (pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).2[1]!,
          b.2.2 ++ [(pushGate b.1 [r.getD a zeroID, u, b.2.1] 2 (digitFunction s (theta.testBit a))).2[0]!]))
      (X, zeroID, []) (List.range n) =
    ({X with gates := X.gates ++ (List.range n).map (arithGate s theta r u zeroID X.dim)},
      (if n = 0 then zeroID else X.dim + 10 * (n - 1) + 1),
      (List.range n).map (fun l => X.dim + 10 * l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, pushGate]
    have hd := dim_append X ((List.range n).map (arithGate s theta r u zeroID X.dim))
    rw [sum_arith_sizes] at hd
    simp only [hd, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [arithGate]
      congr 3
    · simp
    · simp
theorem arithmetic_eq (X : Functional) (L : ℕ) (r : List ℕ) (u theta zeroID : ℕ) (s f : Bool) :
    arithmetic X L r u theta zeroID s f =
      (let Y : Functional := {X with gates := X.gates ++ (List.range L).map (arithGate s theta r u zeroID X.dim)}
       let c := if L = 0 then zeroID else X.dim + 10 * (L - 1) + 1
       ((if f then fixOutput Y c false else Y), (List.range L).map (fun l => X.dim + 10 * l), c)) := by
  unfold arithmetic
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, arith_fold, pure_bind]
  cases f <;> rfl
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def negTable : List (List Bool) := truthTable 1 (fun v => [!(v.getD 0 false)])
def tbody (weights : List ℕ) (K : ℕ) (b : Functional × List ℕ × IntLinear) (i : ℕ) :
    Functional × List ℕ × IntLinear :=
  let k := weights.length
  let L := residueBits K
  let a := weights[i]!
  let add := arithmetic b.1 L b.2.1 i (a % K) k false true
  let cmp := arithmetic add.1 L add.2.1 (k + 2) K k true false
  let q := pushGate cmp.1 [cmp.2.2] 1 (fun v => [!(v.getD 0 false)])
  let sub := arithmetic q.1 L add.2.1 q.2[0]! K k true true
  (sub.1, sub.2.1, b.2.2 ++ [(i, ((a / K : ℕ) : ℤ)), (q.2[0]!, 1)])
def tX1 (k : ℕ) : Functional :=
  ⟨k, [], [⟨[], 1, truthTable 0 (fun _ => [false])⟩, ⟨[], 1, truthTable 0 (fun _ => [true])⟩], []⟩
theorem residueTemplate_eq_fold (weights : List ℕ) (K : ℕ) :
    residueTemplate weights K =
      (let r := (List.range weights.length).foldl (tbody weights K)
          (tX1 weights.length, List.replicate (residueBits K) weights.length, [])
       ⟨r.1, r.2.1, r.2.2⟩) := by
  unfold residueTemplate tbody
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def tGates (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) : List Gate :=
  let k := weights.length
  let R1 := (List.range L).map (fun l => d + 10 * l)
  let cC := if L = 0 then k else d + 10 * L + 10 * (L - 1) + 1
  (List.range L).map (arithGate false (weights[i]! % K) rho i k d) ++
  (List.range L).map (arithGate true K R1 (k + 2) k (d + 10 * L)) ++
  [⟨[cC], 1, negTable⟩] ++
  (List.range L).map (arithGate true K R1 (d + 20 * L) k (d + 20 * L + 3))
def tFix (k L d : ℕ) : List (ℕ × Bool) :=
  [((if L = 0 then k else d + 10 * (L - 1) + 1), false),
   ((if L = 0 then k else d + 20 * L + 3 + 10 * (L - 1) + 1), false)]
def tQuot (weights : List ℕ) (K L i d : ℕ) : IntLinear :=
  [(i, ((weights[i]! / K : ℕ) : ℤ)), (d + 20 * L, 1)]
theorem dim_ext (X : Functional) (g : List Gate) (z : List (ℕ × Bool)) :
    (⟨X.free, X.choices, X.gates ++ g, z⟩ : Functional).dim = X.dim + (g.map Gate.size).sum := by
  simp [Functional.dim, List.map_append, List.sum_append]; omega
theorem dim_fixOutput (X : Functional) (u : ℕ) (b : Bool) : (fixOutput X u b).dim = X.dim := rfl
theorem tbody_eq (weights : List ℕ) (K : ℕ) (X : Functional) (rho : List ℕ) (quot : IntLinear) (i : ℕ) :
    tbody weights K (X, rho, quot) i =
      (⟨X.free, X.choices, X.gates ++ tGates weights K (residueBits K) i rho X.dim,
          X.fixings ++ tFix weights.length (residueBits K) X.dim⟩,
        (List.range (residueBits K)).map (fun l => X.dim + 20 * residueBits K + 3 + 10 * l),
        quot ++ tQuot weights K (residueBits K) i X.dim) := by
  simp only [tbody, arithmetic_eq, pushGate, fixOutput, if_true, Bool.false_eq_true, if_false]
  simp only [List.append_assoc, dim_ext, List.map_append, List.sum_append, sum_arith_sizes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Gate.size, tGates, tFix, tQuot, negTable, List.getElem!_cons_zero, List.range_one]
  generalize X.dim = d
  have e1 : d + (10 * residueBits K + 10 * residueBits K) = d + 20 * residueBits K := by ring
  have e2 : d + (10 * residueBits K + (10 * residueBits K + (1 + 2 ^ 1))) =
      d + 20 * residueBits K + 3 := by ring
  simp only [e1, zero_add, add_zero]
  simp only [e2, List.singleton_append]
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def tD (k L i : ℕ) : ℕ := k + 4 + i * (30 * L + 3)
def tRho (k L i : ℕ) : List ℕ :=
  if i = 0 then List.replicate L k else (List.range L).map (fun l => tD k L (i - 1) + 20 * L + 3 + 10 * l)
def tAllGates (weights : List ℕ) (K L n : ℕ) : List Gate :=
  (List.range n).flatMap (fun i => tGates weights K L i (tRho weights.length L i) (tD weights.length L i))
def tAllFix (k L n : ℕ) : List (ℕ × Bool) := (List.range n).flatMap (fun i => tFix k L (tD k L i))
def tAllQuot (weights : List ℕ) (K L n : ℕ) : IntLinear :=
  (List.range n).flatMap (fun i => tQuot weights K L i (tD weights.length L i))
theorem tGates_size (weights : List ℕ) (K L i : ℕ) (rho : List ℕ) (d : ℕ) :
    ((tGates weights K L i rho d).map Gate.size).sum = 30 * L + 3 := by
  simp only [tGates, List.map_append, List.sum_append, sum_arith_sizes, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.size, List.length_cons, List.length_nil]
  ring
theorem tAllGates_size (weights : List ℕ) (K L n : ℕ) :
    ((tAllGates weights K L n).map Gate.size).sum = n * (30 * L + 3) := by
  induction n with
  | zero => simp [tAllGates]
  | succ n ih =>
    simp only [tAllGates] at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [tGates_size]; ring
theorem template_fold (weights : List ℕ) (K n : ℕ) :
    (List.range n).foldl (tbody weights K)
        (tX1 weights.length, List.replicate (residueBits K) weights.length, []) =
      (⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) n,
          tAllFix weights.length (residueBits K) n⟩,
        tRho weights.length (residueBits K) n,
        tAllQuot weights K (residueBits K) n) := by
  induction n with
  | zero => simp [tAllGates, tAllFix, tAllQuot, tRho, tX1]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [tbody_eq]
    have hdim : (⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) n,
        tAllFix weights.length (residueBits K) n⟩ : Functional).dim = tD weights.length (residueBits K) n := by
      simp only [Functional.dim, List.map_append, List.sum_append, tAllGates_size, tX1, tD,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.size, List.length_nil]
      ring
    rw [hdim]
    simp only [tAllGates, tAllFix, tAllQuot, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, tRho]
    simp
theorem residueTemplate_eq (weights : List ℕ) (K : ℕ) :
    residueTemplate weights K =
      ⟨⟨weights.length, [], (tX1 weights.length).gates ++ tAllGates weights K (residueBits K) weights.length,
          tAllFix weights.length (residueBits K) weights.length⟩,
        tRho weights.length (residueBits K) weights.length,
        tAllQuot weights K (residueBits K) weights.length⟩ := by
  rw [residueTemplate_eq_fold, template_fold]
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_range_length {β : Type} [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := l) Poly.list_indices h
@[fun_prop] theorem poly_getD {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    {d : α → β} (hl : Poly l) (hi : Poly i) (hd : Poly d) : Poly (fun x => (l x).getD (i x) (d x)) := by
  have : (fun x => (l x).getD (i x) (d x)) =
      fun x => if decide (i x < (l x).length) then (l x)[i x]?.getD default else d x := by
    funext x
    by_cases h : i x < (l x).length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h, List.getD_eq_getElem?_getD]
  rw [this]; fun_prop
@[fun_prop] theorem poly_getElem! {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    (hl : Poly l) (hi : Poly i) : Poly (fun x => (l x)[i x]!) := by
  have : (fun x => (l x)[i x]!) = fun x => (l x)[i x]?.getD default := by
    funext x; simp [List.getElem!_eq_getElem?_getD]
  rw [this]; fun_prop
theorem log_add_one_eq_size (n : ℕ) (hn : n ≠ 0) : Nat.log 2 n + 1 = n.size := by
  apply le_antisymm
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
def rangeRB (K : ℕ) : List ℕ := if 2 * K - 1 = 0 then [0] else List.range (2 * K - 1).bits.length
theorem range_residueBits (K : ℕ) : List.range (residueBits K) = rangeRB K := by
  unfold residueBits rangeRB
  split_ifs with h
  · simp [h]
  · rw [log_add_one_eq_size _ h, Nat.size_eq_bits_len]
@[fun_prop] theorem poly_rangeRB {K : α → ℕ} (h : Poly K) : Poly (fun x => rangeRB (K x)) := by
  unfold rangeRB; fun_prop
@[fun_prop] theorem poly_residueBits {K : α → ℕ} (h : Poly K) : Poly (fun x => residueBits (K x)) := by
  have : (fun x => residueBits (K x)) = fun x => (rangeRB (K x)).length := by
    funext x; rw [← range_residueBits]; simp
  rw [this]; fun_prop
theorem truthTable_digit (s b : Bool) : truthTable 3 (digitFunction s b) =
    if s then (if b then truthTable 3 (digitFunction true true) else truthTable 3 (digitFunction true false))
    else (if b then truthTable 3 (digitFunction false true) else truthTable 3 (digitFunction false false)) := by
  cases s <;> cases b <;> rfl
@[fun_prop] theorem poly_digitTable {s b : α → Bool} (hs : Poly s) (hb : Poly b) :
    Poly (fun x => truthTable 3 (digitFunction (s x) (b x))) := by
  have : (fun x => truthTable 3 (digitFunction (s x) (b x))) = fun x =>
      if s x then (if b x then truthTable 3 (digitFunction true true) else truthTable 3 (digitFunction true false))
      else (if b x then truthTable 3 (digitFunction false true) else truthTable 3 (digitFunction false false)) := by
    funext x; exact truthTable_digit _ _
  rw [this]; fun_prop
theorem replicate_eq_map_range {β : Type} (n : ℕ) (a : β) :
    List.replicate n a = (List.range n).map (fun _ => a) := by
  rw [List.map_const', List.length_range]
@[fun_prop] theorem poly_arithGate {s : α → Bool} {θ : α → ℕ} {r : α → List ℕ} {u z d l : α → ℕ}
    (hs : Poly s) (hθ : Poly θ) (hr : Poly r) (hu : Poly u) (hz : Poly z) (hd : Poly d) (hl : Poly l) :
    Poly (fun x => arithGate (s x) (θ x) (r x) (u x) (z x) (d x) (l x)) := by
  unfold arithGate
  fun_prop
def tGatesR (w : List ℕ) (K i : ℕ) (rho : List ℕ) (d : ℕ) : List Gate := tGates w K (residueBits K) i rho d
def tRhoR (k K i : ℕ) : List ℕ := tRho k (residueBits K) i
@[fun_prop] theorem poly_tD {k L i : α → ℕ} (hk : Poly k) (hL : Poly L) (hi : Poly i) :
    Poly (fun x => tD (k x) (L x) (i x)) := by unfold tD; fun_prop
@[fun_prop] theorem poly_tGatesR {w : α → List ℕ} {K i : α → ℕ} {rho : α → List ℕ} {d : α → ℕ}
    (hw : Poly w) (hK : Poly K) (hi : Poly i) (hr : Poly rho) (hd : Poly d) :
    Poly (fun x => tGatesR (w x) (K x) (i x) (rho x) (d x)) := by
  unfold tGatesR tGates negTable
  simp only [range_residueBits]
  fun_prop
@[fun_prop] theorem poly_tRhoR {k K i : α → ℕ} (hk : Poly k) (hK : Poly K) (hi : Poly i) :
    Poly (fun x => tRhoR (k x) (K x) (i x)) := by
  unfold tRhoR tRho
  simp only [replicate_eq_map_range, range_residueBits]
  fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_tFix {k L d : α → ℕ} (hk : Poly k) (hL : Poly L) (hd : Poly d) :
    Poly (fun x => tFix (k x) (L x) (d x)) := by unfold tFix; fun_prop
@[fun_prop] theorem poly_tQuot {w : α → List ℕ} {K L i d : α → ℕ} (hw : Poly w) (hK : Poly K) (hL : Poly L)
    (hi : Poly i) (hd : Poly d) : Poly (fun x => tQuot (w x) (K x) (L x) (i x) (d x)) := by
  unfold tQuot; fun_prop
theorem residueTemplate_eqR (w : List ℕ) (K : ℕ) : residueTemplate w K =
    ⟨⟨w.length, [], (tX1 0).gates ++ (List.range w.length).flatMap
        (fun i => tGatesR w K i (tRhoR w.length K i) (tD w.length (residueBits K) i)),
      (List.range w.length).flatMap (fun i => tFix w.length (residueBits K) (tD w.length (residueBits K) i))⟩,
     tRhoR w.length K w.length,
     (List.range w.length).flatMap (fun i => tQuot w K (residueBits K) i (tD w.length (residueBits K) i))⟩ :=
  residueTemplate_eq w K
@[fun_prop] theorem poly_residueTemplate {w : α → List ℕ} {K : α → ℕ} (hw : Poly w) (hK : Poly K) :
    Poly (fun x => residueTemplate (w x) (K x)) := by
  simp only [residueTemplate_eqR]
  fun_prop
@[fun_prop] theorem poly_dim {X : α → Functional} (h : Poly X) : Poly (fun x => (X x).dim) := by
  unfold Functional.dim Gate.size; fun_prop
@[fun_prop] theorem poly_extendResidue {X : α → Functional} {u w : α → List ℕ} {K : α → ℕ}
    (hX : Poly X) (hu : Poly u) (hw : Poly w) (hK : Poly K) :
    Poly (fun x => extendResidue (X x) (u x) (w x) (K x)) := by
  unfold extendResidue
  dsimp only
  fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def extR (d : ℕ) (u w : List ℕ) (K : ℕ) : List Gate × List (ℕ × Bool) × List ℕ × IntLinear :=
  let z := residueTemplate w K
  let rename := fun j => if j < w.length then u.getD j 0 else d + (j - w.length)
  (z.model.gates.map fun g => {g with inputs := g.inputs.map rename},
   z.model.fixings.map (fun ub => (rename ub.1, ub.2)),
   z.digits.map rename, z.quotient.map (fun uz => (rename uz.1, uz.2)))
theorem extendResidue_eq (X : Functional) (u w : List ℕ) (K : ℕ) :
    extendResidue X u w K =
      ⟨⟨X.free, X.choices, X.gates ++ (extR X.dim u w K).1, X.fixings ++ (extR X.dim u w K).2.1⟩,
        (extR X.dim u w K).2.2.1, (extR X.dim u w K).2.2.2⟩ := rfl
def tsz (w : List ℕ) (K : ℕ) : ℕ := 4 + w.length * (30 * residueBits K + 3)
theorem template_size (w : List ℕ) (K : ℕ) :
    ((residueTemplate w K).model.gates.map Gate.size).sum = tsz w K := by
  rw [residueTemplate_eq]
  simp only [List.map_append, List.sum_append, tAllGates_size, tX1, tsz, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.size, List.length_nil]
  simp only [pow_zero]; ring
theorem extR_size (d : ℕ) (u w : List ℕ) (K : ℕ) :
    ((extR d u w K).1.map Gate.size).sum = tsz w K := by
  rw [← template_size]
  simp only [extR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [Gate.size]
theorem foldl_fixOutput (X : Functional) (l : List ℕ) :
    l.foldl (fun Y u => fixOutput Y u false) X = {X with fixings := X.fixings ++ l.map (fun u => (u, false))} := by
  induction l generalizing X with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [fixOutput]
theorem sum_flatMap' {β : Type} (l : List β) (f : β → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]
def s2body (a : Params) (s : Functional × List (List ℕ) × List IntLinear) (i : ℕ) :
    Functional × List (List ℕ) × List IntLinear :=
  let z := extendResidue s.1 (a.freeInputs i) a.freeWeights a.prod
  ((z.digits.drop a.h).foldl (fun X u => fixOutput X u false) z.model, s.2.1 ++ [z.digits], s.2.2 ++ [z.quotient])
def s2X0 (a : Params) : Functional :=
  ⟨a.m * a.p.sum, (List.range a.m).flatMap fun i =>
    (List.range a.p.length).map fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset, [], []⟩
theorem residueStageTwo_eq_fold (a : Params) :
    residueStageTwo a = (let r := (List.range a.m).foldl (s2body a) (s2X0 a, [], []); ⟨r.1, r.2.1, r.2.2⟩) := by
  unfold residueStageTwo s2body s2X0
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl]
  rfl
def s2base (a : Params) (i : ℕ) : ℕ := a.m * a.p.sum + i * tsz a.freeWeights a.prod
def s2E (a : Params) (i : ℕ) := extR (s2base a i) (a.freeInputs i) a.freeWeights a.prod
theorem s2_fold (a : Params) (n : ℕ) :
    (List.range n).foldl (s2body a) (s2X0 a, [], []) =
      (⟨a.m * a.p.sum, (s2X0 a).choices, (List.range n).flatMap (fun i => (s2E a i).1),
          (List.range n).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩,
        (List.range n).map (fun i => (s2E a i).2.2.1),
        (List.range n).map (fun i => (s2E a i).2.2.2)) := by
  induction n with
  | zero => simp [s2X0]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, s2body, extendResidue_eq, foldl_fixOutput]
    have hdim : (⟨a.m * a.p.sum, (s2X0 a).choices, (List.range n).flatMap (fun i => (s2E a i).1),
        (List.range n).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩
          : Functional).dim = s2base a n := by
      simp only [Functional.dim, List.map_flatMap, sum_flatMap', s2E, extR_size, s2base]
      simp [List.map_const', List.length_range, smul_eq_mul]
    rw [hdim]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, s2E]
theorem residueStageTwo_eq (a : Params) :
    residueStageTwo a =
      ⟨⟨a.m * a.p.sum, (s2X0 a).choices, (List.range a.m).flatMap (fun i => (s2E a i).1),
          (List.range a.m).flatMap (fun i => (s2E a i).2.1 ++ ((s2E a i).2.2.1.drop a.h).map (fun u => (u, false)))⟩,
        (List.range a.m).map (fun i => (s2E a i).2.2.1),
        (List.range a.m).map (fun i => (s2E a i).2.2.2)⟩ := by
  rw [residueStageTwo_eq_fold, s2_fold]
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
def Hn (a : Params) (r i : ℕ) : ℤ := if h : r < a.r ∧ i < a.m then a.H ⟨r, h.1⟩ ⟨i, h.2⟩ else 0
def tn (a : Params) (j : ℕ) : ℤ := if h : j < a.m then a.t ⟨j, h⟩ else 0
def dn (a : Params) (r : ℕ) : ℤ := ((List.range a.m).map (fun j => Hn a r j * tn a j)).sum % (a.D : ℤ)
theorem map_finRange_val' (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp
def rsW (a : Params) (r : ℕ) : List ℕ :=
  (List.range a.m).flatMap (fun i => (List.range a.h).map (fun l => ((2 ^ l * Hn a r i) % (a.D : ℤ)).toNat))
def rsIns (a : Params) : List ℕ :=
  (List.range a.m).flatMap (fun i => (List.range a.h).map (fun l => ((residueStageTwo a).rho[i]!).getD l 0))
def rsbodyN (a : Params) (X : Functional) (r : ℕ) : Functional :=
  let w := extendResidue X (rsIns a) (rsW a r) a.D
  (List.range w.digits.length).foldl (fun Y l => fixOutput Y w.digits[l]! ((dn a r).toNat.testBit l)) w.model
theorem fin_sum_eq_list {m : ℕ} (f : Fin m → ℤ) :
    ∑ j, f j = ((List.range m).map (fun j => if h : j < m then f ⟨j, h⟩ else 0)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp
  intro i h1 h2; omega
theorem d_eq_dn (a : Params) (r : Fin a.r) : a.d r = dn a r.val := by
  unfold Params.d dn
  rw [fin_sum_eq_list]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp [Hn, tn, hj, r.isLt]
theorem rsW_eq (a : Params) (r : Fin a.r) :
    (List.finRange a.m).flatMap (fun i => (List.range a.h).map (fun l => ((2 ^ l * a.H r i) % (a.D : ℤ)).toNat))
      = rsW a r.val := by
  unfold rsW
  rw [← map_finRange_val' a.m, List.flatMap_map]
  congr 1
  funext i
  simp [Hn, r.isLt, i.isLt]
theorem residueSystem_eq_fold (a : Params) :
    residueSystem a = ⟨(List.range a.r).foldl (rsbodyN a) (residueStageTwo a).model,
      (residueStageTwo a).rho, (residueStageTwo a).kappa⟩ := by
  unfold residueSystem
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl]
  show (⟨_, _, _⟩ : ResidueSystem) = _
  rw [← map_finRange_val' a.r, List.foldl_map]
  congr 2
  funext X r
  unfold rsbodyN rsIns
  rw [rsW_eq, d_eq_dn]
theorem foldl_fixOutput2 {β : Type} (Z : Functional) (l : List β) (f : β → ℕ) (g : β → Bool) :
    l.foldl (fun Y j => fixOutput Y (f j) (g j)) Z = {Z with fixings := Z.fixings ++ l.map (fun j => (f j, g j))} := by
  induction l generalizing Z with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [fixOutput]
def rsDelta (a : Params) : ℕ := 4 + (a.m * a.h) * (30 * residueBits a.D + 3)
def rsbase (a : Params) (r : ℕ) : ℕ := (residueStageTwo a).model.dim + r * rsDelta a
def rsE (a : Params) (r : ℕ) := extR (rsbase a r) (rsIns a) (rsW a r) a.D
def rsFix (a : Params) (r : ℕ) : List (ℕ × Bool) :=
  (rsE a r).2.1 ++ (List.range (rsE a r).2.2.1.length).map (fun l => ((rsE a r).2.2.1[l]!, (dn a r).toNat.testBit l))
theorem rsW_length (a : Params) (r : ℕ) : (rsW a r).length = a.m * a.h := by
  simp [rsW, List.length_flatMap, List.map_const']
theorem rs_fold (a : Params) (n : ℕ) :
    (List.range n).foldl (rsbodyN a) (residueStageTwo a).model =
      ⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range n).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range n).flatMap (rsFix a)⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, rsbodyN, extendResidue_eq]
    have hdim : (⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range n).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range n).flatMap (rsFix a)⟩ : Functional).dim = rsbase a n := by
      simp only [Functional.dim, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap', rsE,
        extR_size, tsz, rsW_length, rsbase]
      simp [List.map_const', List.length_range, smul_eq_mul, rsDelta]
      ring
    rw [hdim, foldl_fixOutput2]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, rsFix, rsE]
theorem residueSystem_eq (a : Params) :
    residueSystem a = ⟨⟨(residueStageTwo a).model.free, (residueStageTwo a).model.choices,
        (residueStageTwo a).model.gates ++ (List.range a.r).flatMap (fun r => (rsE a r).1),
        (residueStageTwo a).model.fixings ++ (List.range a.r).flatMap (rsFix a)⟩,
      (residueStageTwo a).rho, (residueStageTwo a).kappa⟩ := by
  rw [residueSystem_eq_fold, rs_fold]
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_take {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ}
    (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).take (n x)) :=
  Poly.comp (f := fun p : List β × ℕ => p.1.take p.2) (g := fun x => (l x, n x))
    QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)
@[fun_prop] theorem poly_drop {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ}
    (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).drop (n x)) :=
  Poly.comp (f := fun p : List β × ℕ => p.1.drop p.2) (g := fun x => (l x, n x))
    QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)
@[fun_prop] theorem poly_base {X : α → Functional} {j : α → ℕ} (hX : Poly X) (hj : Poly j) :
    Poly (fun x => (X x).base (j x)) := by
  unfold Functional.base Gate.size; fun_prop
def capRange (l : List ℕ) : List ℕ :=
  if l.length = 0 then [0] else if l.length = 1 then [0, 1] else if l.length = 2 then [0, 1, 2, 3]
  else if l.length = 3 then [0, 1, 2, 3, 4, 5, 6, 7] else []
theorem capRange_eq (l : List ℕ) (h : l.length ≤ 3) : capRange l = List.range (2 ^ l.length) := by
  unfold capRange
  rcases (show l.length = 0 ∨ l.length = 1 ∨ l.length = 2 ∨ l.length = 3 by omega) with h | h | h | h <;>
    simp [h, List.range_succ]
@[fun_prop] theorem poly_capRange {l : α → List ℕ} (h : Poly l) : Poly (fun x => capRange (l x)) := by
  unfold capRange; fun_prop
def feRowsGate (X : Functional) (j : ℕ) : List Clause :=
  let g := X.gates[j]!
  let b := X.base j
  let aux := b + g.outputs
  let R := capRange g.inputs
  [(R.map (fun v => (⟨aux + v, true⟩ : Literal))).toFinset] ++
  (List.range g.inputs.length).map (fun l => ((⟨g.inputs[l]!, false⟩ : Literal) ::
      ((R.filter fun v => Nat.testBit v l).map fun v => (⟨aux + v, true⟩ : Literal))).toFinset) ++
  ((List.range 3).filter (· < g.outputs)).map (fun o => ((⟨b + o, false⟩ : Literal) ::
      ((R.filter fun v => (g.table[v]!).getD o false).map fun v => (⟨aux + v, true⟩ : Literal))).toFinset)
def funExactC (X : Functional) : Formula :=
  ⟨X.dim, X.choices.map (fun I => ((I.sort (· ≤ ·)).map (fun u => (⟨u, true⟩ : Literal))).toFinset) ++
    (List.range X.gates.length).flatMap (feRowsGate X) ++
    X.fixings.map (fun ub => ([(⟨ub.1, ub.2⟩ : Literal)]).toFinset)⟩
theorem foldl_append_map {β γ : Type} (l : List β) (f : β → γ) (init : List γ) :
    l.foldl (fun b a => b ++ [f a]) init = init ++ l.map f := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp [ih]
theorem foldl_append_flatMap {β γ : Type} (l : List β) (F : β → List γ) (init : List γ) :
    l.foldl (fun b a => b ++ F a) init = init ++ l.flatMap F := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp [ih, List.flatMap_cons]
def GatesSmall (X : Functional) : Prop := ∀ g ∈ X.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 3
theorem capOut_eq (o : ℕ) (h : o ≤ 3) : (List.range 3).filter (· < o) = List.range o := by
  rcases (show o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 by omega) with h | h | h | h <;> subst h <;> decide
theorem funExactC_eq (X : Functional) (hX : GatesSmall X) : funExactC X = functionalExact X := by
  unfold functionalExact
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl, foldl_append_map]
  simp only [List.append_assoc]
  rw [foldl_append_flatMap]
  show (⟨_, _⟩ : Formula) = ⟨_, _⟩
  congr 1
  rw [List.append_assoc, List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro I _
    ext l; simp
  · congr 1
    apply List.flatMap_congr
    intro j hj
    have hg : X.gates[j]! ∈ X.gates := by
      simp only [List.mem_range] at hj
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
    have hc := capRange_eq _ (hX _ hg).1
    have ho := capOut_eq _ (hX _ hg).2
    simp only [feRowsGate, hc, ho, List.append_assoc]
@[fun_prop] theorem poly_feRowsGate [Inhabited α] {X : α → Functional} {j : α → ℕ} (hX : Poly X) (hj : Poly j) :
    Poly (fun x => feRowsGate (X x) (j x)) := by
  unfold feRowsGate; dsimp only; fun_prop
theorem poly_funExactC : Poly funExactC := by
  unfold funExactC; fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
def splitRowC (N : ℕ) (T : Clause) : ℕ × List Clause :=
  let ls := orderedLiterals T
  if ls.length ≤ 3 then (N, [T]) else
  (N + ls.length - 3, [([ls[0]!, ls[1]!, ⟨N, true⟩] : List Literal).toFinset] ++
    (List.range (ls.drop 4).length).map (fun j => ([⟨N + j, false⟩, ls[j + 2]!, ⟨N + j + 1, true⟩] : List Literal).toFinset) ++
    [([⟨N + (ls.length - 4), false⟩, ls[ls.length - 2]!, ls[ls.length - 1]!] : List Literal).toFinset])
theorem splitRow_eq (N : ℕ) (T : Clause) : splitRow N T = splitRowC N T := by
  unfold splitRow splitRowC
  simp only [Id.run, pure_bind, List.forIn_pure_yield_eq_foldl, foldl_append_map, List.length_drop]
  split_ifs <;> rfl
def extC (T : Clause) : ℕ := if (orderedLiterals T).length ≤ 3 then 0 else (orderedLiterals T).length - 3
theorem splitRow_fst (N : ℕ) (T : Clause) : (splitRow N T).1 = N + extC T := by
  rw [splitRow_eq]; unfold splitRowC extC
  by_cases h : (orderedLiterals T).length ≤ 3
  · simp only [h, if_true]; simp
  · simp only [h, if_false]; omega
def sxStep (s : ℕ × List Clause) (row : Clause) : ℕ × List Clause :=
  let r := splitRow s.1 row
  (r.1, s.2 ++ r.2)
theorem sx_fold (l : List Clause) (N0 : ℕ) (acc : List Clause) :
    l.foldl sxStep (N0, acc) = (N0 + (l.map extC).sum,
      acc ++ (List.range l.length).flatMap (fun i => (splitRow (N0 + ((l.take i).map extC).sum) l[i]!).2)) := by
  induction l generalizing N0 acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, sxStep, splitRow_fst]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.take_zero, List.map_nil, List.sum_nil, add_zero, List.append_assoc,
      List.take_succ_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
    refine Prod.ext (by simp; ring) ?_
    simp only
    congr 2
    apply List.flatMap_congr
    intro i _
    rw [Nat.add_assoc]
theorem splitExact_eq (T : Formula) : splitExact T =
    ⟨T.N + (T.clauses.map extC).sum,
      (List.range T.clauses.length).flatMap
        (fun i => (splitRowC (T.N + ((T.clauses.take i).map extC).sum) T.clauses[i]!).2)⟩ := by
  unfold splitExact
  have := sx_fold T.clauses T.N []
  unfold sxStep at this
  rw [this]
  simp only [List.nil_append, splitRow_eq]
variable {α : Type} [Coding α]
theorem poly_negLit_base : Poly negLit := by unfold negLit JohnsonApprox.Shared.Literal.neg; fun_prop
@[fun_prop] theorem poly_negLit {l : α → Literal} (h : Poly l) : Poly (fun x => negLit (l x)) :=
  Poly.comp (f := negLit) (g := l) poly_negLit_base h
@[fun_prop] theorem poly_extC {T : α → Clause} (h : Poly T) : Poly (fun x => extC (T x)) := by
  unfold extC; fun_prop
@[fun_prop] theorem poly_splitRowC {N : α → ℕ} {T : α → Clause} (hN : Poly N) (hT : Poly T) :
    Poly (fun x => splitRowC (N x) (T x)) := by
  unfold splitRowC; dsimp only; fun_prop
@[fun_prop] theorem poly_rowClauses [Inhabited α] {T : α → Clause} (hT : Poly T) :
    Poly (fun x => rowClauses (T x)) := by
  unfold rowClauses; dsimp only; fun_prop
theorem poly_exactToSAT : Poly exactToSAT := by
  have : exactToSAT = fun T => (⟨T.N + (T.clauses.map extC).sum,
      ((List.range T.clauses.length).flatMap
        (fun i => (splitRowC (T.N + ((T.clauses.take i).map extC).sum) T.clauses[i]!).2)).flatMap rowClauses⟩ : Formula) := by
    funext T; unfold exactToSAT; rw [splitExact_eq]
  rw [this]
  fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
def gstep (x : ℕ × ℤ × ℕ × ℤ) : ℕ × ℤ × ℕ × ℤ :=
  if x.1 = 0 then x else (x.2.2.1 % x.1, x.2.2.2 - ((x.2.2.1 / x.1 : ℕ) : ℤ) * x.2.1, x.1, x.2.1)
theorem gstep_iter_xgcd (n : ℕ) : ∀ (x : ℕ × ℤ × ℕ × ℤ) (t t' : ℤ), (gstep^[n] x).1 = 0 →
    (gstep^[n] x).2.2.2 = (Nat.xgcdAux x.1 x.2.1 t x.2.2.1 x.2.2.2 t').2.1 := by
  induction n with
  | zero =>
    intro x t t' h
    obtain ⟨r, s, r', s'⟩ := x
    simp only [Function.iterate_zero, id_eq] at h ⊢
    subst h
    simp
  | succ n ih =>
    intro x t t' h
    obtain ⟨r, s, r', s'⟩ := x
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hr : r = 0
    · have hg : gstep (r, s, r', s') = (r, s, r', s') := by simp [gstep, hr]
      rw [hg] at h ⊢
      exact ih _ t t' h
    · have hg : gstep (r, s, r', s') = (r' % r, s' - ((r' / r : ℕ) : ℤ) * s, r, s) := by simp [gstep, hr]
      rw [hg] at h ⊢
      rw [ih _ (t' - ((r' / r : ℕ) : ℤ) * t) t h]
      simp only
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero hr)]
      push_cast; rfl
theorem gstep_zero_fix (n : ℕ) (x : ℕ × ℤ × ℕ × ℤ) (h : x.1 = 0) : gstep^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, show gstep x = x by simp [gstep, h], ih]
theorem gstep_term_le (r : ℕ) : ∀ (n : ℕ) (x : ℕ × ℤ × ℕ × ℤ), x.1 = r → x.1 ≤ x.2.2.1 → r ≤ n →
    (gstep^[n] x).1 = 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro n x hx hle hn
    obtain ⟨r0, s, r', s'⟩ := x
    simp only at hx hle; subst hx
    by_cases h0 : r0 = 0
    · rw [gstep_zero_fix n _ h0]; exact h0
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have hg : gstep (r0, s, r', s') = (r' % r0, s' - ((r' / r0 : ℕ) : ℤ) * s, r0, s) := by simp [gstep, h0]
      rw [hg]
      have hlt : r' % r0 < r0 := Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      exact ih (r' % r0) hlt n _ rfl (by simp; omega) (by omega)
theorem gstep_term (n : ℕ) (x : ℕ × ℤ × ℕ × ℤ) (hn : min x.1 x.2.2.1 + 1 ≤ n) : (gstep^[n] x).1 = 0 := by
  obtain ⟨r0, s, r', s'⟩ := x
  simp only at hn
  by_cases h0 : r0 = 0
  · rw [gstep_zero_fix n _ h0]; exact h0
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hg : gstep (r0, s, r', s') = (r' % r0, s' - ((r' / r0 : ℕ) : ℤ) * s, r0, s) := by simp [gstep, h0]
    rw [hg]
    have hlt : r' % r0 < r0 := Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
    have hle : r' % r0 ≤ r' := Nat.mod_le _ _
    exact gstep_term_le (r' % r0) n _ rfl (by simp; omega) (by omega)
theorem gcdA_eq_iter (b q : ℕ) : Nat.gcdA b q = (gstep^[q + 1] (b, 1, q, 0)).2.2.2 := by
  rw [gstep_iter_xgcd (q + 1) (b, 1, q, 0) 0 1 (gstep_term _ _ (by simp))]
  rfl
theorem foldl_const_iter {β γ : Type} (f : γ → γ) (l : List β) (s : γ) :
    l.foldl (fun s _ => f s) s = f^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp [ih, Function.iterate_succ_apply]
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
def GInv (M Q : ℕ) (g : ℕ × ℤ × ℕ × ℤ) : Prop :=
  g.1 ≤ M ∧ g.2.2.1 ≤ M ∧ |g.2.1| ≤ Q ∧ |g.2.2.2| ≤ Q ∧ g.2.1 * g.2.2.2 ≤ 0 ∧
    |g.2.1| * g.2.2.1 + |g.2.2.2| * g.1 ≤ Q
theorem abs_sub_mul (s s' : ℤ) (c : ℕ) (h : s * s' ≤ 0) : |s' - c * s| = |s'| + c * |s| := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : 0 ≤ s' := by nlinarith
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg this, abs_of_neg hs]; ring
  · subst hs; simp
  · have : s' ≤ 0 := by nlinarith
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos this, abs_of_pos hs]; ring
theorem gstep_inv (M Q : ℕ) (g : ℕ × ℤ × ℕ × ℤ) (h : GInv M Q g) : GInv M Q (gstep g) := by
  obtain ⟨r, s, r', s'⟩ := g
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  by_cases hr : r = 0
  · rw [show gstep (r, s, r', s') = (r, s, r', s') by simp [gstep, hr]]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [gstep, hr, if_false, GInv]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hdm := Nat.div_add_mod r' r
    have hmod : r' % r ≤ r' := Nat.mod_le _ _
    have hab := abs_sub_mul s s' (r' / r) h5
    have hdmZ : (r' : ℤ) = (r : ℤ) * ((r' / r : ℕ) : ℤ) + ((r' % r : ℕ) : ℤ) := by exact_mod_cast hdm.symm
    have hcons : |s' - ((r' / r : ℕ) : ℤ) * s| * (r : ℤ) + |s| * ((r' % r : ℕ) : ℤ) =
        |s'| * r + |s| * r' := by
      rw [hab, hdmZ]; ring
    have hs0 : 0 ≤ |s| := abs_nonneg _
    have hs'0 : 0 ≤ |s'| := abs_nonneg _
    have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hrpos
    refine ⟨by omega, by omega, ?_, h3, ?_, ?_⟩
    · have hB : |s' - ((r' / r : ℕ) : ℤ) * s| * (r : ℤ) ≤ Q := by
        have : 0 ≤ |s| * ((r' % r : ℕ) : ℤ) := by positivity
        linarith
      have h0 : 0 ≤ |s' - ((r' / r : ℕ) : ℤ) * s| := abs_nonneg _
      nlinarith
    · have : (s' - ((r' / r : ℕ) : ℤ) * s) * s = s' * s - ((r' / r : ℕ) : ℤ) * (s * s) := by ring
      rw [this]
      have : 0 ≤ ((r' / r : ℕ) : ℤ) * (s * s) := mul_nonneg (by positivity) (mul_self_nonneg s)
      nlinarith
    · linarith
theorem ginv_bound (M Q : ℕ) (g : ℕ × ℤ × ℕ × ℤ) (h : GInv M Q g) :
    (enc g).length ≤ 4 * M.size + 3 * Q.size + 12 := by
  obtain ⟨r, s, r', s'⟩ := g
  obtain ⟨h1, h2, h3, h4, _, _⟩ := h
  simp only at h1 h2 h3 h4
  have e1 : (enc (r, s, r', s')).length = 2 * r.size + 1 + (2 * (Signed.encode s).length + 1 +
      (2 * r'.size + 1 + (Signed.encode s').length)) := by
    simp only [enc_pair, enc_nat]; rfl
  rw [e1, Signed.encode_length, Signed.encode_length]
  simp only [Nat.size_eq_bits_len]
  have a1 := Nat.size_le_size h1
  have a2 := Nat.size_le_size h2
  have a3 : s.natAbs ≤ Q := by
    have := Int.natCast_natAbs s
    have : (s.natAbs : ℤ) ≤ Q := by rw [this]; exact h3
    exact_mod_cast this
  have a4 : s'.natAbs ≤ Q := by
    have := Int.natCast_natAbs s'
    have : (s'.natAbs : ℤ) ≤ Q := by rw [this]; exact h4
    exact_mod_cast this
  have b3 := Nat.size_le_size a3
  have b4 := Nat.size_le_size a4
  omega
theorem size_max_le (a b : ℕ) : (max a b).size ≤ a.size + b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega
theorem size_le_self' (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
theorem poly_gcdA_base : Poly (fun p : ℕ × List Unit => Nat.gcdA p.1 p.2.length) := by
  have hfun : (fun p : ℕ × List Unit => Nat.gcdA p.1 p.2.length) =
      fun p => ((() :: p.2).foldl (fun s _ => gstep s) (p.1, (1 : ℤ), p.2.length, (0 : ℤ))).2.2.2 := by
    funext p; rw [foldl_const_iter, gcdA_eq_iter]; simp
  rw [hfun]
  have hstep : Poly (fun p : (ℕ × List Unit) × ((ℕ × ℤ × ℕ × ℤ) × Unit) => gstep p.2.1) := by
    unfold gstep; fun_prop
  have hf := foldl_inv (op := fun (_ : ℕ × List Unit) s (_ : Unit) => gstep s) (xs := fun p => () :: p.2)
    (g0 := fun p => (p.1, (1 : ℤ), p.2.length, (0 : ℤ))) hstep (by fun_prop) (by fun_prop)
    (fun p _ g => GInv (max p.1 p.2.length) (max p.2.length 1) g)
    (fun p => by
      refine ⟨le_max_left _ _, le_max_right _ _, by simp, by simp, by simp, ?_⟩
      simp)
    (fun p k g _ hg _ => gstep_inv _ _ g hg)
    (7 * Polynomial.X + 15)
    (fun p k g hg _ => by
      have hb := ginv_bound _ _ g hg
      have e : (enc p).length = 2 * p.1.size + 1 + (enc p.2).length := by rw [enc_pair, enc_nat]
      have hl := enc_list_length p.2
      have s1 := size_max_le p.1 p.2.length
      have s2 := size_max_le p.2.length 1
      have s3 := size_le_self' p.2.length
      have s4 : (1 : ℕ).size = 1 := by decide
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega)
  exact Poly.comp (f := fun g : ℕ × ℤ × ℕ × ℤ => g.2.2.2) (g := fun p : ℕ × List Unit =>
    (() :: p.2).foldl (fun s _ => gstep s) (p.1, (1 : ℤ), p.2.length, (0 : ℤ))) (by fun_prop) hf
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
theorem template_small (w : List ℕ) (K : ℕ) :
    ∀ g ∈ (residueTemplate w K).model.gates, g.inputs.length ≤ 3 ∧ g.outputs ≤ 3 := by
  rw [residueTemplate_eq]
  intro g hg
  simp only [List.mem_append, tX1, List.mem_cons, List.not_mem_nil, or_false, tAllGates,
    List.mem_flatMap, tGates] at hg
  rcases hg with (rfl | rfl) | ⟨i, _, hg⟩
  · simp
  · simp
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((⟨l, _, rfl⟩ | ⟨l, _, rfl⟩) | rfl) | ⟨l, _, rfl⟩ <;> simp [arithGate]
theorem extR_small (d : ℕ) (u w : List ℕ) (K : ℕ) :
    ∀ g ∈ (extR d u w K).1, g.inputs.length ≤ 3 ∧ g.outputs ≤ 3 := by
  intro g hg
  simp only [extR, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  have := template_small w K g0 hg0
  simpa using this
theorem residueSystem_small (a : Params) : GatesSmall (residueSystem a).model := by
  intro g hg
  rw [residueSystem_eq, residueStageTwo_eq] at hg
  simp only [List.mem_append, List.mem_flatMap] at hg
  rcases hg with ⟨i, _, hg⟩ | ⟨r, _, hg⟩
  · exact extR_small _ _ _ _ g hg
  · exact extR_small _ _ _ _ g hg
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
variable {α : Type} [Coding α]
theorem int_sum_base : Poly (fun l : List ℤ => l.sum) := by
  have : (fun l : List ℤ => l.sum) = fun l => ((l.map (fun z : ℤ => (z : ℚ))).sum).num := by
    funext l
    have : ((l.map (fun z : ℤ => (z : ℚ))).sum) = ((l.sum : ℤ) : ℚ) := by push_cast; rfl
    rw [this, Rat.num_intCast]
  rw [this]
  have hn : Poly (fun q : ℚ => q.num) := Poly.of_program PolyProgram.ratNum
  fun_prop
@[fun_prop] theorem poly_int_list_sum {l : α → List ℤ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp (f := fun l : List ℤ => l.sum) (g := l) int_sum_base h
theorem nat_prod_base : Poly (fun l : List ℕ => l.prod) := by
  have : (fun l : List ℕ => l.prod) = fun l => (((l.map (fun z : ℕ => (z : ℚ))).prod).num).toNat := by
    funext l
    have : ((l.map (fun z : ℕ => (z : ℚ))).prod) = (((l.prod : ℕ) : ℤ) : ℚ) := by
      rw [Int.cast_natCast, Nat.cast_list_prod]
    rw [this, Rat.num_intCast, Int.toNat_natCast]
  rw [this]
  have hn : Poly (fun q : ℚ => q.num) := Poly.of_program PolyProgram.ratNum
  have hp : Poly (fun l : List ℚ => l.prod) := Poly.of_program PolyProgram.ratProd
  fun_prop
@[fun_prop] theorem poly_nat_list_prod {l : α → List ℕ} (h : Poly l) : Poly (fun x => (l x).prod) :=
  Poly.comp (f := fun l : List ℕ => l.prod) (g := l) nat_prod_base h
@[fun_prop] theorem poly_gcdA {β : Type} [Coding β] [Inhabited β] {b : α → ℕ} {l : α → List β}
    (hb : Poly b) (hl : Poly l) : Poly (fun x => Nat.gcdA (b x) (l x).length) := by
  have : (fun x => Nat.gcdA (b x) (l x).length) = fun x => Nat.gcdA (b x) ((l x).map (fun _ => ())).length := by
    funext x; simp
  rw [this]
  exact Poly.comp (f := fun p : ℕ × List Unit => Nat.gcdA p.1 p.2.length)
    (g := fun x => (b x, (l x).map (fun _ => ()))) poly_gcdA_base (Poly.pair hb (by fun_prop))
@[fun_prop] theorem poly_extR {d : α → ℕ} {u w : α → List ℕ} {K : α → ℕ}
    (hd : Poly d) (hu : Poly u) (hw : Poly w) (hK : Poly K) :
    Poly (fun x => extR (d x) (u x) (w x) (K x)) := by
  unfold extR; dsimp only; fun_prop
abbrev RD := List Sym × List Sym × List (List Sym) × List Sym × ℕ × List (List ℚ) × List ℚ
def toPar (x : RD) : Params where
  m := x.1.length
  r := x.2.1.length
  p := x.2.2.1.map List.length
  h := x.2.2.2.1.length
  D := x.2.2.2.2.1
  H := fun i j => ((x.2.2.2.2.2.1.getD i []).getD j 0).num
  t := fun j => (x.2.2.2.2.2.2.getD j 0).num + (((2 ^ (x.2.2.2.1.take (x.2.2.2.1.length - 1)).length : ℕ) : ℤ) - 1)
section
variable (x : RD)
@[simp] theorem toPar_m : (toPar x).m = x.1.length := rfl
@[simp] theorem toPar_r : (toPar x).r = x.2.1.length := rfl
@[simp] theorem toPar_p : (toPar x).p = x.2.2.1.map List.length := rfl
@[simp] theorem toPar_h : (toPar x).h = x.2.2.2.1.length := rfl
@[simp] theorem toPar_D : (toPar x).D = x.2.2.2.2.1 := rfl
end
theorem map_length_getElem! {β : Type} (L : List (List β)) (j : ℕ) :
    (L.map List.length)[j]! = (L.getD j []).length := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? <;> rfl
variable [Inhabited α]
@[fun_prop] theorem poly_prodT {x : α → RD} (hx : Poly x) : Poly (fun y => (toPar (x y)).prod) := by
  unfold Params.prod; simp only [toPar_p]; fun_prop
@[fun_prop] theorem poly_pjT {x : α → RD} {j : α → ℕ} (hx : Poly x) (hj : Poly j) :
    Poly (fun y => (toPar (x y)).p[j y]!) := by
  simp only [toPar_p, map_length_getElem!]; fun_prop
@[fun_prop] theorem poly_freeID {x : α → RD} {i j v : α → ℕ} (hx : Poly x) (hi : Poly i) (hj : Poly j)
    (hv : Poly v) : Poly (fun y => (toPar (x y)).freeID (i y) (j y) (v y)) := by
  unfold Params.freeID; simp only [toPar_p]; fun_prop
theorem freeInputs_eq (x : RD) (i : ℕ) : (toPar x).freeInputs i =
    (List.range x.2.2.1.length).flatMap fun j => (List.range (x.2.2.1.getD j []).length).map ((toPar x).freeID i j) := by
  unfold Params.freeInputs; simp only [toPar_p, List.length_map, map_length_getElem!]
@[fun_prop] theorem poly_freeInputs {x : α → RD} {i : α → ℕ} (hx : Poly x) (hi : Poly i) :
    Poly (fun y => (toPar (x y)).freeInputs (i y)) := by
  simp only [freeInputs_eq]; fun_prop
theorem iota_eq (x : RD) (j : ℕ) : (toPar x).iota j =
    ((((toPar x).prod / (x.2.2.1.getD j []).length : ℕ) : ℤ) *
      Nat.gcdA ((toPar x).prod / (x.2.2.1.getD j []).length) (x.2.2.1.getD j []).length % ((toPar x).prod : ℤ)).toNat := by
  unfold Params.iota; simp only [toPar_p, map_length_getElem!]
@[fun_prop] theorem poly_iota {x : α → RD} {j : α → ℕ} (hx : Poly x) (hj : Poly j) :
    Poly (fun y => (toPar (x y)).iota (j y)) := by
  simp only [iota_eq]; fun_prop
theorem freeWeights_eq (x : RD) : (toPar x).freeWeights =
    (List.range x.2.2.1.length).flatMap fun j => (List.range (x.2.2.1.getD j []).length).map (fun v => (toPar x).iota j * v) := by
  unfold Params.freeWeights; simp only [toPar_p, List.length_map, map_length_getElem!]
@[fun_prop] theorem poly_freeWeights {x : α → RD} (hx : Poly x) : Poly (fun y => (toPar (x y)).freeWeights) := by
  simp only [freeWeights_eq]; fun_prop
@[fun_prop] theorem poly_s2choices {x : α → RD} (hx : Poly x) : Poly (fun y => (s2X0 (toPar (x y))).choices) := by
  have : ∀ y, (s2X0 (toPar (x y))).choices = (List.range (x y).1.length).flatMap fun i =>
      (List.range (x y).2.2.1.length).map fun j =>
        ((List.range ((x y).2.2.1.getD j []).length).map ((toPar (x y)).freeID i j)).toFinset := by
    intro y; unfold s2X0; simp only [toPar_m, toPar_p, List.length_map, map_length_getElem!]
  simp only [this]; fun_prop
@[fun_prop] theorem poly_s2E {x : α → RD} {i : α → ℕ} (hx : Poly x) (hi : Poly i) :
    Poly (fun y => s2E (toPar (x y)) (i y)) := by
  unfold s2E s2base tsz; simp only [toPar_m, toPar_p, toPar_D]; fun_prop
@[fun_prop] theorem poly_st2model {x : α → RD} (hx : Poly x) :
    Poly (fun y => (residueStageTwo (toPar (x y))).model) := by
  simp only [residueStageTwo_eq, toPar_m, toPar_h]; fun_prop
@[fun_prop] theorem poly_ratNum {q : α → ℚ} (hq : Poly q) : Poly (fun y => (q y).num) :=
  Poly.comp (f := fun q : ℚ => q.num) (g := q) (Poly.of_program PolyProgram.ratNum) hq
theorem Hn_eq (x : RD) (r i : ℕ) : Hn (toPar x) r i =
    if r < x.2.1.length then (if i < x.1.length then ((x.2.2.2.2.2.1.getD r []).getD i 0).num else 0) else 0 := by
  unfold Hn; by_cases h1 : r < x.2.1.length <;> by_cases h2 : i < x.1.length <;> simp [h1, h2, toPar]
theorem tn_eq (x : RD) (j : ℕ) : tn (toPar x) j =
    if j < x.1.length then (x.2.2.2.2.2.2.getD j 0).num +
      (((2 ^ (x.2.2.2.1.take (x.2.2.2.1.length - 1)).length : ℕ) : ℤ) - 1) else 0 := by
  unfold tn; by_cases h1 : j < x.1.length <;> simp [h1, toPar]
@[fun_prop] theorem poly_Hn {x : α → RD} {r i : α → ℕ} (hx : Poly x) (hr : Poly r) (hi : Poly i) :
    Poly (fun y => Hn (toPar (x y)) (r y) (i y)) := by
  simp only [Hn_eq]; fun_prop
@[fun_prop] theorem poly_tn {x : α → RD} {j : α → ℕ} (hx : Poly x) (hj : Poly j) :
    Poly (fun y => tn (toPar (x y)) (j y)) := by
  simp only [tn_eq]; fun_prop
@[fun_prop] theorem poly_dn {x : α → RD} {r : α → ℕ} (hx : Poly x) (hr : Poly r) :
    Poly (fun y => dn (toPar (x y)) (r y)) := by
  unfold dn; simp only [toPar_m, toPar_D]; fun_prop
theorem rsW_eq' (x : RD) (r : ℕ) : rsW (toPar x) r = (List.range x.1.length).flatMap (fun i =>
    (List.range x.2.2.2.1.length).map (fun l =>
      ((((2 ^ (x.2.2.2.1.take l).length : ℕ) : ℤ) * Hn (toPar x) r i) % (x.2.2.2.2.1 : ℤ)).toNat)) := by
  unfold rsW
  simp only [toPar_m, toPar_h, toPar_D]
  apply List.flatMap_congr; intro i _
  apply List.map_congr_left; intro l hl
  simp only [List.mem_range] at hl
  rw [List.length_take, min_eq_left hl.le]; push_cast; rfl
@[fun_prop] theorem poly_rsW {x : α → RD} {r : α → ℕ} (hx : Poly x) (hr : Poly r) :
    Poly (fun y => rsW (toPar (x y)) (r y)) := by
  simp only [rsW_eq']; fun_prop
theorem rsIns_eq' (a : Params) : rsIns a =
    (List.range a.m).flatMap (fun i => (List.range a.h).map (fun l => ((s2E a i).2.2.1).getD l 0)) := by
  unfold rsIns
  apply List.flatMap_congr; intro i hi
  apply List.map_congr_left; intro l _
  rw [residueStageTwo_eq]
  simp only [List.mem_range] at hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
@[fun_prop] theorem poly_rsIns {x : α → RD} (hx : Poly x) : Poly (fun y => rsIns (toPar (x y))) := by
  simp only [rsIns_eq', toPar_m, toPar_h]; fun_prop
@[fun_prop] theorem poly_rsE {x : α → RD} {r : α → ℕ} (hx : Poly x) (hr : Poly r) :
    Poly (fun y => rsE (toPar (x y)) (r y)) := by
  unfold rsE rsbase rsDelta; simp only [toPar_m, toPar_h, toPar_D]; fun_prop
@[fun_prop] theorem poly_rsFix {x : α → RD} {r : α → ℕ} (hx : Poly x) (hr : Poly r) :
    Poly (fun y => rsFix (toPar (x y)) (r y)) := by
  unfold rsFix; fun_prop
theorem poly_model : Poly (fun x : RD => (residueSystem (toPar x)).model) := by
  simp only [residueSystem_eq, toPar_r]
  fun_prop
end ChvatalOneHard398.SAT.PP
namespace ChvatalOneHard398.SAT.PP
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ChvatalOneHard398.SAT
def rparse (w : List Sym) : RD :=
  (Codec.piece 0 w, Codec.piece 1 w, Codec.listParse (Codec.piece 2 w), Codec.piece 3 w,
    Codec.symNat (Codec.piece 4 w), Codec.matParse (Codec.piece 5 w), Codec.vecParse (Codec.peel 6 w))
theorem poly_rparse : Poly rparse := by
  have h0 := Codec.piece_poly 0
  have h1 := Codec.piece_poly 1
  have h2 : Poly (fun w => Codec.listParse (Codec.piece 2 w)) := Poly.comp Codec.listParse_poly (Codec.piece_poly 2)
  have h3 := Codec.piece_poly 3
  have h4 : Poly (fun w => Codec.symNat (Codec.piece 4 w)) := Poly.comp Codec.symNat_poly (Codec.piece_poly 4)
  have h5 : Poly (fun w => Codec.matParse (Codec.piece 5 w)) := Poly.comp Codec.matParse_poly (Codec.piece_poly 5)
  have h6 : Poly (fun w => Codec.vecParse (Codec.peel 6 w)) := Poly.comp Codec.vecParse_poly (Codec.peel_poly 6)
  exact Poly.pair h0 (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 (Poly.pair h5 h6)))))
def shiftP (a : Params) : Params := {a with t := fun i => a.t i + ((2 : ℤ) ^ (a.h - 1) - 1)}
theorem params_ext (a b : Params) (hm : a.m = b.m) (hr : a.r = b.r) (hp : a.p = b.p) (hh : a.h = b.h)
    (hD : a.D = b.D) (hH : ∀ i j, Hn a i j = Hn b i j) (ht : ∀ j, tn a j = tn b j) : a = b := by
  cases a; cases b
  simp only at hm hr hp hh hD
  subst hm hr hp hh hD
  congr
  · funext i j
    have := hH i j
    simpa [Hn, i.2, j.2] using this
  · funext j
    have := ht j
    simpa [tn, j.2] using this
theorem rowsL_getD {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) (i j : ℕ) (hi : i < p) (hj : j < q) :
    ((Codec.rowsL A).getD i []).getD j 0 = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Codec.rowsL, List.getD_eq_getElem?_getD, hi, hj]
theorem ofFn_getD {q : ℕ} (v : Fin q → ℚ) (j : ℕ) (hj : j < q) : (List.ofFn v).getD j 0 = v ⟨j, hj⟩ := by
  simp [List.getD_eq_getElem?_getD, hj]
theorem toPar_rparse_gen (a : Params) (w : List Sym) (E : Codec.parseParams w = Codec.paramsData a) :
    toPar (rparse w) = shiftP a := by
  have k : Codec.parseParams w = ((Codec.piece 0 w).length, (Codec.piece 1 w).length,
      (Codec.listParse (Codec.piece 2 w)).map List.length, (Codec.piece 3 w).length,
      Codec.symNat (Codec.piece 4 w), Codec.matParse (Codec.piece 5 w), Codec.vecParse (Codec.peel 6 w)) := by
    unfold Codec.parseParams; rfl
  rw [k] at E
  unfold Codec.paramsData at E
  simp only [Prod.mk.injEq] at E
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := E
  apply params_ext
  · simp only [toPar_m, rparse]; exact e0
  · simp only [toPar_r, rparse]; exact e1
  · simp only [toPar_p, rparse]; exact e2
  · simp only [toPar_h, rparse]; exact e3
  · simp only [toPar_D, rparse]; exact e4
  · intro i j
    rw [Hn_eq]
    show _ = Hn a i j
    unfold Hn
    simp only [rparse, e0, e1, e5]
    by_cases h1 : i < a.r <;> by_cases h2 : j < a.m <;> simp only [h1, h2, and_self, and_false, false_and,
      dite_true, dite_false, if_true, if_false]
    simp [Codec.rowsL, List.getD_eq_getElem?_getD, h1, h2, Matrix.of_apply]
  · intro j
    rw [tn_eq]
    show _ = (if h : j < a.m then a.t ⟨j, h⟩ + ((2 : ℤ) ^ (a.h - 1) - 1) else 0)
    simp only [rparse, e0, e6]
    split_ifs with h1
    · rw [ofFn_getD _ j h1, Rat.num_intCast, List.length_take, e3, min_eq_left (Nat.sub_le _ _)]
      push_cast; rfl
    · rfl
theorem toPar_rparse (a : Params) : toPar (rparse (encParams a)) = shiftP a :=
  toPar_rparse_gen a _ (Codec.parseParams_enc a)
theorem latticeFormula_eq (a : Params) :
    latticeFormula a = exactToSAT (funExactC (residueSystem (toPar (rparse (encParams a)))).model) := by
  rw [toPar_rparse, funExactC_eq _ (residueSystem_small _)]
  rfl
theorem poly_main : Poly (fun c : Bridge.Coded encParams => encFormula (latticeFormula c.val)) := by
  have h1 : Poly (fun c : Bridge.Coded encParams => rparse (encParams c.val)) :=
    Poly.comp poly_rparse (Bridge.coded_val_poly encParams)
  have h2 := Poly.comp poly_model h1
  have h3 := Poly.comp poly_funExactC h2
  have h4 := Poly.comp poly_exactToSAT h3
  have h5 := Poly.comp poly_encFormula h4
  have : (fun c : Bridge.Coded encParams => encFormula (latticeFormula c.val)) =
      fun c => encFormula (exactToSAT (funExactC (residueSystem (toPar (rparse (encParams c.val)))).model)) := by
    funext c; rw [latticeFormula_eq]
  rw [this]; exact h5
end ChvatalOneHard398.SAT.PP
open ChvatalOneHard398.SAT
theorem solution : PolyTime encParams encFormula latticeFormula :=
  Bridge.polyTime_of_poly (Bridge.coded_mk_poly ChvatalOneHard398.SAT.PP.poly_main)
