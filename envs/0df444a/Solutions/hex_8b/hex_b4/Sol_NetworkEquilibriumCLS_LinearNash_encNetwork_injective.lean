-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.encNetwork_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:30:49.046465+00:00
-- url     : https://prove2.me/submissions/c1c6d6e3-ee45-4a99-9be4-e812c08c5d64

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.InjAux

theorem foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

def lead (w : List Bool) : ℕ := w.idxOf false
def natVal (w : List Bool) : ℕ := ((w.drop (lead w + 1)).take (lead w)).foldr Nat.bit 0
def natRest (w : List Bool) : List Bool := w.drop (2 * lead w + 1)

theorem lead_spec (n : ℕ) (r : List Bool) : lead (encNat n ++ r) = n.bits.length := by
  unfold lead encNat
  rw [List.append_assoc, List.idxOf_append_of_notMem]
  · simp
  · simp [List.mem_replicate]

theorem natVal_spec (n : ℕ) (r : List Bool) : natVal (encNat n ++ r) = n := by
  unfold natVal
  rw [lead_spec]
  simp [encNat, List.drop_append, foldr_bit_bits]

theorem natRest_spec (n : ℕ) (r : List Bool) : natRest (encNat n ++ r) = r := by
  unfold natRest
  rw [lead_spec]
  have : encNat n ++ r = (List.replicate n.bits.length true ++ false :: n.bits) ++ r := rfl
  rw [this, List.drop_left']
  simp; omega

def intRest (w : List Bool) : List Bool := natRest w.tail
def ratRest (w : List Bool) : List Bool := natRest (intRest w)
def ratVal (w : List Bool) : ℚ :=
  if w.headD false then -((natVal w.tail : ℚ) / (natVal (intRest w) : ℚ))
  else (natVal w.tail : ℚ) / (natVal (intRest w) : ℚ)

theorem ratVal_spec (q : ℚ) (r : List Bool) : ratVal (encRat q ++ r) = q := by
  unfold ratVal intRest
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.headD_cons, List.tail_cons,
    natVal_spec, natRest_spec]
  by_cases h : q.num < 0
  · simp only [h, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
      push_cast; ring
    rw [this, neg_div, neg_neg, Rat.num_div_den]
  · simp only [h, decide_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
    simp only [Bool.false_eq_true, if_false]
    rw [this, Rat.num_div_den]

theorem ratRest_spec (q : ℚ) (r : List Bool) : ratRest (encRat q ++ r) = r := by
  unfold ratRest intRest
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.tail_cons, natRest_spec]

/-- parse `k` items -/
def parseN {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) :
    ℕ → List Bool → List β × List Bool
  | 0, w => ([], w)
  | k + 1, w => let p := parseN val rest k (rest w); (val w :: p.1, p.2)

theorem parseN_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool) (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) : parseN val rest xs.length (xs.flatMap enc ++ r) = (xs, r) := by
  induction xs with
  | nil => simp [parseN]
  | cons b xs ih => simp [parseN, List.append_assoc, hval, hrest, ih]

def listOf {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) (u : List Bool) :
    List β × List Bool := parseN val rest (natVal u) (natRest u)

theorem listOf_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool) (_hne : ∀ b, enc b ≠ [])
    (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) : listOf val rest (encList enc xs ++ r) = (xs, r) := by
  unfold listOf
  simp only [encList, List.append_assoc, natRest_spec, natVal_spec]
  exact parseN_spec val rest enc hval hrest xs r

def edgeEnc (t : ℕ × ℕ × ℚ) : List Bool := encNat t.1 ++ encNat t.2.1 ++ encRat t.2.2
def edgeVal (w : List Bool) : ℕ × ℕ × ℚ := (natVal w, natVal (natRest w), ratVal (natRest (natRest w)))
def edgeRest (w : List Bool) : List Bool := ratRest (natRest (natRest w))
def plEnc (t : ℕ × ℕ) : List Bool := encNat t.1 ++ encNat t.2
def plVal (w : List Bool) : ℕ × ℕ := (natVal w, natVal (natRest w))
def plRest (w : List Bool) : List Bool := natRest (natRest w)

theorem encNat_ne (n : ℕ) : encNat n ≠ [] := by simp [encNat]

theorem edge_val (b : ℕ × ℕ × ℚ) (r : List Bool) : edgeVal (edgeEnc b ++ r) = b := by
  obtain ⟨a, c, q⟩ := b
  simp [edgeVal, edgeEnc, List.append_assoc, natVal_spec, natRest_spec, ratVal_spec]
theorem edge_rest (b : ℕ × ℕ × ℚ) (r : List Bool) : edgeRest (edgeEnc b ++ r) = r := by
  obtain ⟨a, c, q⟩ := b
  simp [edgeRest, edgeEnc, List.append_assoc, natRest_spec, ratRest_spec]
theorem pl_val (b : ℕ × ℕ) (r : List Bool) : plVal (plEnc b ++ r) = b := by
  obtain ⟨a, c⟩ := b
  simp [plVal, plEnc, List.append_assoc, natVal_spec, natRest_spec]
theorem pl_rest (b : ℕ × ℕ) (r : List Bool) : plRest (plEnc b ++ r) = r := by
  obtain ⟨a, c⟩ := b
  simp [plRest, plEnc, List.append_assoc, natRest_spec]

def rawE (G : Network) : List (ℕ × ℕ × ℚ) :=
  (List.finRange G.edges).map (fun e => ((G.tail e).val, (G.head e).val, G.alpha e))
def rawP (G : Network) : List (ℕ × ℕ) :=
  (List.finRange G.players).map (fun i => ((G.source i).val, (G.sink i).val))

theorem enc_eq (G : Network) :
    encNetwork G = encList encNat (List.range G.vertices) ++
      (encList edgeEnc (rawE G) ++ (encList plEnc (rawP G) ++ [])) := by
  simp only [encNetwork, encList, rawE, rawP, List.length_map, List.flatMap_map, List.append_nil,
    List.append_assoc, edgeEnc, plEnc]

end NetworkEquilibriumCLS.LinearNash.InjAux

open NetworkEquilibriumCLS.LinearNash.InjAux in
theorem solution :
    ∀ G G' : Network, encNetwork G = encNetwork G' → G = G' := by
  intro G G' h
  rw [enc_eq, enc_eq] at h
  have h1 := congrArg (listOf natVal natRest) h
  rw [listOf_spec natVal natRest encNat encNat_ne (fun b r => natVal_spec b r)
      (fun b r => natRest_spec b r),
    listOf_spec natVal natRest encNat encNat_ne (fun b r => natVal_spec b r)
      (fun b r => natRest_spec b r)] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hV, h2⟩ := h1
  have h3 := congrArg (listOf edgeVal edgeRest) h2
  rw [listOf_spec edgeVal edgeRest edgeEnc (fun b => by simp [edgeEnc, encNat_ne]) edge_val edge_rest,
    listOf_spec edgeVal edgeRest edgeEnc (fun b => by simp [edgeEnc, encNat_ne]) edge_val edge_rest] at h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨hE, h4⟩ := h3
  have h5 := congrArg (fun w => (listOf plVal plRest w).1) h4
  rw [listOf_spec plVal plRest plEnc (fun b => by simp [plEnc, encNat_ne]) pl_val pl_rest,
    listOf_spec plVal plRest plEnc (fun b => by simp [plEnc, encNat_ne]) pl_val pl_rest] at h5
  have hV' : G.vertices = G'.vertices := by
    simpa using congrArg List.length hV
  have hE' : G.edges = G'.edges := by
    simpa [rawE] using congrArg List.length hE
  have hP' : G.players = G'.players := by
    simpa [rawP] using congrArg List.length h5
  obtain ⟨V, E, P, ta, he, so, si, al⟩ := G
  obtain ⟨V', E', P', ta', he', so', si', al'⟩ := G'
  simp only at hV' hE' hP'
  subst hV' hE' hP'
  have hE2 : ∀ e : Fin E, (ta e).val = (ta' e).val ∧ (he e).val = (he' e).val ∧ al e = al' e := by
    intro e
    have := congrArg (fun l => l[e.val]?) hE
    simpa [rawE] using this
  have hP2 : ∀ i : Fin P, (so i).val = (so' i).val ∧ (si i).val = (si' i).val := by
    intro i
    have := congrArg (fun l => l[i.val]?) h5
    simpa [rawP] using this
  have : ta = ta' := funext fun e => Fin.ext (hE2 e).1
  have : he = he' := funext fun e => Fin.ext (hE2 e).2.1
  have : al = al' := funext fun e => (hE2 e).2.2
  have : so = so' := funext fun i => Fin.ext (hP2 i).1
  have : si = si' := funext fun i => Fin.ext (hP2 i).2
  subst_vars
  rfl
