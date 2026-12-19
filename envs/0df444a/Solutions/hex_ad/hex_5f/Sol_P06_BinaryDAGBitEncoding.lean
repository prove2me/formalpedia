-- Prove2me | solution 1 for P06_BinaryDAGBitEncoding
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:55:41.74835+00:00
-- url     : https://prove2.me/submissions/a9d0be67-4aed-45cd-8db6-7b04c24da8f8

import Definitions.hex_10.hex_ad.Def_P06_BinaryDAGBitEncodingModel

set_option autoImplicit false

namespace PitAuditBinaryEncoding

open PitAuditCircuit


theorem decodeBlockAddr_coordinates {s d : Nat} (a : BlockAddr s d) :
    decodeBlockAddr a.gate.val a.degree.val a.slot.val = some a := by
  simp [decodeBlockAddr, a.gate.isLt, a.degree.isLt, a.slot.isLt]

theorem decodeNodeKind_kindOfBinaryNode {s d : Nat} (node : BinaryNode s d) :
    decodeNodeKind (kindOfBinaryNode node) = some node := by
  cases node <;> simp [kindOfBinaryNode, decodeNodeKind, decodeBlockAddr_coordinates]
theorem actual_add_node_roundtrip {s d : Nat} (left right : BlockAddr s d) :
    decodeNodeKind (kindOfBinaryNode (.add left right)) = some (.add left right) :=
  decodeNodeKind_kindOfBinaryNode _

theorem actual_mul_node_roundtrip {s d : Nat} (left right : BlockAddr s d) :
    decodeNodeKind (kindOfBinaryNode (.mul left right)) = some (.mul left right) :=
  decodeNodeKind_kindOfBinaryNode _

theorem actual_input_label_roundtrip {s d : Nat} (label : Nat) :
    let node : BinaryNode s d := .input label
    decodeNodeKind (kindOfBinaryNode node) = some node :=
  decodeNodeKind_kindOfBinaryNode _

theorem decodeNodeKinds_map_kindOfBinaryNode {s d : Nat} (nodes : List (BinaryNode s d)) :
    decodeNodeKinds (nodes.map kindOfBinaryNode) = some nodes := by
  induction nodes with
  | nil => rfl
  | cons node nodes ih =>
      simp [decodeNodeKinds, decodeNodeKind_kindOfBinaryNode, ih]




theorem dagDecoding_generated_roundtrip {s : Nat} (d : Nat) (c : Circuit s) :
    dagDecoding d c (dagEncoding d c) = some (generatedBinaryNodes d c) := by
  simp [dagDecoding, dagEncoding, generatedNodeKinds, decodeNodeList_encode,
    decodeNodeKinds_map_kindOfBinaryNode]

theorem dagEncoding_roundtrip {s : Nat} (d : Nat) (c : Circuit s) :
    dagDecoding d c (dagEncoding d c) = some (generatedBinaryNodes d c) :=
  dagDecoding_generated_roundtrip d c

theorem generatedNodeKinds_length {s : Nat} (d : Nat) (c : Circuit s) :
    (generatedNodeKinds d c).length = s * (d + 1) * layerWidth d := by
  simp [generatedNodeKinds, generatedBinaryNodes, List.length_flatMap,
    List.length_map, List.length_finRange, Nat.mul_assoc]
theorem generatedBinaryNodes_length {s : Nat} (d : Nat) (c : Circuit s) :
    (generatedBinaryNodes d c).length = s * (d + 1) * layerWidth d := by
  have h := generatedNodeKinds_length d c
  change ((generatedBinaryNodes d c).map kindOfBinaryNode).length = _ at h
  simpa only [List.length_map] using h

theorem dagEncoding_bit_length_exact {s : Nat} (d : Nat) (c : Circuit s) :
    (dagEncoding d c).length =
      1 + (flattenedKinds (generatedNodeKinds d c)).foldr
        (fun n acc => 2 * (naturalBits n).length + 2 + acc) 0 := by
  exact encodeNodeList_length_exact _

theorem recordNaturals_length_le (node : NodeKind) :
    (recordNaturals (recordOfKind node)).length ≤ 7 := by
  cases node <;> simp [recordNaturals, recordOfKind]

theorem flattenedKinds_length_le_seven (nodes : List NodeKind) :
    (flattenedKinds nodes).length ≤ 7 * nodes.length := by
  induction nodes with
  | nil => simp [flattenedKinds]
  | cons node nodes ih =>
      change (recordNaturals (recordOfKind node) ++ flattenedKinds nodes).length ≤
        7 * (nodes.length + 1)
      simp only [List.length_append]
      have hnode := recordNaturals_length_le node
      calc
        (recordNaturals (recordOfKind node)).length + (flattenedKinds nodes).length ≤
            7 + 7 * nodes.length := Nat.add_le_add hnode ih
        _ = 7 * (nodes.length + 1) := by ring

theorem mem_le_foldr_max (xs : List Nat) (n : Nat) (h : n ∈ xs) :
    n ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.mem_cons] at h
      simp only [List.foldr_cons]
      rcases h with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

theorem encodeNaturals_length_le_actual (ns : List Nat) (k : Nat)
    (h : ∀ n ∈ ns, n < 2 ^ k) :
    (encodeNaturals ns).length ≤ 1 + ns.length * (2 * k + 2) := by
  rw [encodeNaturals_length_exact]
  induction ns with
  | nil => simp
  | cons n ns ih =>
      have hn := naturalBits_length_le n k (h n (by simp))
      have ht : ∀ a ∈ ns, a < 2 ^ k := by
        intro a ha
        exact h a (by simp [ha])
      have htail := ih ht
      simp only [List.length_cons, List.foldr_cons]
      have hmul : (ns.length + 1) * (2 * k + 2) =
          ns.length * (2 * k + 2) + (2 * k + 2) := by
        rw [Nat.add_mul]
        simp
      rw [hmul]
      omega

/-- A coarse polynomial-looking bit bound with a self-computed field width.
    The width includes the true input labels; no label-width premise is used. -/
theorem dagEncoding_bit_length_upper {s : Nat} (d : Nat) (c : Circuit s) :
    (dagEncoding d c).length ≤
      1 + (7 * (s * (d + 1) * layerWidth d)) *
        (2 * dagFieldBitWidth d c + 2) := by
  let fields := flattenedKinds (generatedNodeKinds d c)
  let k := dagFieldBitWidth d c
  have hpow : dagMaxField d c + 1 ≤ 2 ^ k := by
    dsimp [k, dagFieldBitWidth]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).1 le_rfl
  have hfields : ∀ n ∈ fields, n < 2 ^ k := by
    intro n hn
    have hle : n ≤ dagMaxField d c := by
      dsimp [dagMaxField]
      exact mem_le_foldr_max _ _ hn
    omega
  have hbits := encodeNaturals_length_le_actual fields k hfields
  have hcount := flattenedKinds_length_le_seven (generatedNodeKinds d c)
  rw [generatedNodeKinds_length] at hcount
  have hmul := Nat.mul_le_mul_right (2 * k + 2) hcount
  change (encodeNaturals fields).length ≤
    1 + (7 * (s * (d + 1) * layerWidth d)) * (2 * k + 2)
  exact Nat.le_trans hbits (Nat.add_le_add_left hmul 1)



/-- Every input label is retained as the complete natural-number field, not
    as a fixed-width truncation. -/
theorem input_label_record_roundtrip (v : Nat) :
    decodeNodeRecord (encodeNodeRecord (recordOfKind (.input v))) =
      some (recordOfKind (.input v)) := decodeNodeRecord_encode _

/-- The degenerate empty source has no generated nodes for every truncation. -/
theorem empty_source_nodes (d : Nat) (c : Circuit 0) : generatedNodeKinds d c = [] := by
  simp [generatedNodeKinds, generatedBinaryNodes]
theorem empty_source_binary_nodes (d : Nat) (c : Circuit 0) :
    generatedBinaryNodes d c = [] := by
  simp [generatedBinaryNodes]

theorem empty_source_encoding (d : Nat) (c : Circuit 0) :
    dagEncoding d c = [false] := by
  simp [dagEncoding, empty_source_nodes, encodeNodeList, flattenedKinds, encodeNaturals]

/-- At degree zero, each source gate still owns the prescribed three slots. -/
theorem degree_zero_node_count {s : Nat} (c : Circuit s) :
    (generatedBinaryNodes 0 c).length = 3 * s := by
  rw [generatedBinaryNodes_length]
  simp [layerWidth]
  omega

/-- Degree one yields two degree blocks, each with five slots. -/
theorem degree_one_node_count {s : Nat} (c : Circuit s) :
    (generatedBinaryNodes 1 c).length = 10 * s := by
  rw [generatedBinaryNodes_length]
  simp [layerWidth]
  omega

def addExample : NodeKind := .add 0 0 4 1 0 4
def mulExample : NodeKind := .mul 0 1 2 1 0 4

theorem arithmetic_tags_roundtrip :
    decodeNodeList (encodeNodeList [addExample, mulExample]) =
      some [addExample, mulExample] := decodeNodeList_encode _

theorem large_label_roundtrip (v : Nat) :
    decodeNodeList (encodeNodeList [.input v]) = some [.input v] := decodeNodeList_encode _

#print axioms dagEncoding_roundtrip
#print axioms decodeNodeKind_kindOfBinaryNode
#print axioms decodeNodeKinds_map_kindOfBinaryNode
#print axioms dagEncoding_bit_length_exact
#print axioms dagEncoding_bit_length_upper
#print axioms empty_source_nodes
#print axioms degree_zero_node_count
#print axioms degree_one_node_count
#print axioms arithmetic_tags_roundtrip
#print axioms large_label_roundtrip

/-- Root release theorem: actual-node round-trip, exact graph node count, and
    a bit-length upper bound whose width is computed from all encoded fields. -/
theorem solution {s : Nat} (d : Nat) (c : Circuit s) :
    dagDecoding d c (dagEncoding d c) = some (generatedBinaryNodes d c) ∧
    (generatedBinaryNodes d c).length = s * (d + 1) * layerWidth d ∧
    (dagEncoding d c).length ≤
      1 + (7 * (s * (d + 1) * layerWidth d)) *
        (2 * dagFieldBitWidth d c + 2) := by
  exact ⟨dagEncoding_roundtrip d c, generatedBinaryNodes_length d c,
    dagEncoding_bit_length_upper d c⟩

#print axioms solution

end PitAuditBinaryEncoding

/-- The platform consumes the root theorem with exactly the metadata contract. -/
theorem _root_.solution {s : Nat} (d : Nat) (c : PitAuditCircuit.Circuit s) :
    PitAuditBinaryEncoding.dagDecoding d c (PitAuditBinaryEncoding.dagEncoding d c) =
      some (PitAuditBinaryEncoding.generatedBinaryNodes d c) ∧
    (PitAuditBinaryEncoding.generatedBinaryNodes d c).length =
      s * (d + 1) * PitAuditCircuit.layerWidth d ∧
    (PitAuditBinaryEncoding.dagEncoding d c).length ≤
      1 + (7 * (s * (d + 1) * PitAuditCircuit.layerWidth d)) *
        (2 * PitAuditBinaryEncoding.dagFieldBitWidth d c + 2) := by
  exact PitAuditBinaryEncoding.solution d c

#print axioms _root_.solution
