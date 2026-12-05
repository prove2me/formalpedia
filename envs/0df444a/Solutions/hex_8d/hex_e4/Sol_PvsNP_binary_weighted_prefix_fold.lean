-- Prove2me | solution 1 for PvsNP.binary_weighted_prefix_fold
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T01:56:32.946764+00:00
-- url     : https://prove2.me/submissions/be14347d-779f-4cf7-aa14-312c10ffd7cd

import Mathlib

set_option autoImplicit false

namespace PvsNP.BinaryWeightedPrefix

/-- Bits are read in chronological address order, most significant first. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- The fixed-width addresses preceding the supplied address in binary order. -/
def preceding : List Bool → List (List Bool)
  | [] => []
  | false :: rest => (preceding rest).map (false :: ·)
  | true :: rest => (words rest.length).map (false :: ·) ++ (preceding rest).map (true :: ·)

variable {V : Type} [AddCommMonoid V]

abbrev Layer (V : Type) [AddCommMonoid V] := Bool → (V →+ V)

def evaluate : List (Layer V) → List Bool → V → V
  | layer :: layers, bit :: bits, state => evaluate layers bits (layer bit state)
  | _, _, state => state

/-- Summing over all binary addresses uses one summed map per layer. -/
def total : List (Layer V) → V → V
  | [], state => state
  | layer :: layers, state => total layers (layer false state + layer true state)

theorem total_add (layers : List (Layer V)) (a b : V) :
    total layers (a + b) = total layers a + total layers b := by
  induction layers generalizing a b with
  | nil => rfl
  | cons layer layers previous =>
    simp only [total, map_add]
    rw [show layer false a + layer false b + (layer true a + layer true b) =
      (layer false a + layer true a) + (layer false b + layer true b) by ac_rfl, previous]

theorem total_zero (layers : List (Layer V)) : total layers 0 = 0 := by
  induction layers with
  | nil => rfl
  | cons layer layers previous => simpa only [total, map_zero, zero_add] using previous

theorem total_eq_address_sum (layers : List (Layer V)) (state : V) :
    total layers state = ((words layers.length).map (fun bits => evaluate layers bits state)).sum := by
  induction layers generalizing state with
  | nil => simp [total, words, evaluate]
  | cons layer layers previous =>
    simp only [total, total_add, List.length_cons, words, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, evaluate]
    rw [← previous, ← previous]

/-- Accumulate the mass of equal prefixes and of smaller prefixes. For a
one bit, send the equal prefix through the zero edge into the smaller state. -/
def prefixLayer (layer : Layer V) (bit : Bool) : (V × V) →+ (V × V) where
  toFun state :=
    (layer bit state.1,
      layer false state.2 + layer true state.2 + if bit then layer false state.1 else 0)
  map_zero' := by cases bit <;> simp
  map_add' a b := by
    cases bit <;> simp [map_add] <;> ac_rfl

/-- Exact prefix-sum transfer for a fixed address width. The second initial
channel permits more general initial smaller-prefix mass in the induction. -/
theorem prefix_channel_exact (layers : List (Layer V)) (bits : List Bool)
    (sameWidth : bits.length = layers.length) (matching smaller : V) :
    (evaluate (layers.map prefixLayer) bits (matching, smaller)).2 =
      total layers smaller + ((preceding bits).map (fun word => evaluate layers word matching)).sum := by
  induction layers generalizing bits matching smaller with
  | nil =>
    have empty : bits = [] := List.eq_nil_of_length_eq_zero sameWidth
    simp [empty, total, preceding, evaluate]
  | cons layer layers previous =>
    cases bits with
    | nil => simp at sameWidth
    | cons bit bits =>
      have width : bits.length = layers.length := by simpa using sameWidth
      cases bit with
      | false =>
        simp only [List.map_cons, evaluate, prefixLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Bool.false_eq_true, if_false, add_zero, previous bits width, total, preceding,
          List.map_map, Function.comp_def]
      | true =>
        simp only [List.map_cons, evaluate, prefixLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          if_true, previous bits width, total, total_add, preceding, List.map_append,
          List.sum_append, List.map_map, Function.comp_def, add_assoc]
        rw [width, ← total_eq_address_sum]

theorem prefix_from_zero (layers : List (Layer V)) (bits : List Bool)
    (sameWidth : bits.length = layers.length) (initial : V) :
    (evaluate (layers.map prefixLayer) bits (initial, 0)).2 =
      ((preceding bits).map (fun word => evaluate layers word initial)).sum := by
  rw [prefix_channel_exact layers bits sameWidth, total_zero, zero_add]

end PvsNP.BinaryWeightedPrefix

private theorem catalog_fold (bits : List Bool) :
    bits.foldr (fun bit (part : List (List Bool) × List (List Bool)) =>
      (part.1.map (false :: ·) ++ part.1.map (true :: ·),
        if bit then part.1.map (false :: ·) ++ part.2.map (true :: ·)
        else part.2.map (false :: ·))) ([[]], []) =
      (PvsNP.BinaryWeightedPrefix.words bits.length, PvsNP.BinaryWeightedPrefix.preceding bits) := by
  induction bits with
  | nil => rfl
  | cons bit bits previous =>
    cases bit <;> simp [previous, PvsNP.BinaryWeightedPrefix.words, PvsNP.BinaryWeightedPrefix.preceding]

theorem solution {V : Type} [AddCommMonoid V] (layers : List (Bool → (V →+ V)))
    (bits : List Bool) (sameWidth : bits.length = layers.length) (initial : V) :
    let catalog := bits.foldr (fun bit (part : List (List Bool) × List (List Bool)) =>
      (part.1.map (false :: ·) ++ part.1.map (true :: ·),
        if bit then part.1.map (false :: ·) ++ part.2.map (true :: ·)
        else part.2.map (false :: ·))) ([[]], [])
    let drive := fun (layers : List (Bool → (V →+ V))) (digits : List Bool) (seed : V) =>
      (layers.zip digits).foldl (fun acc entry => entry.1 entry.2 acc) seed
    let pairDrive := fun (layers : List (Bool → (V →+ V))) (digits : List Bool) (seed : V × V) =>
      (layers.zip digits).foldl (fun acc entry =>
        (entry.1 entry.2 acc.1, entry.1 false acc.2 + entry.1 true acc.2 +
          if entry.2 then entry.1 false acc.1 else 0)) seed
    (pairDrive layers bits (initial, 0)).2 = (catalog.2.map (fun word => drive layers word initial)).sum := by
  have scalarFold (ls : List (PvsNP.BinaryWeightedPrefix.Layer V)) (bs : List Bool) (s : V) :
      (ls.zip bs).foldl (fun acc entry => entry.1 entry.2 acc) s =
        PvsNP.BinaryWeightedPrefix.evaluate ls bs s := by
    induction ls generalizing bs s with
    | nil => rfl
    | cons layer ls previous =>
      cases bs with
      | nil => rfl
      | cons bit bs => exact previous bs (layer bit s)
  have pairFold (ls : List (PvsNP.BinaryWeightedPrefix.Layer V)) (bs : List Bool) (s : V × V) :
      (ls.zip bs).foldl (fun acc entry =>
        (entry.1 entry.2 acc.1, entry.1 false acc.2 + entry.1 true acc.2 +
          if entry.2 then entry.1 false acc.1 else 0)) s =
        PvsNP.BinaryWeightedPrefix.evaluate (ls.map PvsNP.BinaryWeightedPrefix.prefixLayer) bs s := by
    induction ls generalizing bs s with
    | nil => rfl
    | cons layer ls previous =>
      cases bs with
      | nil => rfl
      | cons bit bs => exact previous bs (PvsNP.BinaryWeightedPrefix.prefixLayer layer bit s)
  dsimp only
  rw [pairFold]
  simp only [scalarFold, catalog_fold]
  exact PvsNP.BinaryWeightedPrefix.prefix_from_zero layers bits sameWidth initial
