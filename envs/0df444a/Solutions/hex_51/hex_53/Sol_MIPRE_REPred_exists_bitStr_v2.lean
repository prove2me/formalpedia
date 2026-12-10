-- Prove2me | solution 1 for MIPRE.REPred.exists_bitStr_v2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T17:38:33.50023+00:00
-- url     : https://prove2.me/submissions/a2a65911-0ae1-4e6b-8937-390b4672ccd3

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

/-!
# Additional recursively-enumerable language operations

These lemmas use only Mathlib's computability theory and the definition of
`MIPRE.IsRE`; they do not use the ambient machine semidecider construction.
-/

namespace MIPRE

open Cost
open Encodable

/-- A decidable computable relation has an r.e. existential projection over bit strings. -/
theorem REPred.exists_bitStr {α : Type*} [Primcodable α] {R : α → BitStr → Prop}
    (hR : ComputablePred fun p : α × BitStr => R p.1 p.2) :
    REPred fun a => ∃ z, R a z := by
  classical
  have hcode : Computable fun p : α × ℕ => (p.1, (Encodable.decode (α := BitStr) p.2).getD []) :=
    Computable.fst.pair ((Primrec.option_getD.comp Primrec.decode (Primrec.const [])).to_comp.comp Computable.snd)
  have hdec : Computable fun p : α × ℕ => decide (R p.1 ((Encodable.decode (α := BitStr) p.2).getD [])) :=
    hR.decide.comp hcode
  have hs : Partrec (fun a => Nat.rfind fun n =>
      Part.some (decide (R a ((Encodable.decode (α := BitStr) n).getD [])))) :=
    Partrec.rfind hdec.partrec
  apply hs.dom_re.of_eq
  intro a
  change (Nat.rfind (show ℕ →. Bool from
    fun n => Part.some (decide (R a ((Encodable.decode (α := BitStr) n).getD []))))).Dom ↔ ∃ z, R a z
  rw [Nat.rfind_dom]
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(Encodable.decode (α := BitStr) n).getD [], by simpa using hn⟩
  · rintro ⟨z, hz⟩
    exact ⟨Encodable.encode z, by simpa using hz⟩

/-- Recursive enumerability is preserved by appending a fixed suffix to the input. -/
theorem IsRE.padRight {L : Set BitStr} (hL : IsRE L) (s : BitStr) :
    IsRE {z | z ++ s ∈ L} :=
  Partrec.comp hL (Computable.list_append.comp Computable.id (Computable.const s))

/-- Recursive enumerability is preserved by prepending a fixed prefix to the input. -/
theorem IsRE.padLeft {L : Set BitStr} (hL : IsRE L) (s : BitStr) :
    IsRE {z | s ++ z ∈ L} :=
  Partrec.comp hL (Computable.list_append.comp (Computable.const s) Computable.id)

/-- Recursive enumerability is preserved by taking a fixed-length prefix of the input. -/
theorem IsRE.take {L : Set BitStr} (hL : IsRE L) (n : ℕ) :
    IsRE {z | z.take n ∈ L} :=
  Partrec.comp hL (Primrec.list_take.comp (Primrec.const n) Primrec.id).to_comp

/-- Recursive enumerability is preserved by deleting a fixed-length prefix of the input. -/
theorem IsRE.drop {L : Set BitStr} (hL : IsRE L) (n : ℕ) :
    IsRE {z | z.drop n ∈ L} :=
  Partrec.comp hL (Primrec.list_drop.comp (Primrec.const n) Primrec.id).to_comp

/-- Recursive enumerability is preserved by reversing the input bit string. -/
theorem IsRE.reverse {L : Set BitStr} (hL : IsRE L) :
    IsRE {z | z.reverse ∈ L} :=
  Partrec.comp hL Computable.list_reverse

/-- Recursive enumerability is preserved by any fixed bit-wise Boolean recoding. -/
theorem IsRE.mapBool {L : Set BitStr} (hL : IsRE L) (f : Bool → Bool) :
    IsRE {z | z.map f ∈ L} := by
  have hf : Primrec (fun z : BitStr => z.map f) :=
    Primrec.list_map Primrec.id ((Primrec.dom_bool f).comp Primrec.snd).to₂
  exact Partrec.comp hL hf.to_comp

end MIPRE



open MIPRE MIPRE.Cost

theorem solution {α : Type*} [Primcodable α] {R : α → BitStr → Prop}
    (hR : ComputablePred fun p : α × BitStr => R p.1 p.2) : REPred fun a => ∃ z, R a z :=
  MIPRE.REPred.exists_bitStr hR
