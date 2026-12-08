-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch.privatePrograms_scalarBound
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:42:01.016458+00:00
-- url     : https://prove2.me/submissions/a114f093-976e-484b-982a-e025663786b0

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.PackedCellAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Site slab bounds in the complete private part of the assignment stack. -/
theorem siteBase_fits (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) :
    siteBase N cell c siteID aux v + aux v.val ≤ guessedSize N cell c + siteSize N cell c aux := by
  rw [siteBase, Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

variable [Fintype P]

variable {R : Type*} [CommSemiring R]

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

omit [Fintype P] in
/-- Site staging uses exactly the sum of the required widths on the owning cell. -/
theorem siteSize_eq (aux : N.Site → ℕ) : siteSize N cell c aux = testedWidth aux (fun v => cell v = c) :=
  filter_sum _ _

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankIncidenceCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

namespace Gadget

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankLocationBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

private theorem start_le {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ) (a : A) :
    CellSlabs.start row width a ≤ ∑ t, width t :=
  (Nat.le_add_right _ _).trans (CellSlabs.end_le_capacity row width a)

/-- Upper bound on a site's local start of a physical cable, even when the cable is empty. -/
theorem wireBase_le {D k p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin k) (portID : P ↪ Fin p)
    (aux : N.Site → ℕ) (v : {v : N.Site // cell v = c})
    (z : {z : N.Edge // N.src z = v.val ∨ N.dst z = v.val}) :
    wireBase N cell c edgeID portID aux v z ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  unfold wireBase
  split
  · apply (start_le _ _ _).trans
    change guessedSize N cell c ≤ _
    omega
  · exact Nat.add_le_add_left (start_le _ _ _) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Bounds on all serialized natural words imply the raw field conditions of a
sparse record, including histogram entries and all four box operands. -/
theorem recordFields_of_words (r : Record) (U : ℕ)
    (h : ∀ x ∈ Packet.record r, x ≤ U) : Packet.RecordFields r U := by
  cases r <;>
    simp [Packet.RecordFields,Record.GuardBound,CellSparse.Profile.PortBound,Packet.record,
      Packet.port,Packet.fieldList,Packet.vector,Packet.route] at h ⊢ <;> try tauto
  obtain ⟨_,hc,hb,hs,hl,hw,hh,h⟩ := h
  refine ⟨⟨hc,hw,hh,h _ (Or.inr (Or.inl rfl)),⟨hb,hs,hl⟩,fun r hr => ?_⟩,
    fun k hk => h _ (Or.inl hk)⟩
  repeat' apply And.intro
  all_goals apply h; exact Or.inr (Or.inr ⟨r,hr,by tauto⟩)

private theorem op_le (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp only [Op.apply] <;> omega

/-- Every intermediate arithmetic value is at most the sum of the scaled leaf bounds. -/
theorem eval_le {I : Type*} (f : WidthExpr I) (x : I → ℕ) {M : ℕ} (hx : ∀ i, x i ≤ M) :
    f.eval x ≤ coefficient f * (M+1) := by
  induction f with
  | field i => exact (hx i).trans (by simp [coefficient])
  | const k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | binary op a b ha hb =>
    rw [coefficient,Nat.add_mul]
    exact (op_le _ _ _).trans (Nat.add_le_add ha hb)

private theorem entry_le_sum {α : Type*} (f : α → ℕ) (l : List α) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact (ih ha).trans (Nat.le_add_left _ _)

/-- Every serialized public record at the site satisfies the concrete raw-field bound,
including values affected by offsets, merged IDs and the physical bundle addresses. -/
theorem emitted_recordFields (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (M : ℕ) (hx : ∀ i, x i ≤ M) (r : Record)
    (hr : r ∈ (format e first v).2.map (RecordCode.read x)) :
    Packet.RecordFields r (wordCoefficient e first v * (M+1)) := by
  apply recordFields_of_words
  intro k hk
  let rows := (format e first v).2
  have hm : k ∈ Packet.fieldList Packet.record (rows.map (RecordCode.read x)) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  rw [← tape_eval] at hm
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact (eval_le f x hx).trans (Nat.mul_le_mul_right _ (entry_le_sum coefficient (tape rows) f hf))

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFieldMonotone
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem port_mono {p : Port} {V U : ℕ} (a : Profile.PortBound V p) (h : V ≤ U) :
    Profile.PortBound U p := ⟨a.1.trans h,a.2.1.trans h,a.2.2.trans h⟩

theorem Record.GuardBound.mono {r : Record} {V U : ℕ} (hr : r.GuardBound V) (h : V ≤ U) : r.GuardBound U := by
  cases r with
  | box => trivial
  | zero => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2 h⟩
  | equal => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2.1 h,port_mono hr.2.2.2 h⟩
  | profile =>
    obtain ⟨c,w,hist,rs,s,hroute⟩ := hr
    refine ⟨c.trans h,w.trans h,hist.trans h,rs.trans h,port_mono s h,fun r hmem => ?_⟩
    obtain ⟨t,l,a,b⟩ := hroute r hmem
    exact ⟨t.trans h,l.trans h,port_mono a h,port_mono b h⟩

theorem Packet.RecordFields.mono {r : Record} {V U : ℕ} (hr : Packet.RecordFields r V) (h : V ≤ U) :
    Packet.RecordFields r U := by
  refine ⟨hr.1.mono h,?_⟩
  cases r with
  | box => obtain ⟨a,b,c,d⟩ := hr.2; exact ⟨a.trans h,b.trans h,c.trans h,d.trans h⟩
  | profile => exact fun i hi => (hr.2 i hi).trans h
  | _ => trivial

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G_C247 e p bin perm positive first q).Edge ↪ Fin next)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- The initial state exposes the true paid fragment, including its whole-bundle ties. -/
theorem directory (f : Factor) :
    (born w c incoming starts f).directory = PaidBinding.fragment w c 0 0 (source w c starts) [[f]] := by
  simp [Site.directory,Site.rows,born,PaidBinding.fragment]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

/-- Growing the retained history preserves all prior marked words and appends only
the concrete new interval descriptors. -/
theorem Site.markedWords_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords = s.markedWords ++ cuts.flatMap (marked ∘ Slice.record s) := by
  simp only [Site.markedWords,Site.retain_rows,List.flatMap_append,List.flatMap_map,Function.comp_def]

variable {I : Type*}

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 (prettyPrint := false) "G₀" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net a) v
local notation3 (prettyPrint := false) "cp₀" => Subtype.val (q s) a
local notation3 (prettyPrint := false) "inc₀" => incoming G₀ here₀

local notation3 (prettyPrint := false) "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The true copied bundle occupies its full intrinsic interval, even when the width is zero. -/
theorem physical_room : Room ws cp₀ inc₀ start₀ := by
  intro r
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  have h := wireEnd_le G₀ edgeID portID here₀ (PaidPhysical.cable e p bin perm positive first q s a v b)
  rw [OAI.Computability.BorderVNP.Packing.PaidPhysical.cable_width] at h
  exact h

variable (position : e.Entry → ℕ)

variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Erasing relocation tags gives the canonical unplaced packet words of the same row. -/
theorem marked_values (r : Record) : (marked r).map Prod.snd = Packet.record r := by
  have port (p : Port) : p.shift 0 = p := by cases p; simp [Port.shift]
  have route (t : Route) : t.shift 0 = t := by cases t; simp [Route.shift,port]
  have original : (r.shift 0).rebaseBox 0 = r := by
    cases r <;> simp [Record.shift,Record.rebaseBox,port,route]
  have tag (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by rcases a with ⟨k,n⟩; cases k <;> simp [Kind.move]
  simpa only [tag,original] using marked_move 0 0 r

/-- Raw bounds on all birth records give a bound on their frozen words, including the ABI tags. -/
theorem Site.scalarBound_of_recordFields (s : Site) {U : ℕ} (h : ∀ r ∈ s.rows, Packet.RecordFields r U) :
    s.ScalarBound (max 3 U) := by
  intro a ha
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp ha
  apply OAI.Computability.BorderVNP.CellSparse.Packet.record_fields r (h r hr)
  rw [← marked_values]
  exact List.mem_map.mpr ⟨a,hw,rfl⟩

/-- Each of the nine marked command fields fits the successor extent or the unit tag. -/
theorem Slice.marked_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  have hb := p.bases_le s h₁ h₂
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),
    (.plain,0),(.plain,1),(.bitAddress,s.size+p.newStart),(.plain,0),(.plain,1)] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The new history preserves the old scalar bound and adds fields bounded by the
actual successor extent. The maximum introduces no multiplicative factor per retention. -/
theorem Site.scalarBound_retain (s : Site) {U n : ℕ} (old : s.ScalarBound U) {cuts : List Slice}
    (h₁ : ∀ p ∈ cuts, p.oldStart+p.width ≤ s.incoming) (h₂ : ∀ p ∈ cuts, p.newStart+p.width ≤ n) :
    (s.retain n cuts).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [s.markedWords_retain,List.mem_append] at ha
  rcases ha with ho | hn
  · exact (old a ho).trans (le_max_left ..)
  · obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp hn
    exact (p.marked_le s (h₁ p hp) (h₂ p hp) a ha).trans (le_max_right ..)

namespace Layer

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (v : p.layout.Site) {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
  (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

end Layer
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionSlices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthOperandBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

local notation "G" => L e p bin perm positive first q
local notation "work" => workAt e p bin perm positive first q

variable {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

include cap in
/-- Singleton bank addresses remain bounded at the exact start of a zero-width row. -/
theorem birthBank_le (v : (G).Site) :
    guessedSize G id v + siteSize G id v work + suppliedSize G id v ≤ birthCapacity e M := by
  have hw : work v ≤ BankCharges.bound e*M := by
    rcases v with v | ⟨a,z⟩
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (BankCharges.site_le e p bin perm positive first q tile prior payload M cap a z)
  let old : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have hi : incoming G v ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G old pay v (fun z => tile z = tile v) rfl).trans (cap (tile v)))
  have hs : siteSize G id v work = work v := by rw [siteSize_eq]; simp [testedWidth]
  rw [hs]
  change guessedSize G id v + suppliedSize G id v ≤ M at hi
  unfold birthCapacity
  rw [Nat.add_mul,Nat.one_mul]
  omega

variable (a : S) {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation "fields" => raw e p bin perm positive first q a siteID edgeID portID

include cap in
/-- The actual origin or terminal location comes from a finite site offset, its
local zero box number, or a true incident cable at the selected end. -/
theorem birthLocation_le (z : Σ v : TemplateSite e, Location e v) : fields (.inr z) ≤ birthCapacity e M := by
  have bank := birthBank_le e p bin perm positive first q tile prior payload M cap
  rcases z with ⟨v,(_ | _ | b)⟩
  · let u : (G).Site := .inr ⟨a,v⟩
    have h := siteBase_fits G id u siteID work ⟨u,rfl⟩
    exact ((Nat.le_add_right _ _).trans h).trans ((Nat.le_add_right _ _).trans (bank u))
  · exact Nat.zero_le _
  · change (reference e v b).elim 0 _ ≤ _
    cases hr : reference e v b with
    | none => exact Nat.zero_le _
    | some z =>
      let wire : (G).Edge := .inr (.inr ⟨a,z.1⟩)
      let u := incidentSite G wire z.2
      exact (wireBase_le G id u edgeID portID work ⟨u,rfl⟩ (incidentWire G wire z.2)).trans (bank u)

include cap in
/-- All prepared origin, terminal and paid operand words fit a single linear
bound from the true tile cap, including the selected counts and physical bases. -/
theorem birthPrepared_le (hm : 0 < m) (r : Prepared e) : word e fields r ≤ birthCapacity e M := by
  obtain ⟨hh,hp⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have h : BankCharges.bound e*M ≤ birthCapacity e M := by unfold birthCapacity; rw [Nat.add_mul]; omega
  rcases r with r | ⟨i,v,b⟩ | z
  · exact (hh r).trans h
  · exact (hp i v b).trans h
  · exact birthLocation_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID z

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionIncoming
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (v : N.Site)

variable [Fintype P]

variable {m n np : ℕ} (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Subdivision retains every earlier private table and sweep. Its only static
increase is the serialization and guard cost of the selected whole-word ties. -/
theorem original_program_charges (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.staticNodes ≤ s.staticNodes + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) ∧
    t.expandedLoad = s.expandedLoad + s.incoming := by
  dsimp only [originalProgram]
  rw [s.staticNodes_retain, s.expandedLoad_retain]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (cuts_count N routes v oldID newID portID)) _,rfl⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthScalarLimits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All fixed-record fields are controlled by the same template constant. -/
theorem birthFrozen_le (t : Fin D × Bool) (v : TemplateSite e) (M B : ℕ) :
    wordCoefficient e t v * (birthCapacity e M+1) ≤ birthScalarLimit e M B := by
  have h : wordCoefficient e t v ≤ birthWordCoefficient e :=
    (Finset.le_sup (f := fun u : TemplateSite e => wordCoefficient e t u) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun a : Fin D × Bool => Finset.univ.sup fun u : TemplateSite e => wordCoefficient e a u)
        (Finset.mem_univ t))
  have hc := Nat.mul_le_mul_right (birthCapacity e M+1) h
  unfold birthScalarLimit
  omega

/-- Numeric raw record bounds cover the marked integer tape, including the
fixed opcode of a profile command. -/
theorem birthScalar_of_records (M B : ℕ) (s : Site)
    (h : ∀ r ∈ s.rows, Packet.RecordFields r (birthScalarLimit e M B)) :
    s.ScalarBound (birthScalarLimit e M B) := by
  intro x hx
  apply (s.scalarBound_of_recordFields h x hx).trans
  unfold birthScalarLimit
  omega

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap hm in
/-- Every public field of the actual origin at birth fits the common scalar
bound, before placement and regardless of the size of a zero-width selector. -/
theorem origin_scalarBound (B : ℕ) :
    (originSite e p bin perm positive first q a siteID edgeID portID).ScalarBound (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [originSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil] at hr
  change r ∈ (format e first (.inl ())).2.map (RecordCode.read (originWords e raw₀)) at hr
  exact (emitted_recordFields e first (.inl ()) (originWords e raw₀) (birthCapacity e M)
    (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      hm (pin e (.inl ()) i)) r hr).mono (birthFrozen_le e first (.inl ()) M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankTerminalScalarBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S) (m : ℕ) (names : S → ℕ)

/-- Both the clipped width and the untrimmed ordinal are bounded by the
old bin's population, up to a factor two for the latter. -/
theorem descriptor_numeric {a : S} (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    let d := descriptor N bin perm m names z b
    d.span ≤ count N bin a ∧ d.ordinal ≤ 2*count N bin a := by
  intro d
  have hc : (∑ i : {i : N.Edge // bin i = some a}, N.width i.val) = count N bin a := by
    simp [count,BinBits,Fintype.card_sigma]
  have hw : d.width ≤ count N bin a := (Finset.single_le_sum (f := fun i : {i : N.Edge // bin i = some a} =>
    N.width i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans_eq hc
  have hs : d.start ≤ count N bin a := by
    apply le_trans _ hc.le
    apply Finset.sum_le_sum
    intro i _
    change (if cableName N i.val < cableName N z.val then N.width i.val else 0) ≤ N.width i.val
    split <;> omega
  unfold CutDescriptor.span CutDescriptor.ordinal CutDescriptor.localStart overlapWidth cutOffset
  omega

end Shortening.SeedIntervals

namespace Packing.Inherited

open Crossing Crossing.Profile.Cell CellSparse Shortening Shortening.SeedIntervals Shortening.StaticRows
  Shortening.CombiningStep InheritedProfile BankSite BankJoint BankCharges BankPacket BankCircuit CellAddresses

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)
local notation3 (prettyPrint := false) "G" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "work₀" => workAt e p bin perm positive first q
local notation3 (prettyPrint := false) "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap pool in
private theorem hook_fields_le (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool) :
    Packet.RecordFields (terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src)
      (birthScalarLimit e M B) := by
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let v' : {x : (G).Site // id x = v} := ⟨v,rfl⟩
  let wire := incidentWire G u false
  let sb := siteBase G id v siteID work₀ v'
  let wb := wireBase G id v edgeID portID work₀ v' wire
  let desc := descriptor p.layout bin perm m binName z (some (d,true))
  let L := terminalLayout (blocks p.layout bin perm m a) m (q a).val
  let row : Unit ⊕ Unit ⊕ Fin e.count := .inr (.inl ())
  let base := (L.port row).base
  let S₀ := birthCapacity e M
  have hbank := birthBank_le e p bin perm positive first q tile prior payload M cap v
  have hsb : sb ≤ S₀ := ((Nat.le_add_right _ _).trans (siteBase_fits G id v siteID work₀ v')).trans
    ((Nat.le_add_right _ _).trans hbank)
  have hwb : wb ≤ S₀ := (wireBase_le G id v edgeID portID work₀ v' wire).trans hbank
  have hbase : base ≤ S₀ := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a (.inr (.inl first))
    have hb := OAI.Computability.BorderVNP.Packing.BankCharges.slice_le L row .base
    change base ≤ Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride at hb
    change _ + Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride ≤ _ at hs
    have h : BankCharges.bound e*M ≤ S₀ := by dsimp [S₀,birthCapacity]; rw [Nat.add_mul]; omega
    exact hb.trans ((Nat.le_add_left _ _).trans (hs.trans h))
  obtain ⟨hspan,hord⟩ := descriptor_numeric p.layout bin perm m binName z (some (d,true))
  change desc.span ≤ _ at hspan
  change desc.ordinal ≤ _ at hord
  have hp := pool (perm d a)
  change (1 ≤ _ ∧ desc.span ≤ _ ∧
    (sb+base+desc.ordinal*1 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _) ∧ (wb ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _)) ∧ True
  dsimp only [S₀] at hsb hwb hbase
  simp only [birthScalarLimit,Nat.mul_one,and_true]
  repeat' constructor <;> omega

include cap pool in
/-- All actual scalar words of a fresh terminal, including every cable-dependent
hook row in the physical order. Empty intervals retain their computed ordinal. -/
theorem terminal_scalarBound (hm : 0 < m) (t : Fin D × Bool) :
    (terminalSite e p bin perm positive first q a siteID edgeID portID binName t).ScalarBound
      (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [terminalSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hr
  rcases hr with ht | hh
  · change r ∈ (format e first (.inr (.inl t))).2.map (RecordCode.read (terminalWords e raw₀ t)) at ht
    exact (emitted_recordFields e first (.inr (.inl t)) (terminalWords e raw₀ t) (birthCapacity e M)
      (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
        hm (pin e (.inr (.inl t)) i)) r ht).mono (birthFrozen_le e first (.inr (.inl t)) M B)
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact hook_fields_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      binName B pool t.1 z _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPaidScalarBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile InheritedBank BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) (i : Fin e.count) (v : (e.net i).Site) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "G" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net i) v
local notation3 (prettyPrint := false) "c₀" => (q a).val i
local notation3 (prettyPrint := false) "start₀" => PaidSite.starts e p bin perm positive first q a i v edgeID portID
local notation3 (prettyPrint := false) "site₀" => PaidPhysical.site e p bin perm positive first q a i v
local notation3 (prettyPrint := false) "V₀" => (Sum.inr (Sum.inr ⟨i,v⟩) : TemplateSite e)

include cap hm in
/-- The physical source, affine copy headers and zero local box number of
every stored paid row fit the common numerical cap. This includes a paid
site of multiplicity zero, whose private table is still stored once. -/
theorem paid_scalarBound (B : ℕ) :
    (PaidSite.physical e p bin perm positive first q a i v edgeID portID position).ScalarBound
      (birthScalarLimit e M B) := by
  let S₀ := birthCapacity e M
  let C := BankCharges.bound e*M
  let data := PaidSite.source ws c₀ start₀
  let x := PaidBinding.fields ws c₀ 0 0 data
  have hb : C ≤ S₀ := by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul]; omega
  have hinc : incoming G site₀ ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) site₀
      (fun z => tile z = tile site₀) rfl).trans (cap (tile site₀)))
  have hwork : PaidSite.work ws c₀ ≤ C := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a V₀
    change _ + c₀*(1+2*PaidBox.arity e i v) ≤ C at hs
    change c₀*PaidBox.arity e i v + c₀*PaidBox.arity e i v ≤ C
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at hs
    omega
  have room := PaidSite.physical_room e p bin perm positive first q a i v edgeID portID
  obtain ⟨_,hh⟩ := header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have hx : ∀ b, x b ≤ S₀ := by
    rintro (_ | _ | h | r)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hh i v h).trans hb
    · have start : start₀ r ≤ M := ((Nat.le_add_right _ _).trans (room r)).trans hinc
      change PaidSite.work ws c₀ + start₀ r ≤ S₀
      exact (Nat.add_le_add hwork start).trans_eq (by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul,Nat.one_mul])
  apply birthScalar_of_records
  intro r hr
  change r ∈ (PaidSite.born ws c₀ (incoming G site₀) start₀ (PaidBox.tableFactor e position i v)).directory.records at hr
  rw [PaidSite.directory] at hr
  change r ∈ (format e first V₀).2.map (RecordCode.read x) at hr
  exact (emitted_recordFields e first V₀ x S₀ hx r hr).mono (birthFrozen_le e first V₀ M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankFreshScalarBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows InheritedProfile
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)

include cap hm pool in
/-- The concrete replay can use a single uniform scalar bound on the origin,
every terminal and every paid site actually inserted by the round. -/
theorem roundSites_fresh_scalarBound (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (v : TemplateSite e) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨a,v⟩)).ScalarBound
      (birthScalarLimit e M B) := by
  rcases v with _ | t | ⟨i,v⟩
  · exact origin_scalarBound e p bin perm positive first q tile prior payload M cap hm a siteID edgeID portID B
  · exact terminal_scalarBound e p bin perm positive first q tile prior payload M cap a siteID edgeID portID binName B pool hm t
  · exact paid_scalarBound e p bin perm positive first q tile prior payload M cap hm a i v edgeID portID position B

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

variable [Fintype P]

variable (data : ∀ i, RecordData (child i).pack.layout)

variable (e : PaidIdentity K D m) (q : s.Index e)

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

set_option maxHeartbeats 2000000 in
/-- The destination cable ordering preserves the cumulative bound on every tile. -/
theorem savedBankData_within (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (data j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveBankData S i c q data) ex (loadMultiplier e*C*k*T) := by
  let result := (F.stage i c).result e q
  let sewn := (F.stage i c).bankRecordData e q data
  have cap := (F.stage i c).bankRecordData_within e q data cert ex T hT old
  let tested (f : Fintype (Fin k × Port k P i.val)) :=
    @RecordsWithin D _ _ _ f _ _ _ result sewn ex (loadMultiplier e*C*k*T)
  have raw := (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := k) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))).mpr cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) portFintype ex sewn.prior sewn.payload
    (fun v => productAddress (depth (i.val+1)) (result.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (raw t)

set_option maxHeartbeats 2000000 in
/-- Per-tile cap for the cumulative bank fields of every attained dense histogram. -/
theorem replayBankRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayBankRecords S n hn flat fields q) ex
      ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, replayBankRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := F.replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let factor := 1+∑ i, loadMultiplier e*C i*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (data j) ex (factor^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have pos : 0 < factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT
    have saved := F.savedBankData_within S i c q.2 data ex pos (cert i c) child
    have stage_le : loadMultiplier e*C i*k ≤ factor :=
      (single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ _)
    intro t
    apply (saved t).trans
    exact (Nat.mul_le_mul_right (factor^n*T) stage_le).trans_eq (by dsimp only [factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

/-- Public charge of the new whole-word endpoint rows, in the order used by the installed program. -/
theorem original_publicNodes (v : N.Site) (s : Site) :
    (originalProgram N routes v oldID newID portID s).publicNodes =
      s.publicNodes + 1034 * (cuts N routes v oldID newID portID).length :=
  s.publicNodes_retain ..

/-- Public word fields and guard nodes of the relay's single compressed equality. -/
theorem relay_publicNodes (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).publicNodes = 1035 := by
  simp [Site.publicNodes, relaySite, Site.rows, relayRecord, CellSparse.Packet.fieldList,
    CellSparse.Packet.record, CellSparse.Packet.port, CellSparse.Directory.recordNodes, CellSparse.Record.guardMassBound]

private theorem programs_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (nextPayload : (G).Site → ℕ)
    (used : ex = true → ∀ v, nextPayload v ≤
      (subdividePrivatePrograms N routes oldID newID portID old v).program.expandedLoad) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.publicNodes
  apply localRecords_of_singletons G ex hist data pub nextPayload
  intro z
  let M := localRecords G ex hist data (fun u => u = z)
  have exchange := exchange_site_records G ex hist data pub nextPayload z
  change _ + boxCost ex (hist z) (data z) = M + boxCost ex (pub z) (nextPayload z) at exchange
  change _ ≤ 1040 * M
  cases z with
  | inl v =>
    have raw := raw_records_original N routes ex prior payload v
    change M = _ at raw
    have rows := (cuts_count N routes v oldID newID portID).trans
      ((OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.input_rows N ex prior payload v).trans raw.symm.le)
    have cost : pub (.inl v) ≤ prior v + 1034*M :=
      (original_publicNodes N routes oldID newID portID v (old v).program).le.trans
        (Nat.add_le_add (cap v) (Nat.mul_le_mul_left _ rows))
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at exchange
      omega
    | true =>
      have size := (original_program_charges N routes v oldID newID portID (old v).program).2
      rw [(old v).size] at size
      have extra : nextPayload (.inl v) ≤ (old v).program.expandedLoad + incoming N v :=
        (used rfl (.inl v)).trans size.le
      have inc : incoming N v ≤ M := (CellAddresses.wireCapacity_le N id v prior payload).trans raw.symm.le
      have paid := work rfl v
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + nextPayload (.inl v))) at exchange
      omega
  | inr j =>
    have unit : 1 ≤ M := one_le_siteRecords G ex hist data (.inr j)
    have cost : pub (.inr j) = 1035 := relay_publicNodes N routes newID portID j
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at exchange
      omega
    | true =>
      have extra : nextPayload (.inr j) ≤ 0 := (used rfl (.inr j)).trans (relay_charges N routes newID portID j).2.le
      change _ + 1 = M + (pub (.inr j) + (1 + nextPayload (.inr j))) at exchange
      omega

/-- Both record modes on the actual subdivision charge the old descriptors. Expanded
records additionally charge the staged incidence suffix and the old private visits. -/
theorem bankPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap ex work _ (fun _ _ => le_rfl) test

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Both local record modes count the actual installed public words. Expanded mode also
accounts for the forced old incidence suffix at each retained site. -/
theorem installedBankPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ data.payload v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) ex
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  rcases s with ⟨input,r,rfl⟩
  intro tile
  have region := bankPrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload cap ex work
    (fun v => productAddress d (r.physical δ v) = tile)
  have raw := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hm tile
  change 1 + localRecords (input.layout.subdivide (r.routes δ)) ex _ _ _ ≤ _ at raw ⊢
  have scale (k : ℕ) : 1040 + 1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) region).trans
    ((scale _).le.trans (Nat.mul_le_mul_left 1040 raw))

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicSubdivisionEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCompilerRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_forall {E : ℕ} {P : Type} {b : P → ℕ} {fin fin' : Fintype P} {d : ℕ}
    (Q : Site → Prop) (p saved : PlacedPack D P b K I d) (edges : p.pack.layout.Edge ↪ Fin E)
    (h : saved = p.dense edges) (u : @Site.Programs D P fin b p.pack.layout) (good : ∀ v, Q (u v).program) :
    ∀ v, Q ((carryPrivatePrograms p saved edges h (fin' := fin') u v).program) := by
  subst saved
  exact good

set_option maxHeartbeats 1800000 in
/-- Reindexing the selected programs through the exact saved cable order
preserves any pointwise property of the executable site program. -/
theorem savePrivatePrograms_forall (Q : Site → Prop) (i : Fin rounds) (c : Fin k → A i.val)
    (q : (F.stage i c).Index e) (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (step : ∀ v, Q (((F.stage i c).privatePrograms e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program)) :
    ∀ v, Q ((F.savePrivatePrograms store rows number i c q old v).program) := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carry_forall Q (st.result e q) (view (i.val+1) (F.advance i c q)) (store.number i c q)
    (store.stored i c q) next step

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateScalarReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank Epoch Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- The ordinary normalized record-factor certificate bounds every physical birth tile
from the expanded budgets of the actual children selected by the history. -/
theorem birthTileCap_of_children {C T : ℕ} (cert : s.RecordFactor e C) (hT : 0<T)
    (cap : ∀ j, RecordsWithin (child j) (data j) true T) :
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) (C*k*T) := by
  have bound := cert q true (fun j => (data j).prior) (fun j => (data j).payload) (T-1) (fun j t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact cap j t)
  rw [show 1+(T-1)=T by omega] at bound
  exact fun t => (Nat.le_add_left _ 1).trans (bound t)

/-- An attained normalized crossing preserves the scalar bound given by the
birth budget and the current site's extent, on retained and fresh sites alike. -/
theorem privatePrograms_scalarBound {M B U : ℕ} (hm : 0 < m)
    (cap : BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) M)
    (pool : ∀ a, count s.input.layout s.label a ≤ B) (limit : birthScalarLimit e M B ≤ U)
    (base : ∀ j v, let pr := (old j v).program
      pr.ScalarBound (max U (max 1 pr.size))) (v : (s.result e q).pack.layout.Site) :
    let pr := (s.privatePrograms e q old sites edges ports seeds number v).program
    pr.ScalarBound (max U (max 1 pr.size)) := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  rcases v with v | ⟨a,v⟩
  · let s₀ := previous v
    let inc := incoming (s.result e q).pack.layout (.inl v)
    have hin : s₀.incoming = incoming s.input.layout v := (old v.1 v.2).size.trans (s.input_incoming v.1 v.2).symm
    have cover := Layer.ordered_covers s.input oldID ports v e s.label s.perm seeds s.orient (0,false) q edges
    have retained := s₀.scalarBound_retain (base v.1 v.2) (fun z hz => (cover.oldFit z hz).trans_eq hin.symm) cover.newFit
    change (s₀.retain inc (cuts v)).ScalarBound (max U (max 1 (s₀.size+inc)))
    intro x hx
    have h := retained x hx
    change x.2 ≤ max (max U (max 1 s₀.size)) (max 1 (s₀.size+inc)) at h
    omega
  · have h := roundSites_fresh_scalarBound e s.input s.label s.perm s.orient (0,false) q _ _ _ M cap hm a
      sites edges ports seeds number B pool previous cuts v
    intro pr x hx
    exact (h x hx).trans (limit.trans (le_max_left ..))

end Stage

namespace Program

variable {b : ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] in
/-- Each stage's ordinary expanded tile bound fits the complete epoch's cumulative
factor, even when that stage occurs on a selected inner branch of the history. -/
theorem stageCapacity_le (C : Fin b → ℕ) (T : ℕ) (i : Fin b) :
    C i*k*((1+∑ j, loadMultiplier e*C j*k)^i.val*T) ≤ (1+∑ j, loadMultiplier e*C j*k)^b*T := by
  let f := 1+∑ j, loadMultiplier e*C j*k
  have hf : 0<f := Nat.add_pos_left (by decide : 0<1) _
  have hm : 0<loadMultiplier e := by unfold loadMultiplier; omega
  have step := (Finset.single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
  have h : C i*k ≤ f := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ hm)).trans step
  have pow := Nat.pow_le_pow_right hf (Nat.succ_le_of_lt i.isLt)
  calc
    C i*k*(f^i.val*T) ≤ f*(f^i.val*T) := Nat.mul_le_mul_right _ h
    _ = f^(i.val+1)*T := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ f^b*T := Nat.mul_le_mul_right _ pow

set_option maxHeartbeats 2400000 in
/-- Scalar bounds on the genuinely executed programs of every selected normalized
branch. The expanded tile budget is derived recursively from the original leaves;
the locality premise bounds the population of each selected bin on those tiles. -/
theorem replayPrivatePrograms_scalarBound (hm : 0 < m) (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (T : ℕ) (hT : 0<T) (L V U : ℕ)
    (large : (1+∑ j, loadMultiplier e*C j*k)^b*T ≤ L)
    (pool : ∀ i c (q : (F.stage i c).Index e) (prior payload : (F.stage i c).input.layout.Site → ℕ),
      let s := F.stage i c
      BirthTileCap e s.input s.label s.perm s.orient (0,false) q
        (fun v => productTileName (depth (i.val+1)) ((s.result e q).site v)) prior payload L →
      ∀ a, count s.input.layout s.label a ≤ V*L)
    (limit : birthScalarLimit e L (V*L) ≤ U) (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout) (leafCap : ∀ j, RecordsWithin (view 0 (flat j)) (data j) true T)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let s := (initial v).program
      s.ScalarBound (max U (max 1 s.size))) (q : F.FlatHist n hn flat) :
    ∀ v, let pr := (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q v).program
         pr.ScalarBound (max U (max 1 pr.size)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    let factor := 1+∑ j, loadMultiplier e*C j*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (fields j) true (factor^n*T) :=
      F.replayBankRecords_bound store C cert true T hT n (by omega) (sub j) (subData j) (fun x => leafCap _) (q.1 j)
    have hp : 0<factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0<1) _) _) hT
    let s := F.stage i c
    have cap := s.birthTileCap_of_children e q.2 fields (cert i c) hp child
    have full : BirthTileCap e s.input s.label s.perm s.orient (0,false) q.2
        (fun v => productTileName (depth (i.val+1)) ((s.result e q.2).site v)) (fun u => (fields u.1).prior u.2)
        (fun u => (fields u.1).payload u.2) L :=
      fun t => (cap t).trans ((stageCapacity_le (e := e) C T i).trans large)
    have good (j : Fin k) := ih (by omega) (sub j) (subData j) (fun x => leafCap _) (src j) (fun u => base ⟨j,u⟩) (q.1 j)
    exact F.savePrivatePrograms_forall store rows number (fun pr => pr.ScalarBound (max U (max 1 pr.size))) i c q.2 old
      (s.privatePrograms_scalarBound e q.2 old fields (rows.sites i c q.2) (store.number i c q.2) (rows.ports (i.val+1))
        (rows.seeds i) number hm full (pool i c q.2 _ _ full) limit good)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateSubdivisionScalars
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

private theorem relay_scalarBound (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).ScalarBound (max 1 (relaySite N routes newID portID j).size) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  have eqn : r = relayRecord N routes newID portID j := by simpa [relaySite,Site.rows] using hr
  subst r
  let left := wireStart G newID portID (.inr j) (leftHop N routes j)
  let right := wireStart G newID portID (.inr j) (rightHop N routes j)
  let inc := incoming G (.inr j)
  have hl : left + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (leftHop N routes j)
  have hr : right + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (rightHop N routes j)
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,N.width j.1),(.bitAddress,left),
    (.plain,0),(.plain,1),(.bitAddress,right),(.plain,0),(.plain,1)] at ha
  change a.2 ≤ max 1 (0+inc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Retention bounds each new scalar by the extended size. At a relay the width and both
hop bases fit in its current incidence bank, also for zero-width words. -/
theorem subdividePrivatePrograms_scalarBound (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (z : (G).Site) :
    let s := (subdividePrivatePrograms N routes oldID newID portID old z).program
    s.ScalarBound (max U (max 1 s.size)) := by
  dsimp only
  cases z with
  | inl v =>
    let s := (old v).program
    let inc := incoming G (.inl v)
    let fits := covers N routes v oldID newID portID
    have h := s.scalarBound_retain (n := inc) (bound v)
      (fun p hp => (fits.oldFit p hp).trans (old v).size.symm.le) fits.newFit
    intro a ha
    have val := h a ha
    change a.2 ≤ max (max U (max 1 s.size)) (max 1 (s.size+inc)) at val
    change a.2 ≤ max U (max 1 (s.size+inc))
    omega
  | inr j =>
    intro a ha
    exact (relay_scalarBound N routes newID portID j a ha).trans (le_max_right ..)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem same_scalarBound {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (v : M.Site) :
    let s := (samePrivatePrograms eqn old v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  subst M
  exact bound v

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1600000 in
/-- The scalar invariant follows the actual child rows, subdivision and saved network of
this enriched epoch, with the full current site extent at each installed leaf program. -/
theorem installedPrivatePrograms_scalarBound (U : ℕ)
    (bound : ∀ i v, (old i v).program.ScalarBound (max U (max 1 (old i v).program.size)))
    (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    let s := (E.installedPrivatePrograms rows c old i v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let changed := changePrivateInstance (fin' := portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    a.pack.layout prior
  have cap (u) : (changed u).program.ScalarBound (max U (max 1 (changed u).program.size)) :=
    same_scalarBound orig (old i) U (bound i) u
  let installed := subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) changed
  exact same_scalarBound saved installed U
    (subdividePrivatePrograms_scalarBound a.pack.layout (a.routes.routes S.radius)
      raw.edge new.edge (rows.ports 0) changed U cap) v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFlatCompilerRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Flattening the input site banks in row-major order preserves every
pointwise property of their current executable programs. -/
theorem nestedPrivatePrograms_forall (Q : Site → Prop) (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout) (h : ∀ i v, Q (initial i v).program) :
    ∀ v, Q ((nestedPrivatePrograms leaf n flat initial v).program) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z)))
      (fun z => h (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateScalarHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- All records in the actual program returned by this epoch meet the scalar invariant.
The bound L covers the full expanded epoch starting from the supplied child cap. -/
theorem privatePrograms_scalarBound (hm : 0 < m) (measured : E.Measures) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : E.F.Hist (E.run c).flat) :
    ∀ v, let s := (E.privatePrograms rows c old number q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let init := 1040*subdiv*B
  let C := fun i => (S.source.pattern i).record
  let stages := (1+∑ i, loadMultiplier e*C i*S.fanIn)^S.rounds
  let f := stages*init
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (hchild ⟨0,fanPos⟩ 1)
  have hi : 0 < init := by dsimp [init,subdiv]; positivity
  have eq : (1+S.finalCap)*f = S.publicProgramFactor*B := by
    change (1+S.finalCap)*(stages*(1040*subdiv*B)) = 1040*((1+S.finalCap)*stages*subdiv)*B
    ring
  have hbig : f ≤ L := ((Nat.le_mul_of_pos_left f (show 0 < 1+S.finalCap by omega)).trans_eq eq).trans large
  have leafCap := E.installedPrivatePrograms_bank_within rows c old true B hchild
  have initial := nestedPrivatePrograms_forall (fun x => (E.view 0 x).pack) (fun s => s.ScalarBound (max U (max 1 s.size)))
    _ run.flat leaf (E.installedPrivatePrograms_scalarBound rows c old U hscalar)
  apply E.F.replayPrivatePrograms_scalarBound E.saveNames rows number hm C E.records init hi L S.populationFactor U hbig
    ?_ limit S.rounds le_rfl run.flat data leafCap _ initial q
  intro i states hist prior payload s cap a
  have N := measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving
  have found := N.choose_spec S.positiveFanIn (fun j => E.view i.val (states j)) s (measured i states).some hist prior payload L cap a
  have card : N.choose ≤ S.populationFactor := Finset.single_le_sum
    (f := fun j => (measured_population_cap (I := Cube D) (B := (S.source.pattern j).bins.Bin) e S.saving).choose)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact found.trans (Nat.mul_le_mul_right L card)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch.privatePrograms_scalarBound := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch.privatePrograms_scalarBound
