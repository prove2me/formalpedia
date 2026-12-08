-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.frozen_node_fixed
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:06:11.792143+00:00
-- url     : https://prove2.me/submissions/0bc37176-ed82-4d70-8845-ba2312b3e972

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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
-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowsOccupancy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Matched-prefix rows at the actual permuted source bin have one unique recovered seed. -/
theorem prefix_mem_iff (a : A) (d : Fin D) (c : p.layout.Edge) :
    (c, some (d,true)) ∈ (partition p.layout bin perm m).part a ↔ bin c = some (perm d a) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2.2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩

omit [Field K] in
/-- The hook rectangle is occupied exactly for a direction prefix of a charged old cable. -/
theorem selected_iff (c : p.layout.Edge) (b : Band D) :
    (c,b) ∈ (partition p.layout bin perm m).selected ↔
      (bin c).isSome = true ∧ ∃ d : Fin D, b = some (d,true) := by
  constructor
  · intro h
    let t := partition p.layout bin perm m
    obtain ⟨⟨a,v⟩,he⟩ := t.edgeIndex.surjective ⟨(c,b),h⟩
    have hv : v.val = (c,b) := congrArg Subtype.val he
    have ha : (c,b) ∈ t.part a := hv ▸ v.property
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨by rw [hc]; rfl, ⟨direction b,hb⟩⟩
  · rintro ⟨hc,d,rfl⟩
    cases h : bin c with
    | none => simp [h] at hc
    | some x =>
      let t := partition p.layout bin perm m
      have hs : (c, some (d,true)) ∈ t.part ((perm d).symm x) :=
        (prefix_mem_iff (m := m) p bin perm _ _ _).mpr (by rw [Equiv.apply_symm_apply]; exact h)
      exact (t.includeEdge _ ⟨(c,some (d,true)),hs⟩).property

end Shortening.StaticRows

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

-- OAI.Computability.BorderVNP.PackedInheritedProfileState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S) {ns ne np : ℕ} (siteID : (G_C249 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C249 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

variable (binName : S → ℕ)

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
/-- The physical cable numbers strictly increase through the complete hook enumeration. -/
theorem eligible_increasing (d : Fin D) :
    (eligible p bin perm a d).Pairwise (fun u v => cableName p.layout u.val < cableName p.layout v.val) := by
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  let _ := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  exact (Finset.sortedLT_sort (Finset.univ : Finset {z : p.layout.Edge // bin z = some (perm d a)})).pairwise

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint BankPacket
open scoped Classical

private theorem atOwner {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (v : N.Site) (z : Incident N v) (edge : N.Edge) (hz : z.val = edge) (side : Bool)
    (hs : (if side then N.src edge else N.dst edge) = v) :
    (if side then wireStart N edgeID portID (N.src edge) ⟨edge,.inl rfl⟩
     else wireStart N edgeID portID (N.dst edge) ⟨edge,.inr rfl⟩) = wireStart N edgeID portID v z := by
  subst edge
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> subst v <;> rfl

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 (prettyPrint := false) "G₀" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net a) v
local notation3 (prettyPrint := false) "cp₀" => Subtype.val (q s) a
local notation3 (prettyPrint := false) "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The selected end of every paid template bundle is the actual incident cable
used by the local sparse program. The source is selected at a paid self-loop. -/
theorem referenced_start (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    ∃ u side, reference e tag₀ r = some (u,side) ∧
      let edge : (G₀).Edge := .inr (.inr ⟨s,u⟩)
      (if side then wireStart G₀ edgeID portID ((G₀).src edge) ⟨edge,.inl rfl⟩
       else wireStart G₀ edgeID portID ((G₀).dst edge) ⟨edge,.inr rfl⟩) = start₀ r := by
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr z => (.inr (.inl (a,z.val)),false)
  let z := (Fintype.equivFin B).symm r
  let cable := PaidPhysical.cable e p bin perm positive first q s a v z
  have href : reference e tag₀ r = some (code z) := by
    change OAI.Computability.BorderVNP.Packing.BankJoint.paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : cable.val = .inr (.inr ⟨s,(code z).1⟩) := by
    change (PaidPhysical.cable e p bin perm positive first q s a v z).val = _
    cases z <;> rfl
  have hs := reference_site e p bin perm positive first q s tag₀ r (code z).1 (code z).2 href
  exact ⟨(code z).1,(code z).2,href,atOwner G₀ edgeID portID _ cable _ hz _ hs⟩

variable (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The common seed-packet emitter returns exactly the private persistent rows
when fed the site's zero offsets, physical histogram and intrinsic cable bases. -/
theorem emitted_rows (raw : Raw e → ℕ) (hc : raw (.inl (some a)) = cp₀)
    (ho : raw (.inr ⟨tag₀,none⟩) = 0) (hi : raw (.inr ⟨tag₀,some none⟩) = 0)
    (hb : ∀ r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)),
      raw (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r) :
    emitted e first raw tag₀ = (state₀).rows := by
  let f := PaidBox.tableFactor e position a v
  have fields : (fun i : Operands e tag₀ => word e raw (pin e tag₀ i)) =
      PaidBinding.fields ws cp₀ 0 0 (source ws cp₀ start₀) := by
    funext i
    rcases i with _ | _ | h | r
    · exact ho
    · exact hi
    · exact congrArg (fun c => PaidBox.header ws c h) hc
    · exact hb r
  have hrows : (state₀).rows = (PaidBinding.fragment ws cp₀ 0 0 (source ws cp₀ start₀) [[f]]).records := by
    exact congrArg CellSparse.Directory.records (directory ws cp₀ (incoming G₀ (PaidPhysical.site e p bin perm positive first q s a v)) start₀ f)
  rw [hrows]
  change (BankPacket.Paid.rows ws).map (RecordCode.read (fun i : Operands e tag₀ => word e raw (pin e tag₀ i))) = _
  rw [fields]
  rfl

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedVirtualBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype P] in
/-- The one site's staging block in its own virtual cell has precisely its own work length. -/
theorem singleton_size : siteSize N id v aux = aux v := by
  let : Unique {u : N.Site // id u = v} := ⟨⟨⟨v,rfl⟩⟩,fun z => Subtype.ext z.property⟩
  exact Fintype.sum_unique (fun z : {u : N.Site // id u = v} => aux z.val)

omit [Fintype P] in
/-- In a virtual cell with no internal wire bits the site's work starts at zero. -/
theorem singleton_start (empty : guessedSize N id v = 0) :
    siteBase N id v siteID aux ⟨v,rfl⟩ = 0 := by
  rw [siteBase,empty,zero_add,CellSlabs.start]
  apply Finset.sum_eq_zero
  intro z _
  obtain rfl : z = ⟨v,rfl⟩ := Subtype.ext z.property
  simp

/-- Any incident cable's physical port follows the site's work block at its
stable incidence address, including the case that the cable width vanishes. -/
theorem singleton_wire (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (z : Incident N v) :
    wireBase N id v edgeID portID aux ⟨v,rfl⟩ z = aux v+wireStart N edgeID portID v z := by
  simp only [wireStart,wireBase,id_eq,noLoop z,dite_false,externalBase,singleton_size,add_zero]
  omega

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S)

omit [Fintype P] in
/-- Every wire incident to a new profile origin or terminal joins two distinct
sites, including selected hooks attached to an old self-loop. -/
theorem profile_noLoop (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    ∀ z : Incident (G_C268 e p bin perm positive first q) v,
      (G_C268 e p bin perm positive first q).src z.val ≠ (G_C268 e p bin perm positive first q).dst z.val := by
  intro v z h
  have hs := z.property.elim id (h.trans ·)
  obtain ⟨z,hz⟩ := z
  rcases z with z | z | ⟨s,z⟩
  · cases h
  · dsimp only [v,seedSite] at hs
    cases hs
  · have hf := bank_fields e p bin perm positive first q s z
    change (G_C268 e p bin perm positive first q).src (.inr (.inr ⟨s,z⟩)) = _ at hs h
    rw [hf.1,hf.2.1] at h
    rw [hf.1] at hs
    rcases z with t | ⟨u,t⟩ | ⟨u,c⟩
    · cases h
    · cases h
    · rcases r with ⟨⟩ | t <;> dsimp only [v,seedSite,profileNode,templateSrc] at hs <;> cases hs

omit [Fintype P] in
/-- The virtual internal block at a profile site is empty. -/
theorem profile_empty (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    guessedSize (G_C268 e p bin perm positive first q) id v = 0 := by
  intro v
  apply Finset.sum_eq_zero
  intro z _
  exact False.elim (profile_noLoop e p bin perm positive first q a r ⟨z.val,.inl z.property.1⟩
    (z.property.1.trans z.property.2.symm))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedProfileRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (a : S)

variable {ns ne np : ℕ} (siteID : (G_C269 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C269 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "G₀" => G_C269 e p bin perm positive first q

local notation3 (prettyPrint := false) "v₀" => seedSite e p bin perm positive first q a
local notation3 (prettyPrint := false) "work₀" => workAt e p bin perm positive first q

omit [Fintype P] in
/-- The work prefix begins at zero for every true profile origin or terminal. -/
theorem profile_start (r : Unit ⊕ (Fin D × Bool)) :
    let v := v₀ (profileNode e r)
    siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
  singleton_start G₀ _ work₀ siteID (profile_empty e p bin perm positive first q a r)

variable (binName : S → ℕ)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedBirthRaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S) {ne np : ℕ} (edgeID : (G_C284 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "G₀" => G_C284 e p bin perm positive first q
local notation3 (prettyPrint := false) "j₀" => blocks p.layout bin perm m a

variable {ns : ℕ} (siteID : (G_C284 e p bin perm positive first q).Site ↪ Fin ns)

/-- On the origin or terminal's own prepared pins, the intrinsic raw operand
vector is precisely the one used by its proved birth state. -/
theorem relative_profile_words (r : Unit ⊕ (Fin D × Bool)) :
    let v := profileNode e r
    let trueRaw := raw e p bin perm positive first q a siteID edgeID portID
    let rel := relativeRaw e p bin perm positive first q a edgeID portID
    ∀ i : Operands e v, word e rel (pin e v i) = word e trueRaw (pin e v i) := by
  intro v trueRaw rel
  have hoff : trueRaw (.inr ⟨v,none⟩) = 0 := profile_start e p bin perm positive first q a siteID r
  have href (b : Bases e v) : rel (.inr ⟨v,some (some b)⟩) = trueRaw (.inr ⟨v,some (some b)⟩) := by
    cases hr : reference e v b with
    | none => simp [rel,trueRaw,relativeRaw,raw,physicalRaw,hr]
    | some pair =>
      obtain ⟨u,src⟩ := pair
      let z : (G₀).Edge := .inr (.inr ⟨a,u⟩)
      let endSite := incidentSite G₀ z src
      let fine := seedSite e p bin perm positive first q a v
      have hsite : endSite = fine := reference_site e p bin perm positive first q a v b u src hr
      have hn : ∀ z : Incident G₀ endSite, (G₀).src z.val ≠ (G₀).dst z.val :=
        hsite.symm ▸ profile_noLoop e p bin perm positive first q a r
      have hh := singleton_wire G₀ endSite (workAt e p bin perm positive first q) edgeID portID hn (incidentWire G₀ z src)
      have workeq : intrinsicWork e j₀ (q a).val v = workAt e p bin perm positive first q endSite :=
        (work_profile e j₀ (q a).val (profileCounts_total e _ q a) r).trans
          (congrArg (workAt e p bin perm positive first q) hsite).symm
      simp only [rel,trueRaw,raw,physicalRaw,relativeRaw,hr,Option.elim_some]
      change intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src =
        cableBase G₀ id (workAt e p bin perm positive first q) edgeID portID z src
      rw [workeq]
      apply Eq.trans _ hh.symm
      cases src <;> rfl
  rcases r with ⟨⟩ | t <;> intro i <;> rcases i with _ | h | b
  all_goals first | exact hoff.symm | rfl | exact href _

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)

local notation3 (prettyPrint := false) "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net a) v
local notation3 (prettyPrint := false) "cp₀" => Subtype.val (q s) a
local notation3 (prettyPrint := false) "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 (prettyPrint := false) "raw₀" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 (prettyPrint := false) "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- Each genuine intrinsic seed operand is the actual base of the paid-site cable in its finite bank. -/
theorem raw_base (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    raw₀ (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r := by
  obtain ⟨u,side,href,hs⟩ := referenced_start e p bin perm positive first q s a v edgeID portID r
  rw [relative_raw_ref e p bin perm positive first q s edgeID portID tag₀ r u side href,raw_work]
  exact congrArg (work ws cp₀ + ·) hs

/-- The new paid-site rows installed in the attained history are the actual output
of the common public seed-packet encoder, including every private staging and bundle tie. -/
theorem relative_emitted :
    emitted e first raw₀ tag₀ = (state₀).rows :=
  emitted_rows e p bin perm positive first q s a v edgeID portID position raw₀ rfl rfl rfl
    (raw_base e p bin perm positive first q s a v edgeID portID)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBankBirth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankPacket Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedBank InheritedProfile CellSparse Word
open scoped Classical

variable {D m ns ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (old : p.layout.Site → Site)
    (cuts : p.layout.Site → List Inherited.Slice)

local notation3 (prettyPrint := false) "rel(" s ")" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 (prettyPrint := false) "site(" s "," v ")" =>
  roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨s,v⟩)

/-- After rewiring into the common frame, a profile site's birth block still
reads its true virtual singleton-cell input and its actual histogram words. -/
theorem profile_emitted (s : S) (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first (rel(s)) (profileNode e r) =
      emitted e first (InheritedProfile.raw e p bin perm positive first q s siteID edgeID portID) (profileNode e r) := by
  have fields := relative_profile_words e p bin perm positive first q s edgeID portID siteID r
  unfold emitted
  rw [funext fields]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRekey
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

/-- Keys outside the true site's image have no record, including keys in unused rectangle slots. -/
theorem Schema.Block.fresh (h : S.Block x key records) (a : ℕ) (outside : ∀ v, key v ≠ a) :
    S.atSite x a = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  by_cases enabled : x (.inl (r,.inl ())) = true
  · obtain ⟨v,hv⟩ := h.owners r hr enabled
    simp [enabled,hv,outside]
  · simp [enabled]

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals CutCircuit DirectoryCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M m : ℕ} [NeZero D] {K P : Type*} {A : Type} {bits : P → ℕ} (pack : Pack D P bits K)
variable (slot : pack.layout.Edge ↪ Fin M) (bin : pack.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A)

/-- Renaming a bin changes neither the clipped start, the span, nor the selected ordinal. -/
theorem live_prior (sourceName name : A → ℕ) (z : pack.layout.Edge) (b : Band D) (r : CutCircuit.Result) :
    r.read (liveDescriptor pack.layout slot bin perm m sourceName z b) =
    r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name
      (Names.denseSlot pack.layout slot z) b) := by
  have label : denseBin pack.layout slot bin (Names.denseSlot pack.layout slot z) = bin z := by simp [denseBin]
  cases hz : bin z with
  | none =>
    rw [live_frozen _ _ _ _ _ _ z hz b]
    unfold priorDescriptor
    split
    · rfl
    · rename_i a h
      cases h.symm.trans (label.trans hz)
  | some a =>
    rw [live_charged _ _ _ _ _ _ z a hz b]
    unfold priorDescriptor
    split
    · rename_i h
      cases h.symm.trans (label.trans hz)
    · rename_i c h
      obtain rfl := Option.some.inj (h.symm.trans (label.trans hz))
      cases r <;> rfl

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- Bitwise lookup at any legal stable terminal pointer. -/
theorem matched_value (x : σ → Bool) (r : Row old D) (t : S × (Fin D × Bool))
    (h : value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F t).val) :
    value (fun j => (matched e seed F counts).eval x (r,j)) =
      value (fun j => counts.eval x (t.1,none,j)) := by
  let y := counts.withInput.eval x
  have hx : wordValue y (query (S := S) e F r) = (terminalIndex e seed F t).val := by
    simpa [wordValue,query,StatementCircuit.Expr.eval,y,Function.comp_def] using h
  have hv := PackedLookup.lookup_value (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F) y r t hx
  simpa [matched,wordValue,y,table,StatementCircuit.Expr.eval,Function.comp_def] using hv

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C304 e p bin perm positive first q).Site → Fin C) (aux : (G_C304 e p bin perm positive first q).Site → ℕ)

omit [Fintype P] in
/-- The public candidate read by this circuit is the exact sewn hook row, even on an empty band. -/
theorem candidate_hook (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    candidate e (n := n) (oldEdge z.val,i,src) =
      outputRows e p bin perm positive first q oldEdge seed (seedHook e p bin perm a i z src) := by
  let c := (prefixEdge p.layout bin perm m a i z).val
  let u := (partition p.layout bin perm m).includeEdge a c
  have hc := hook_candidate e p bin perm oldEdge seed u
  cases src
  · exact hc.2.symm
  · exact hc.1.symm

omit [Fintype P] in
/-- True terminal and matched count read from the actual physical hook's destination pointer. -/
theorem matched_hook {x : σ → Bool} (rep : Represents (G_C304 e p bin perm positive first q) cell aux
    (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    let t := (i,if src then positive z.val else !(positive z.val))
    let r : Row old D := (oldEdge z.val,i,src)
    value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F (a,t)).val ∧
      value (fun j => (matched e seed F counts).eval x (r,j)) =
        value (fun j => counts.eval x (a,none,j)) := by
  intro t r
  have hh := (hook_fields e p bin perm positive first q (fun _ => 0) a i z src).2.1
  have h := rep.dst (seedHook e p bin perm a i z src)
  rw [hh,← candidate_hook e seed p bin perm positive first q oldEdge] at h
  refine ⟨h,matched_value e seed F counts x r (a,t) h⟩

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two address additions are the only arithmetic which needs headroom beyond the four inputs. -/
theorem words_fit (w : ℕ) (x : Arg → ℕ) (h : ∀ i,x i < 2^w) (hone : 1 < 2^w)
    (hstage : originalScale e*x .matched+x .ordinal < 2^w)
    (hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*x .matched+x .wire < 2^w) :
    ∀ expr ∈ (code e).words,expr.Fits w x := by
  have hs := PoolCircuit.scale_fits w x .matched (originalScale e) (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hstage)
  have hc := PoolCircuit.scale_fits w x .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m))
    (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwire)
  change ∀ expr ∈ ([WidthExpr.const 1,.const 1,.field .span,
    .binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal),.const 0,.const 1,
    .binary .add (PoolCircuit.scaleExpr .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)))
      (.field .wire),.const 0,.const 1] : List (WidthExpr Arg)),expr.Fits w x
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    WidthExpr.Fits,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]
  exact ⟨hone,hone,h _,⟨hs,h _,hstage⟩,Nat.two_pow_pos _,hone,⟨hc,h _,hwire⟩,Nat.two_pow_pos _,hone⟩

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S) {ns ne np : ℕ} (siteID : (G_C305 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C305 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (binName : S → ℕ) (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool)
local notation3 (prettyPrint := false) "G₀" => G_C305 e p bin perm positive first q
local notation3 (prettyPrint := false) "j₀" => blocks p.layout bin perm m a
local notation3 (prettyPrint := false) "work₀" => workAt e p bin perm positive first q
local notation3 (prettyPrint := false) "edge₀" => seedHook e p bin perm a d z src

/-- At the actual live matched cable this word template decodes to the physical
terminal-side hook equality, including its original row ordinal and the true
incident word start. -/
theorem read_record :
    let desc := descriptor p.layout bin perm m binName z (some (d,true))
    let v := (G₀).dst edge₀
    let wire := wireStart G₀ edgeID portID v ⟨edge₀,.inr rfl⟩
    (code e).read (fields j₀ desc.span desc.ordinal wire) =
      terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src := by
  intro desc v wire
  let t := (d,if src then positive z.val else !(positive z.val))
  let node := seedSite e p bin perm positive first q a (.inr (.inl t))
  have hv : v = node := (hook_fields e p bin perm positive first q binName a d z src).2.1
  have off : CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
    (congrArg (fun u => CellAddresses.siteBase G₀ id u siteID work₀ ⟨u,rfl⟩) hv).trans
      (profile_start e p bin perm positive first q a siteID (.inr t))
  have hn : ∀ u : Incident G₀ v, (G₀).src u.val ≠ (G₀).dst u.val :=
    hv.symm ▸ profile_noLoop e p bin perm positive first q a (.inr t)
  have hwire := singleton_wire G₀ v work₀ edgeID portID hn ⟨edge₀,.inr rfl⟩
  let L := terminalLayout j₀ m (q a).val
  have stride := terminalStride j₀ m (q a).val (profileCounts_total e _ q a)
  have base : (L.port (.inr (.inl ()))).base = originalScale e*j₀ := by
    simp only [L,BankLayout.port,stride,originalScale]
    ac_rfl
  have work : work₀ v = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ := by
    rw [hv]
    change BankCharges.volume e j₀ (q a).val (.inr (.inl t)) = _
    simp only [BankCharges.volume,stride]
    ac_rfl
  simp only [code,RecordCode.read,PortCode.read,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,fields]
  change _ = Record.equal 1 desc.span
    (desc.terminalPort ⟨CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩+(L.port (.inr (.inl ()))).base,0,1⟩)
    ⟨CellAddresses.wireBase G₀ id v edgeID portID work₀ ⟨v,rfl⟩ ⟨edge₀,.inr rfl⟩,0,1⟩
  rw [off,zero_add,base,hwire,work]
  simp [CutDescriptor.terminalPort,CutDescriptor.slice,wire]

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeSections
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 (prettyPrint := false) "tapes₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Every site in the genuine sewn branch has exactly these four chronological
blocks. Old choices, paid-box rows and the separate clipped terminal checks
retain their physical order. -/
theorem round_rows (v : SiteShape e p A) :
    carriedRows e p old v ++ (layerRows e p old cuts v ++
      (birthRows e p bin perm positive first q edgeID portID v ++
        terminalRows e p bin perm positive first q binName siteID edgeID portID v)) = (tapes₀ v).rows := by
  rcases v with v | ⟨a,⟨⟩ | t | ⟨b,v⟩⟩
  · simp [carriedRows,layerRows,birthRows,terminalRows,roundSites,Site.retain_rows]
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inl ())
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,originSite,Site.rows,profileNode] using he
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inr t)
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,terminalSite,Site.rows,profileNode] using
      congrArg (· ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t) he
  · simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites] using
      PaidSite.relative_emitted e p bin perm positive first q a b v edgeID portID position

section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- The owner keys of the public frame can be any common injection of the real sites.
Physical operand addresses still use the actual cable and site ordinals. -/
theorem node_image_key (key : SiteShape e p A ↪ ℕ) (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) key (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) key (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) key (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) key
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) key tapes₀ := by
  have z := appendFrame_section S₂ S₃ f₂ f₃ x key _ _ h₂ h₃
  have y := appendFrame_section S₁ (S₂.append S₃) f₁ (appendFrame f₂ f₃) x key _ _ h₁ z
  have whole := appendFrame_section S₀ (S₁.append (S₂.append S₃)) f₀ (appendFrame f₁ (appendFrame f₂ f₃)) x key _ _ h₀ y
  exact Schema.Section.image _ whole tapes₀ (round_rows e p bin perm positive first q binName position siteID edgeID portID old cuts)

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 (prettyPrint := false) "rows" => Layer.Row old D np

variable [NeZero D]

omit [Fintype σ] [NeZero D] in
/-- A new seed-bank site has no inherited interval records in the successor tape. -/
theorem freshSeed {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds) (a : A) (u : TemplateSite e)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List (List (Kind × ℕ)))
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val) records) :
    (schema old D np w).atSite x (newF.sites (siteRows e p siteID seed (.inr ⟨a,u⟩))).val = [] := by
  apply h.fresh
  intro v eqn
  have same : siteRows e p siteID seed (.inl v) = siteRows e p siteID seed (.inr ⟨a,u⟩) :=
    newF.sites.injective (Fin.ext eqn)
  cases (siteRows e p siteID seed).injective same

omit [Fintype σ] [NeZero D] in
/-- A layer block gives a whole-successor section, retaining the actual old row lists and
contributing the empty list at every newly inserted site. This section appends directly to
the prior chronological tape and to the new seed sections. -/
theorem successor_section {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List CellSparse.Record)
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val)
      (fun v => (records v).map marked)) :
    (schema old D np w).Section x ((siteRows e p siteID seed).trans (newF.sites.trans Fin.valEmbedding))
      (Sum.elim records (fun _ => [])) := by
  constructor
  · intro r hr live
    obtain ⟨v,hv⟩ := h.owners r hr live
    exact ⟨.inl v,hv⟩
  · rintro (v|⟨a,u⟩)
    · exact h.atSite v
    · exact freshSeed e newF p siteID seed a u x _ h

end Packing.Inherited.FrozenTape.LayerRows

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

-- OAI.Computability.BorderVNP.PackedInheritedHookPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

private theorem ordinal_le_bin {D m : ℕ} [NeZero D] {P : Type*} {A : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (a : A)
    (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    (descriptor N bin perm m names z b).ordinal ≤ count N bin a := by
  let T := {z : N.Edge // bin z = some a}
  let w (u : T) := N.width u.val
  have total : count N bin a = ∑ u : T, w u := by
    simp only [SeedIntervals.count,BinBits,Fintype.card_sigma,Fintype.card_fin]
    rfl
  have one : (∑ u : T,if u = z then w z else 0) = w z := by
    simpa only [Finset.mem_univ,ite_true] using Finset.sum_ite_eq' (Finset.univ : Finset T) z (fun _ => w z)
  have he : cableOffset N bin a z.val + N.width z.val ≤ count N bin a := by
    rw [total]
    change (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0) + w z ≤ _
    apply (congrArg (fun x => (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0)+x) one.symm).le.trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases h : u = z
    · subst u
      simp
    · by_cases hl : cableName N u.val < cableName N z.val <;> simp [h,hl]
  let d := descriptor N bin perm m names z b
  have hl : d.localStart ≤ N.width z.val := Nat.min_le_left _ _
  change d.start + d.localStart - d.lo ≤ _
  exact (Nat.sub_le _ _).trans ((Nat.add_le_add_left hl d.start).trans he)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- The native program carries the successor's live enable verbatim, including empty live intervals. -/
theorem native_enabled (x : σ → Bool) (r : Row old D) :
    (native e seed F counts cut occupied).eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) :=
  ((exists_frame e seed F counts cut occupied).choose_spec.2 x r).1

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C324 e p bin perm positive first q).Site → Fin C) (aux : (G_C324 e p bin perm positive first q).Site → ℕ)
local notation3 (prettyPrint := false) "G₀" => G_C324 e p bin perm positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G_C324 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G_C324 e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)
local notation3 (prettyPrint := false) "r₀" => ((oldEdge z.val,i,src) : Row old D)
local notation3 (prettyPrint := false) "j₀" => blocks p.layout bin perm m a
local notation3 (prettyPrint := false) "desc₀" => descriptor p.layout bin perm m names z (some (i,true))
local notation3 (prettyPrint := false) "u₀" => seedHook e p bin perm a i z src
local notation3 (prettyPrint := false) "v₀" => (G₀).dst u₀
local notation3 (prettyPrint := false) "wire₀" => wireStart G₀ eID portID v₀ ⟨u₀,.inr rfl⟩
variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

include rep room hcount hcut in
/-- The four source words of the native program are exactly the matched count, physical
span and ordinal, and destination incidence word start. -/
theorem operands_live (arg : Arg) :
    value (fun j => (operands e seed F counts cut).eval x (r₀,arg,j)) = fields j₀ (desc₀).span (desc₀).ordinal wire₀ arg := by
  cases arg with
  | matched =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inl]
    exact (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a i z src).2.trans hcount
  | span =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .span
  | ordinal =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .ordinal
  | wire =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr]
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact Views.dest_value F G₀ cell aux sID eID portID rep room u₀

include rep room hcount hcut in
/-- Every occupied terminal hook candidate emits the native site address and exact
nine-word equality payload on the immutable branch, for both orientations. -/
theorem native_live (hone : 1 < 2^w)
    (fit : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ +
      incoming G₀ v₀ + count p.layout bin (perm i a) < 2^w) :
    value (fun j => (native e seed F counts cut occupied).eval x (r₀,.inr (.inl j))) =
      (F.sites (sID v₀)).val ∧
    ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r₀,.inr (.inr (j,k)))) =
      (Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
        sID eID portID names i z src))[j.val]?.getD 0 := by
  obtain ⟨_,hp,hw⟩ := (exists_frame e seed F counts cut occupied).choose_spec.2 x r₀
  constructor
  · apply (congrArg value (funext hp)).trans
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact rep.dst u₀
  · intro j
    let input := fun arg => value (fun l => (operands e seed F counts cut).eval x (r₀,arg,l))
    let data := fields j₀ (desc₀).span (desc₀).ordinal wire₀
    have hd : input = data := funext (operands_live e seed F counts cut p bin perm positive first q
      oldSite oldEdge portID cell aux rep room names a i z src hcount hcut)
    have hdata (arg : Arg) : data arg < 2^w := (congrFun hd arg).symm.trans_lt (value_lt _)
    let cap := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀
    have hs : originalScale e*j₀ ≤ cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).isLt.le)
    have ho := ordinal_le_bin (m := m) p.layout bin perm names (perm i a) z (some (i,true))
    have hv : wire₀ ≤ incoming G₀ v₀ := (Nat.le_add_right _ _).trans (wireEnd_le G₀ eID portID _ _)
    have hstage : originalScale e * data .matched + data .ordinal < 2^w :=
      ((Nat.add_le_add hs ho).trans (Nat.add_le_add_right (Nat.le_add_right cap _) _)).trans_lt fit
    have hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*data .matched + data .wire < 2^w :=
      ((Nat.add_le_add_left hv cap).trans (Nat.le_add_right _ _)).trans_lt fit
    have hw' := hw j
    change (wordExpr e j).Fits w input → _ at hw'
    have safe : (wordExpr e j).Fits w data :=
      words_fit e w data hdata hone hstage hwire _ (List.getElem_mem (j.isLt.trans_eq (code_length e).symm))
    have hout := hw' (hd.symm ▸ safe)
    change value _ = (Packet.record ((code e).read input))[j.val]?.getD 0 at hout
    rw [hd,show (code e).read data = _ from read_record e p bin perm positive first q a sID eID portID names i z src] at hout
    exact hout

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerSaved
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing Shortening DirectoryCircuit CellAddressCircuit ParseBatchSort
open scoped Classical

variable {D s n np C d k w : ℕ} {P : Type*} {bits : P → ℕ} {R σ : Type*} [Fintype σ]
variable (p : Pack D P bits R) (F : Fields s n np C d k w σ)
variable (sites : p.layout.Site ↪ Fin s) (slot : p.layout.Edge ↪ Fin n) (ports : P ↪ Fin np)

omit [Fintype σ] in
/-- Stable sorting of the real cables preserves the endpoint table, all external ports,
and the zero-width conditions for holes in both physical row rectangles. -/
theorem EndpointData.dense {x : σ → Bool} (h : EndpointData p.layout F sites slot ports x) :
    EndpointData (densePack p slot).layout F sites (CutCircuit.denseRows p.layout slot) ports x := by
  have name (z) : CutCircuit.denseRows p.layout slot (Names.denseSlot p.layout slot z) = slot z := by
    simp [CutCircuit.denseRows]
  constructor
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.src (Names.denseSlot p.layout slot z) = p.layout.src z :=
      Names.src_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inl r)))) (name z)).trans
      ((h.src z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.dst (Names.denseSlot p.layout slot z) = p.layout.dst z :=
      Names.dst_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inr r)))) (name z)).trans
      ((h.dst z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · exact h.attach
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    exact (congrArg (fun r => value (x ∘ F.edgeWidth r)) (name z)).trans
      ((h.edge z).trans (dense_width p.layout slot z).symm)
  · exact h.port
  · intro i absent
    apply h.edgeHole i
    rintro ⟨z,rfl⟩
    exact absent ⟨Names.denseSlot p.layout slot z,name z⟩
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening DirectoryCircuit Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) {σ : Type*} [Fintype σ]
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A]
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
local notation3 (prettyPrint := false) "dense" => densePack p slot
local notation3 (prettyPrint := false) "labels" => CutCircuit.denseBin p.layout slot bin
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows p.layout slot
local notation3 (prettyPrint := false) "orient" => positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 (prettyPrint := false) "G" => (output e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q).layout
local notation3 (prettyPrint := false) "nextID" => outputRows e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q (CutCircuit.denseRows p.layout slot) seed
local notation3 (prettyPrint := false) "nextSite" => siteRows e (densePack p slot) siteID seed
variable (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ)
local notation3 (prettyPrint := false) "hist" => nextPrior e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q prior
local notation3 (prettyPrint := false) "pay" => nextPayload e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q payload

/-- The shared physical cut pass and the genuine successor tile cap supply all operands and
field-size bounds of the frozen layer on the dense save. No additional cut or address
values need to be provided at the time the nine-word emitter is chosen. -/
theorem saved_inputs (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
    (hc : InheritedHook.ComputesCuts (m := m) pop code perm cut) (name : A → ℕ) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot code x)
    (htotal : ∀ a, count p.layout bin a < 2^w) (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (current : Views.EndpointData G newF nextSite nextID portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (mask : ∀ i, x (successor i) = true ↔ i ∈ Set.range nextID)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (hwcap : ∀ v, (states v).work ≤ payload v)
    {T : Type*} (tile : (G).Site → T)
    (cap : ∀ t, localRecords G true hist pay (fun v => tile v = t) < 2^w) :
    Layer.RealInputs e oldF newF cut work extent successor dense labels perm name orient first q
      siteID oldID portID seed states prior payload x := by
  have hd (v : p.layout.Site) : (states v).incoming = incoming (dense).layout v :=
    (hin v).trans (dense_incoming p.layout slot v).symm
  refine ⟨previous.dense _ _ _ _ _,current,?_,?_,hw,he,?_,mask,hd,hwcap,?_⟩
  · intro v
    have h := (retained_extent_le e dense labels perm orient first q v (states v) prior payload (hd v)
      (hwcap v) (fun u => tile u = tile (.inl v)) rfl).trans_lt (cap (tile (.inl v)))
    change max 1 ((states v).work + (states v).incoming + _) < _ at h
    exact (hd v).symm.le.trans_lt (by omega)
  · intro v
    exact (Nat.le_add_left _ _).trans_lt ((payload_incoming_le G hist pay v
      (fun u => tile u = tile v) rfl).trans_lt (cap (tile v)))
  · intro a b r
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hr := (hc p.layout bin slot x hpop htotal hwidth z b r).trans
      (Layer.live_prior (m := m) p slot bin perm (fun a => (code a).val) name z b r)
    have row : oldID (Names.denseSlot p.layout slot z) = slot z := by simp [CutCircuit.denseRows]
    exact (congrArg (fun i => value fun j => cut.eval x ((i,b),r,j)) row).trans hr
  · intro v
    exact ⟨fun u => tile u = tile (.inl v),rfl,cap (tile (.inl v))⟩

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C326 e p bin perm positive first q).Site → Fin C) (aux : (G_C326 e p bin perm positive first q).Site → ℕ)

local notation3 (prettyPrint := false) "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 (prettyPrint := false) "prog" => native e seed F counts cut occupied
variable {x : σ → Bool} (rep : Represents (G_C326 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)

private theorem source_of_side (src positive side : Bool)
    (h : (if src then positive else !positive) = side) : src = decide (positive = side) := by
  cases src <;> cases positive <;> cases side <;> simp_all

include rep in
omit [Fintype P] in
/-- The enable and destination columns are an exact membership test for the actual
hook rows of each terminal, even when both ends of an old self-loop are live. -/
theorem terminal_rows (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (r : Row old D) :
    ((prog).eval x (r,.inl ()) = true ∧ value (fun k => (prog).eval x (r,.inr (.inl k))) =
        (terminalIndex e seed F (a,t)).val) ↔
      ∃ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
        r = (oldEdge z.val,t.1,decide (positive z.val = t.2)) := by
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  have hp : value (fun k => (prog).eval x (r,.inr (.inl k))) = value (x ∘ F.ptr (.inl (.inr (candidate e r)))) :=
    congrArg value (funext ho.2.1)
  rw [native_enabled,mask,hp]
  constructor
  · rintro ⟨hr,hd⟩
    have hm := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
      r.1 (some (r.2.1,true))).mp hr
    obtain ⟨z,hz,hsel⟩ := hm
    have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
    have charged := ((selected_iff (m := m) p bin perm z (some (r.2.1,true))).mp (hsel.mpr hk)).1
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp charged
    let a' := (perm r.2.1).symm s
    have hbin : bin z = some (perm r.2.1 a') := by rw [Equiv.apply_symm_apply]; exact hs
    let z' : {u : p.layout.Edge // bin u = some (perm r.2.1 a')} := ⟨z,hbin⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a' r.2.1 z' r.2.2).1
    have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
    rw [hrow] at hh
    have he := (terminalIndex e seed F).injective (Fin.ext (hh.symm.trans hd))
    obtain ha : a' = a := congrArg Prod.fst he
    have ht : (r.2.1,if r.2.2 then positive z else !(positive z)) = t := congrArg Prod.snd he
    have hdir := congrArg (fun y : Fin D × Bool => y.1) ht
    have hside := congrArg (fun y : Fin D × Bool => y.2) ht
    have hsrc : r.2.2 = decide (positive z = t.2) := source_of_side _ _ _ hside
    exact ⟨⟨z,by rw [← ha,← hdir]; exact hbin⟩,Prod.ext hz.symm (Prod.ext hdir hsrc)⟩
  · rintro ⟨z,rfl⟩
    let src := decide (positive z.val = t.2)
    refine ⟨⟨seedHook e p bin perm a t.1 z src,(candidate_hook e seed p bin perm positive first q oldEdge a t.1 z src).symm⟩,?_⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a t.1 z src).1
    have hs : (if src then positive z.val else !(positive z.val)) = t.2 := by
      cases hz : positive z.val <;> cases ht : t.2 <;> simp [src,hz,ht]
    rw [hs] at hh
    exact hh

omit [NeZero D] [Fintype P] [Field K] [Fintype S] in
/-- In the actually saved pack, the terminal's enumeration is strictly increasing
in the original public row number, including sparse old layouts. -/
theorem eligible_sparse_order (a : S) (i : Fin D) :
    (eligible (densePack p oldEdge) (CutCircuit.denseBin p.layout oldEdge bin) perm a i).Pairwise
      (fun u v => CutCircuit.denseRows p.layout oldEdge u.val < CutCircuit.denseRows p.layout oldEdge v.val) := by
  let p' := densePack p oldEdge
  let T := {z : p'.layout.Edge // CutCircuit.denseBin p.layout oldEdge bin z = some (perm i a)}
  have hs := eligible_increasing p' (CutCircuit.denseBin p.layout oldEdge bin) perm a i
  refine hs.imp ?_
  intro u v huv
  have h := (Names.denseName_lt p.layout oldEdge ((Names.denseSlot p.layout oldEdge).symm u.val)
    ((Names.denseSlot p.layout oldEdge).symm v.val)).mp
  apply h
  rw [(Names.denseSlot p.layout oldEdge).apply_symm_apply u.val,(Names.denseSlot p.layout oldEdge).apply_symm_apply v.val]
  exact huv

end Packing.InheritedHook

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

end Stage

namespace Program

variable {b : ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open InheritedHook
open scoped Classical

variable {old D : ℕ}

theorem mem_rows (r : Row old D) : r ∈ rows old D :=
  List.mem_map.mpr ⟨orderKey r,by simp,rfl⟩

private theorem sorted_rows : (rows old D).Pairwise (fun u v => orderKey u < orderKey v) := by
  rw [rows,List.pairwise_map]
  exact (Finset.univ : Finset (Key old D)).sortedLT_sort.pairwise

/-- A terminal mask selects exactly its eligible sorted cable list from the
static rectangle. Width zero and unused old cable slots require no exceptions. -/
theorem filtered {Z : Type*} (cables : List Z) (slot : Z ↪ Fin old) (d : Fin D) (src : Z → Bool)
    (p : Row old D → Bool) (hp : ∀ r, p r = true ↔ ∃ z ∈ cables, r = (slot z,d,src z))
    (hs : cables.Pairwise (fun u v => slot u < slot v)) :
    (rows old D).filter p = cables.map fun z => (slot z,d,src z) := by
  let f (z : Z) : Row old D := (slot z,d,src z)
  have hright : (cables.map f).Pairwise (fun u v => orderKey u < orderKey v) := by
    rw [List.pairwise_map]
    exact hs.imp (fun huv => Prod.Lex.toLex_lt_toLex.mpr (Or.inl huv))
  have hleft := (sorted_rows (old := old) (D := D)).sublist (List.filter_sublist (p := p))
  have hperm : ((rows old D).filter p).Perm (cables.map f) := by
    have hl := hleft.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    have hr := hright.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    apply (List.perm_ext_iff_of_nodup hl hr).mpr
    intro r
    simp only [List.mem_filter,mem_rows,true_and,hp,List.mem_map]
    exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩,fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ huv hvu => False.elim (lt_asymm huv hvu)) hleft hright hperm

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookSavedBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense_C340 p slot) (which_C340 p slot bin) perm)

variable (oldSite : (dense_C340 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C340 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C340 perm e p slot bin positive first q).Site → ℕ)

local notation3 (prettyPrint := false) "p₀" => dense_C340 p slot
local notation3 (prettyPrint := false) "b₀" => which_C340 p slot bin
local notation3 (prettyPrint := false) "old₀" => priorID_C340 p slot

omit [Fintype S] [Field K] [Fintype P] in
/-- All three actual cut words for every charged saved cable come from the one
public population, pool, and clipping frame on the prior sparse records. -/
theorem saved_cut (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z) (a : S)
    (z : {u : (p₀).layout.Edge // b₀ u = some a}) (b : Band D) (col : CutCircuit.Result) :
    value (fun k => cut.eval x ((old₀ z.val,b),col,k)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z b) := by
  let u := (Names.denseSlot p.layout slot).symm z.val
  have hu : bin u = some a := z.property
  have hr := CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val) u a hu b
  let z' : {z : (p₀).layout.Edge // b₀ z = some a} := ⟨(Names.denseSlot p.layout slot) u,by
    change bin ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) u)) = _
    rw [Equiv.symm_apply_apply]; exact hu⟩
  have hz : z' = z := Subtype.ext ((Names.denseSlot p.layout slot).apply_symm_apply z.val)
  have h : CutCircuit.liveDescriptor p.layout slot bin perm m (fun a => (binCode a).val) u b =
      descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' b := hr
  rw [hz] at h
  exact (hc p.layout bin slot x hpop htotal hwidth u b col).trans (congrArg col.read h)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile InheritedHook BankSite BankJoint BankPacket CellSparse
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical FrozenTape
open scoped Classical

variable {D old w d : ℕ}

variable {σ : Type*} [Fintype σ] (f : Frame σ (Row old D × Column d w))

/-- The freeze operation retains the actual native enable and every bit of its owner key. -/
theorem asTape_owner (x : σ → Bool) (r : Row old D) :
    (asTape f).eval x (.inl (r,.inl ())) = f.eval x (r,.inl ()) ∧
      owner ((asTape f).eval x) r = value (fun j => f.eval x (r,.inr (.inl j))) := by
  simp only [asTape,FrozenTape.owner,Frame.select_eval,and_self]

/-- The physical nine words of a live native equality decode into exactly the marked record. -/
theorem read_equal (x : σ → Bool) (r : Row old D) (n span : ℕ) (p q : Port)
    (hr : ∀ j : Fin 9,value (fun k => f.eval x (r,.inr (.inr (j,k)))) =
      (Packet.record (.equal n span p q))[j.val]?.getD 0) :
    (schema old D w).read ((asTape f).eval x) r = marked (.equal n span p q) := by
  have he : (schema old D w).read ((asTape f).eval x) r =
      List.ofFn (fun j : Fin 9 => (tags[j.val],value (fun k => f.eval x (r,.inr (.inr (j,k)))))) := by
    simp only [FrozenTape.Schema.read,schema,asTape,Frame.select_eval]
    rfl
  apply he.trans
  exact (congrArg (fun g : Fin 9 → ℕ => List.ofFn fun j : Fin 9 => (tags[j.val],g j)) (funext hr)).trans rfl

private theorem collect {T U : Type*} (l : List T) (p : T → Prop) [DecidablePred p] (g : T → U) :
    (l.filterMap fun r => if p r then some (g r) else none) = (l.filter fun r => decide (p r)).map g := by
  induction l with
  | nil => rfl
  | cons r l ih => by_cases h : p r <;> simp [h,ih]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n sites np C h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C341 e p bin perm positive first q).Site → Fin C) (aux : (G_C341 e p bin perm positive first q).Site → ℕ)
local notation3 (prettyPrint := false) "G₀" => G_C341 e p bin perm positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 (prettyPrint := false) "prog" => native e seed F counts cut occupied
local notation3 (prettyPrint := false) "tape" => asTape prog
variable {x : σ → Bool} (rep : Represents (G_C341 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range (outputRows e p bin perm positive first q oldEdge seed))

include rep mask in
omit [Fintype P] in
/-- Every enabled frozen hook belongs to an attained terminal site and therefore
has a true stable owner for all later rekeying steps. -/
theorem attained (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ (a : S) (t : Fin D × Bool), owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val := by
  rw [(asTape_owner prog x r).1] at active
  rw [native_enabled,mask] at active
  obtain ⟨z,hz,hsel⟩ := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
    r.1 (some (r.2.1,true))).mp active
  have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (((selected_iff (m := m) p bin perm z
    (some (r.2.1,true))).mp (hsel.mpr hk)).1)
  let a := (perm r.2.1).symm s
  have hbin : bin z = some (perm r.2.1 a) := by rw [Equiv.apply_symm_apply]; exact hs
  let z' : {z : p.layout.Edge // bin z = some (perm r.2.1 a)} := ⟨z,hbin⟩
  let t := (r.2.1,if r.2.2 then positive z else !(positive z))
  have h := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a r.2.1 z' r.2.2).1
  have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
  rw [hrow] at h
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  exact ⟨a,t,(asTape_owner prog x r).2.trans ((congrArg value (funext ho.2.1)).trans h)⟩

include rep mask in
omit [Fintype P] in
/-- A stable owner outside the actual terminal rectangle collects no hook records. -/
theorem outside (key : ℕ) (hk : ∀ a t,(terminalIndex e seed F (a,t)).val ≠ key) :
    (schema old D w).atSite ((tape).eval x) key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r _
  by_cases active : (tape).eval x (.inl (r,.inl ())) = true
  · obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask r active
    simp [active,he,hk]
  · simp [active]

include rep mask in
omit [Fintype P] in
/-- Each enabled owner word names a genuine site of the physical successor. -/
theorem owners (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ v : (G₀).Site, owner ((tape).eval x) r = (F.sites (sID v)).val := by
  obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
    rep mask r active
  exact ⟨seedSite e p bin perm positive first q a (.inr (.inl t)),he⟩

include rep mask in
omit [Fintype P] in
/-- An old site, an inserted origin, or a paid site has an empty hook tape. -/
theorem at_other (v : (G₀).Site) (hv : ∀ a t,v ≠ seedSite e p bin perm positive first q a (.inr (.inl t))) :
    (schema old D w).atSite ((tape).eval x) (F.sites (sID v)).val = [] := by
  apply outside e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep mask
  intro a t h
  apply hv a t
  exact (sID).injective (F.sites.injective (Fin.ext h.symm))

include rep mask in
/-- Extracting an attained terminal by its true stable owner recovers its complete
marked hook block. The sparse-order premise holds on every saved dense layout by
`InheritedHook.eligible_sparse_order`. -/
theorem at_terminal (room : ∀ v,incoming G₀ v < 2^w) (names : S → ℕ) (a : S) (t : Fin D × Bool)
    (order : (eligible p bin perm a t.1).Pairwise (fun u v => oldEdge u.val < oldEdge v.val))
    (hone : 1 < 2^w) (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((tape).eval x) (terminalIndex e seed F (a,t)).val =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map marked := by
  let Z := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let atSlot : Z ↪ Fin old := (Function.Embedding.subtype _).trans oldEdge
  let src (z : Z) := decide (positive z.val = t.2)
  let test (r : Row old D) := (tape).eval x (.inl (r,.inl ())) = true ∧
    owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val
  let read := (schema old D w).read ((tape).eval x)
  have hp (r : Row old D) : decide (test r) = true ↔ ∃ z ∈ eligible p bin perm a t.1, r = (atSlot z,t.1,src z) := by
    rw [decide_eq_true_eq]
    have hh := terminal_rows e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask a t r
    unfold test
    rw [(asTape_owner prog x r).1,(asTape_owner prog x r).2]
    apply hh.trans
    exact ⟨fun ⟨z,hz⟩ => ⟨z,by simp [eligible],hz⟩,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  have hf := filtered (eligible p bin perm a t.1) atSlot t.1 src (fun r => decide (test r)) hp order
  change ((rows old D).filterMap (fun r => if test r then some (read r) else none)) = _
  refine (collect (rows old D) test read).trans ((congrArg (List.map read) hf).trans ?_)
  unfold InheritedProfile.hookRows
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  have hr := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep room
    names a t.1 z (src z) hcount (hcut z) hone (fit z)).2
  exact read_equal prog x (atSlot z,t.1,src z) _ _ _ _ hr

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookSaved
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense_C351 p slot) (which_C351 p slot bin) perm)

variable (oldSite : (dense_C351 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C351 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C351 perm e p slot bin positive first q).Site → ℕ)

local notation3 (prettyPrint := false) "p₀" => dense_C351 p slot
local notation3 (prettyPrint := false) "b₀" => which_C351 p slot bin
local notation3 (prettyPrint := false) "old₀" => priorID_C351 p slot
local notation3 (prettyPrint := false) "or₀" => orient_C351 p slot positive
local notation3 (prettyPrint := false) "G₀" => G_C351 perm e p slot bin positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p₀ oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- On every actually represented old saved pack, the source order is the real
sparse cable order and the cut operands are supplied by the shared live cut pass.
The immutable hook schema recovers the complete tagged terminal block. -/
theorem saved_at_terminal (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (mask : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((asTape (native e seed F counts cut occupied)).eval x)
      (F.sites (sID (seedSite e p₀ b₀ perm or₀ first q a (.inr (.inl t))))).val =
      (InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).map marked :=
  at_terminal e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep mask room
    (fun a => (binCode a).val) a t (eligible_sparse_order p bin perm slot a t.1) hone hcount
    (fun z col => saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense_C352 p slot) (which_C352 p slot bin) perm)

variable (oldSite : (dense_C352 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C352 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C352 perm e p slot bin positive first q).Site → ℕ)

local notation3 (prettyPrint := false) "p₀" => dense_C352 p slot
local notation3 (prettyPrint := false) "b₀" => which_C352 p slot bin
local notation3 (prettyPrint := false) "old₀" => priorID_C352 p slot
local notation3 (prettyPrint := false) "or₀" => orient_C352 p slot positive
local notation3 (prettyPrint := false) "G₀" => G_C352 perm e p slot bin positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p₀ oldSite seed

omit [NeZero D] in
/-- The one public numerical bound supplies both emitter fits and unit-tag room. -/
theorem sourceRoom_fits (M B : ℕ) (hf : sourceRoom e first M B < 2^w) :
    BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1) < 2^w ∧
      BankCharges.bound e*M+M+B < 2^w ∧ 1 < 2^w := by
  have hpos : 0 < BankJoint.addressCoefficient e first := by unfold BankJoint.addressCoefficient; omega
  have hle := Nat.le_mul_of_pos_left (BankCharges.bound e*M+M+1) hpos
  unfold sourceRoom at hf
  omega

/-- The native frozen hook program defines a physical section of the whole successor
under its actual named site embedding. -/
theorem successor_section (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (data : SourceData pop binCode perm e seed F counts occupied p slot bin positive first q oldSite portID cell aux
      x prior payload M B) :
    (schema old D w).Section ((asTape (native e seed F counts cut occupied)).eval x)
      ((sID).trans (F.sites.trans Fin.valEmbedding))
      (records binCode perm e seed p slot bin positive first q oldSite portID) := by
  obtain ⟨_,room,hone⟩ := sourceRoom_fits e first M B data.room
  have hin (v : (G₀).Site) : incoming G₀ v < 2^w := by
    have h := incoming_le_cap e p₀ b₀ perm or₀ first q cell prior payload M data.capacity v
    exact h.trans_lt (by omega)
  constructor
  · intro r _ active
    exact owners e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
      data.geometry data.enabled r active
  · intro v
    change SiteShape e p₀ S at v
    rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
    · exact at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inl oldV) (by intro _ _ h; cases h)
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inl ()⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases he
    · apply saved_at_terminal pop binCode perm cut e seed F counts occupied p slot bin positive first q oldSite portID cell aux
        hc x data.population (fun b => (data.bins b).trans_lt (by omega)) data.widths data.geometry hin data.enabled
        a t hone (data.histogram a none)
      intro z
      let src := decide (or₀ z.val = t.2)
      let side := if src then or₀ z.val else !(or₀ z.val)
      have hd := (hook_fields e p₀ b₀ perm or₀ first q (fun a => (binCode a).val) a t.1 z src).2.1
      have hi := seed_slab_le e p₀ b₀ perm or₀ first q cell prior payload M data.capacity a (.inr (.inl (t.1,side)))
      have hc' : count (p₀).layout b₀ (perm t.1 a) ≤ B :=
        (CutCircuit.dense_count p.layout slot bin (perm t.1 a)).le.trans (data.bins _)
      rw [hd]
      exact (Nat.add_le_add hi hc').trans_lt room
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases Sum.inr.inj he

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

local notation3 (prettyPrint := false) "lf" => layer e oldF newF cut work extent occupied ports successor
local notation3 (prettyPrint := false) "bf" => birth e first hm seed newF counts
local notation3 (prettyPrint := false) "hf" => hook e seed newF cut counts successor

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 (prettyPrint := false) "p₀" => packed p slot
local notation3 (prettyPrint := false) "bin₀" => labels p slot bin
local notation3 (prettyPrint := false) "or₀" => orient p slot positive
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows p.layout slot
local notation3 (prettyPrint := false) "sID" => siteRows e p₀ siteID seed
local notation3 (prettyPrint := false) "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed
local notation3 (prettyPrint := false) "name₀" => (fun a => (code a).val)
local notation3 (prettyPrint := false) "key" => (sID).trans (newF.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

include cuts in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact ordered tape installed by this frame at every physical site of the selected
successor. The three fresh sections follow from true geometry, old populations, accepted
counts and measured cell loads. -/
theorem image (x : σ → Bool) (M U : ℕ)
    (h : HookTape.SourceData pop code perm e seed newF counts successor p slot bin positive first q siteID portID cell aux
      x prior payload M U)
    (hc : S.Section (carried.eval x) key (carriedRows e p₀ states))
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (payloads : ∀ v, (states v).work ≤ payload v)
    (tileCap : ∀ t, localRecords (G e first perm p slot bin positive q) true
      (nextPrior e p₀ bin₀ perm or₀ first q prior) (nextPayload e p₀ bin₀ perm or₀ first q payload)
      (fun v => cell v = t) < 2^w)
    (used : ∀ i,x (occupied i) = true ↔ i ∈ Set.range oldID) (hp : ∀ i,ports i = true ↔ i ∈ Set.range portID)
    (name : A → ℕ := name₀) :
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).eval x) key
      (roundSites e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name)) := by
  have hU : U < 2^w := (Nat.le_add_left _ _).trans_lt h.room
  have hr := LayerRows.saved_inputs e oldF newF cut work extent successor p slot bin perm positive first q siteID portID
    seed states prior payload pop code cuts name x h.population (fun a => (h.bins a).trans_lt hU) h.widths previous
    (Views.EndpointData.of_rep _ _ _ _ _ h.geometry) hw he h.enabled hin payloads cell tileCap
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.2
    p₀ bin₀ perm name or₀ first q siteID oldID portID seed states prior payload x hr used hp
  have layerOk := LayerRows.successor_section e newF p₀ siteID seed ((lf).eval x)
    (fun v => ((pieces name) v).map (Slice.record (states v))) (by simpa only [layer,List.map_map,Function.comp_def] using hl)
  have birthOk := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.2
    p₀ bin₀ perm or₀ q siteID oldID portID cell aux x h.geometry h.histogram prior payload M h.capacity
    (HookTape.sourceRoom_fits e first M U h.room).1
  have hookOk := HookTape.successor_section pop code perm cut e seed newF counts successor p slot bin positive first q
    siteID portID cell aux cuts x prior payload M U h
  have records : HookTape.records code perm e seed p slot bin positive first q siteID portID =
      terminalRows e p₀ bin₀ perm or₀ first q name sID eID portID := by
    funext v
    change SiteShape e p₀ A at v
    rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩ <;> rfl
  rw [records] at hookOk
  exact node_image_key e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name) S
    (LayerRows.schema old D np w) (Birth.schema e first A w) (HookTape.schema old D w)
    carried lf bf hf key x hc layerOk birthOk hookOk

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenVirtualSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D s ne np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s ne np C d k w σ) (literal : Bool → σ)

variable {P : Type*} {bits : P → ℕ} (N : Network D P bits) (siteID : N.Site ↪ Fin s)
  (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype σ] in
/-- A real represented endpoint directory supplies all the virtual-cell fields in the
same Boolean assignment, even for unoccupied sparse site, wire, and exterior slots. -/
theorem literal_represents (x : σ → Bool) (hl : ∀ b,x (literal b) = b)
    (h : EndpointData N F siteID edgeID portID x) :
    Represents N siteID (fun _ => 0) siteID edgeID portID (literalFields F literal) x := by
  constructor
  · intro v
    simpa only [literalFields,Function.comp_def,hl] using value_encode (F.sites (siteID v))
  · exact h.src
  · exact h.dst
  · exact h.attach
  · exact h.edge
  · intro _; simpa only [literalFields,Function.comp_def,hl] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · exact h.port
  · exact h.edgeHole
  · intro _ _; simpa only [literalFields,Function.comp_def,hl] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit InheritedBank
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical

open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {ns : ℕ} (siteID : N.Site ↪ Fin ns)

/-- Increasing the per-site program metadata only increases the total expanded
records on any tested physical region. -/
private theorem fields_mono (prior payload prior' payload' : N.Site → ℕ)
    (hp : ∀ v, prior v ≤ prior' v) (hw : ∀ v, payload v ≤ payload' v) (test : N.Site → Prop) :
    localRecords N true prior payload test ≤ localRecords N true prior' payload' test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · simp only [h,ite_true,boxCost,recordCost]
    exact Nat.add_le_add (hp _) (Nat.add_le_add_left (hw _) 1)
  · simp [h]

/-- Every singleton virtual cell is contained in its actual owner's tile; a reserved
hole has no records. This applies even when many other sites share the true tile. -/
theorem virtual_capacity {T : Type*} (tile : N.Site → T) (M : ℕ) (prior payload : N.Site → ℕ)
    (cap : ∀ t,localRecords N true prior payload (fun v => tile v = t) ≤ M) (r : Fin ns) :
    localRecords N true prior payload (fun v => siteID v = r) ≤ M := by
  by_cases hr : r ∈ Set.range siteID
  · obtain ⟨v,rfl⟩ := hr
    exact (OAI.Computability.BorderVNP.Epoch.localRecords_mono N true prior payload (fun u hu => congrArg tile (siteID.injective hu))).trans (cap (tile v))
  · have empty (v : N.Site) : siteID v ≠ r := fun h => hr ⟨v,h⟩
    simp [localRecords,testedWidth,empty]

variable {m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits)) (perm : Fin D → Equiv.Perm S)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ) (literal : Bool → σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old) (bin : p.layout.Edge → Option S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense_C354 p slot) (which_C354 p slot bin) perm)

variable (oldSite : (dense_C354 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "p₀" => dense_C354 p slot
local notation3 (prettyPrint := false) "b₀" => which_C354 p slot bin
local notation3 (prettyPrint := false) "old₀" => priorID_C354 p slot
local notation3 (prettyPrint := false) "or₀" => orient_C354 p slot positive
local notation3 (prettyPrint := false) "G₀" => G_C354 perm e p slot bin positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p₀ oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The per-site fields used by the seed packet compiler are covered by the
genuine inherited and newly paid record fields of the geometric successor. -/
theorem successor_capacity {T : Type*} (tile : (G₀).Site → T) (prior payload : (p₀).layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M) :
    ∀ r,localRecords G₀ true (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
      (fun v => sID v = r) ≤ M := by
  apply virtual_capacity G₀ sID tile M
  intro t
  apply (fields_mono G₀ _ _ _ _ ?_ ?_ _).trans (cap t)
  · rintro (oldV | ⟨a,v⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
  · rintro (oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- The actual endpoint directory and true expanded physical tile cap give
the complete seed/hook receipt using only shared literal pins for virtual
ownership and auxiliary widths. -/
theorem virtualSourceData {T : Type*} (tile : (G₀).Site → T) (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (bins : ∀ a,count p.layout bin a ≤ B) (ends : Views.EndpointData G₀ F sID eID portID x)
    (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val)
    (cap : ∀ t,localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M)
    (room : sourceRoom e first M B < 2^w) :
    SourceData pop binCode perm e seed (Views.literalFields F literal) counts occupied p slot bin positive first q
      oldSite portID sID (fun _ => 0) x prior payload M B :=
  ⟨hpop,widths,bins,Views.literal_represents F literal G₀ sID eID portID x lit ends,enabled,hist,
    successor_capacity perm e seed p slot bin positive first q oldSite tile prior payload M cap,room⟩

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenVirtualMeasured
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)

variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed_C372 I Bin d' ↪ Fin (2^bbits)) (seed : Seed_C372 I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed_C372 I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed_C372 I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 (prettyPrint := false) "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 (prettyPrint := false) "G₀" => (s.result e q).pack.layout

/-- The measured geometry discharges even the bound on empty clipped bands'
original bin ordinals. The neighborhood multiplier is fixed before the input
stage or histogram, and the stage may use a larger shared word budget. -/
theorem frozenMeasuredSourceData (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T M B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ B)
    (room : HookTape.sourceRoom e (0,false) M B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) M B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have birth := s.birthTileCap_of_children e q data cert hT childCap
  have pool := (measured_population_cap (I := I) (B := Bin) e radius).choose_spec hk child s measure q _ _ _ birth
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ M B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans ((pool a).trans binsFit)
  · intro t
    exact (Nat.le_add_left _ 1).trans ((cap t).trans recordsFit)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenMeasuredNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)

variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed_C373 I Bin d' ↪ Fin (2^bbits)) (seed : Seed_C373 I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed_C373 I Bin d'))
variable (oldF : Fields sites s.rowCount np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed_C373 I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin s.rowCount × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
variable (states : (raw child).layout.Site → Site) (name : Seed_C373 I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 (prettyPrint := false) "L" => (s.result e q).pack.layout
local notation3 (prettyPrint := false) "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite s.slot portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := Seed_C373 I Bin d') S s.rowCount np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  have source := s.frozenMeasuredSourceData e q data pop col code seed oldSite portID dummy F literal counts occupied
    radius hk measure x lit ready ends enabled hist cert hT childCap recordsFit binsFit room
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have bound : M < 2^w := by
    have f := (HookTape.sourceRoom_fits e (0,false) M U room).2.1
    omega
  have masks (r : Fin s.rowCount) : x (col.occupied r) = true ↔ r ∈ Set.range (CutCircuit.denseRows (raw child).layout s.slot) := by
    rw [ready.occupied]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨Names.denseSlot (raw child).layout s.slot z,by simp [CutCircuit.denseRows]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(Names.denseSlot (raw child).layout s.slot).symm z,rfl⟩
  apply FrozenTape.Node.image e (0,false) hm seed.toEmbedding S carried oldF (Views.literalFields F literal) cut counts
    work extent col.occupied ports occupied pop code s.perm cuts (raw child) s.slot s.bin s.positive q oldSite portID
    states (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) position sID (fun _ => 0)
    x M U source previous oldEnds hw he hin paid _ masks hp name
  intro r
  apply (HookTape.virtual_capacity L sID (fun v => productAddress d' ((s.result e q).site v)) M _ _ _ r).trans_lt bound
  intro t
  exact ((Nat.le_add_left _ 1).trans (cap t)).trans recordsFit

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)

variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 (prettyPrint := false) "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 (prettyPrint := false) "L" => (s.result e q).pack.layout
local notation3 (prettyPrint := false) "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  cases cap
  exact s.frozen_node e q data S pop col code seed oldSite portID dummy oldF F literal counts cut carried work
    extent ports occupied states name position hm radius hk measure x lit ready cuts oldEnds ends enabled hist
    previous hw he hin paid hp cert hT childCap recordsFit binsFit room

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.frozen_node_fixed := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.frozen_node_fixed
