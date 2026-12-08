-- Prove2me | solution 1 for OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.BootedPinStart.joint_calibrated_front
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:57:33.147764+00:00
-- url     : https://prove2.me/submissions/7c42231e-7749-4745-8d29-229af04f6f20

import Mathlib
import Definitions.hex_76.hex_ce.Def_BorderPrefix433D08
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
-- OAI.Computability.BorderVNP.TransmissionDataSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- The absolute addresses distinguish every supplied slot on every cell. Within one
cell this uses the checked row-prefix bijection. Across cells it uses the fitted stride. -/
theorem address_injective (origin stride : ℕ) (room : ∀ c, size cell width c ≤ stride) :
    Injective (address cell row width origin stride) := by
  rintro ⟨a,k⟩ ⟨b,j⟩ eq
  change origin + (cell a).val*stride + base cell row width a + k.val =
    origin + (cell b).val*stride + base cell row width b + j.val at eq
  have ha := (Nat.add_lt_add_left k.isLt _).trans_le ((base_end_le cell row width a).trans (room _))
  have hb := (Nat.add_lt_add_left j.isLt _).trans_le ((base_end_le cell row width b).trans (room _))
  have same : cell a = cell b := by
    apply Fin.ext
    rcases lt_trichotomy (cell a).val (cell b).val with hl | he | hg
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at h; omega
    · exact he
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hg)
      rw [Nat.succ_mul] at h; omega
  let wid := fun t => if cell t = cell a then width t else 0
  let ka : Fin (wid a) := ⟨k.val, by simp [wid]⟩
  let jb : Fin (wid b) := ⟨j.val, by simp [wid,same]⟩
  have val : (ordinal row wid ⟨a,ka⟩).val = (ordinal row wid ⟨b,jb⟩).val := by
    have eb : base cell row width b = start row wid b := by simp [base,wid,same]
    change base cell row width a + k.val = start row wid b + j.val
    rw [← eb]
    rw [same] at eq
    omega
  have hk := (ordinal row wid).injective (Fin.ext val)
  have eab : a = b := congrArg Sigma.fst hk
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext (by omega : k.val = j.val))

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The key and lane recover the original candidate number and the bit within it. -/
theorem Layout.recover_destinationKey (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    d.recoverDestination (d.destinationKey pp lp bounds b) = (b.1.val,b.2.val) :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).1

/-- Distinct populated candidate bits occupy distinct logical word/lane pairs. -/
theorem Layout.destinationKey_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds) :
    Function.Injective (d.destinationKey pp lp bounds) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ eq
  have back := (d.recover_destinationKey pp lp bounds ⟨i,e⟩).symm.trans
    ((congrArg d.recoverDestination eq).trans (d.recover_destinationKey pp lp bounds ⟨j,f⟩))
  have ij : i = j := Fin.ext (congrArg Prod.fst back)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd back))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

private theorem slot_injective : Injective place.slot := by
  rintro ⟨a,k⟩ ⟨b,j⟩ e
  obtain rfl : a = b := place.key.injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun x : (a : A) × Fin (width a) => x.2.val) e))

include place

/-- Distinct populated data slots never overwrite each other, including demands split
at a processor or site boundary. -/
theorem deliveredAt_injective (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) : Injective (d.deliveredAt pp lp origin stride) := by
  intro x y eq
  rw [place.deliveredAt_eq bound, place.deliveredAt_eq bound] at eq
  exact rawBit_injective d pp lp ((d.destinationKey_injective pp lp bound)
    (place.slot_injective (DataSlabs.address_injective cell id width origin stride room eq)))

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReadPreservation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The individual integer comparison expresses exactly the paper's rational limit. -/
theorem Layout.le_teamLimit (l : Layout) (v : ℕ) :
    v ≤ l.teamLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)/256 := by
  rw [Layout.teamLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [Nat.mul_comm 1000000 l.X₀]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- Both endpoints, including two groups assigned to the same team, incur the width charge. -/
theorem sum_incident (blocks K h : ℕ) (D : LengthDeclaration n d) :
    (∑ s, incident blocks K h D s) = 2 * ∑ p, reserved blocks K h D p := by
  simp only [incident,Finset.sum_comm (γ := Fin d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : p.val.1 ≠ p.val.2 := p.property.ne
  have split (s : Fin d) :
      (if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0) =
      (if s = p.val.1 then reserved blocks K h D p else 0) +
      (if s = p.val.2 then reserved blocks K h D p else 0) := by
    by_cases a : s = p.val.1
    · subst s; simp [he]
    · simp [a]
  simp [split,Finset.sum_add_distrib,two_mul]

/-- Every data descriptor is charged to the unique group of its destination label. -/
theorem sum_dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) : (∑ s, dataAt recv width i s) = ∑ a, width a := by
  simp only [dataAt,Finset.sum_comm (γ := Fin d)]
  simp

/-- A physical row reserves exactly the packet selectors followed by the real cut bits. -/
theorem DeclarationFields.width {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (f : DeclarationFields l mem blocks K h D) (p : Symbols d) :
    l.selectors + l.crossWidth mem p.val.1 p.val.2 = reserved blocks K h D p := by
  have hs := f.stored p.val.1 p.val.2 D.1
  rw [entryOrder_val,ite_eq_left p.property.le] at hs
  rw [← Nat.add_assoc] at hs
  rw [Layout.crossWidth,f.axes,f.axis,f.groups,hs,f.selectors,reserved,Owned.strict_rowSelectorBits]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Increasing half-open array intervals give all word-fit and separation
conditions required by the scheduler. -/
theorem TableLayout.Ordered.allocated {l : TableLayout} (ordered : l.Ordered)
    {w : ℕ} (teams : 2 < l.teams) (room : l.ordinals+l.count < 2^w) : l.Allocated w := by
  obtain ⟨frame,records,widths,offsets,used⟩ := ordered
  refine ⟨teams,by omega,?_,?_⟩
  · intro a
    cases a <;> simp only [TableLayout.base,TableLayout.length] <;> omega
  · intro a b i hn ha hb
    cases a <;> cases b <;> simp_all only [TableLayout.contains,TableLayout.base,TableLayout.length,
      ne_eq,not_true_eq_false] <;> omega

/-- Reserving from any base after the boot frame accommodates every emitted row count
up to the prescribed capacity. -/
theorem TableLayout.reserve_ordered {frame records R maxRows count : ℕ} (frameRoom : frame+31 ≤ records)
    (rows : count ≤ maxRows) : (TableLayout.reserve frame records R maxRows count).Ordered := by
  constructor <;> dsimp [TableLayout.reserve] <;> omega

/-- The fixed allocation's upper sentinel bounds the live ordinal array. -/
theorem TableLayout.reserve_extent {frame records R maxRows count : ℕ} (rows : count ≤ maxRows) :
    let l := TableLayout.reserve frame records R maxRows count
    l.ordinals+l.count ≤ TableLayout.reserveEnd records R maxRows := by
  dsimp [TableLayout.reserve,TableLayout.reserveEnd]
  omega

/-- A single fitted upper sentinel supplies every required address bound for the
concrete scheduler allocation. -/
theorem TableLayout.reserve_allocated {w frame records R maxRows count : ℕ} (teams : 2 < R)
    (frameRoom : frame+31 ≤ records) (rows : count ≤ maxRows)
    (room : TableLayout.reserveEnd records R maxRows < 2^w) :
    (TableLayout.reserve frame records R maxRows count).Allocated w :=
  (TableLayout.reserve_ordered frameRoom rows).allocated teams
    ((TableLayout.reserve_extent rows).trans_lt room)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word)

variable {w : ℕ}

private theorem prefix_read (d : Layout) (m : Memory w) {i k : ℕ} (hi : i < k) (j : Fin 7) :
    putWords m d.output (emittedPrefix d m k) (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [emittedPrefix,putWords_append,prefix_length]
    by_cases h : i = k
    · subst k; exact putWords_read _ _ (encoded d m i) ⟨j.val,j.isLt⟩
    · rw [putWords_outside _ _ _ _ (Or.inl (by have := j.isLt; omega))]
      exact ih (by omega)

/-- The published count and every column of every populated data transfer record are
present in the addressed memory handed to the shared-row append phase. -/
theorem publish_read (d : Layout) (pub : Arg → Word w) (m : Memory w)
    (separate : (pub 0).val+13 < d.output ∨ d.output+d.count*7 ≤ (pub 0).val+13) :
    publish d pub m ((pub 0).val+13) = word w d.count ∧ ∀ i < d.count, ∀ j : Fin 7,
      publish d pub m (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  refine ⟨Function.update_self ..,fun i hi j => ?_⟩
  have neq : d.output+i*7+j.val ≠ (pub 0).val+13 := by rcases separate with a | a <;> have := j.isLt <;> omega
  rw [publish,Function.update_of_ne neq,prefix_read d m hi]

/-- Data semantics of the complete seven words in a physical scheduler record. The
scheduler computes the extra ordinal in its separate table and leaves the source,
owner and both slot words intact. -/
theorem range_fields {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w) {i : ℕ} (hi : i < l.count)
    (d : Layout) (m : Memory w) (r : Row)
    (recorded : ∀ j : Fin 7, before (l.records+i*7+j.val) =
      (record d (readings m) r)[j.val]'j.isLt) :
    let v := tableRange l after i
    v.kind.val = 1 ∧ v.teamA.val = r.team ∧
      v.teamB.val = readings m (d.owners+r.cell*2) ∧ v.width.val = r.width ∧
      v.source.val = r.sourceBase d.pins ∧ v.dstA.val = 0 ∧
      v.dstB.val = readings m (d.owners+r.cell*2+1) + r.slot := by
  let base := cursorAt (Fin.ofNat _ l.records : Word w) 7 i
  have cap : l.records+i*7+6 < 2^w := by
    have := al.address (l.contains_record hi (by decide : 6 < 7)); omega
  have bv : base.val = l.records+i*7 := OAI.Computability.BorderVNP.RoutingISA.Transmission.cursorVal l.records 7 i (by omega)
  have column (j : Fin 7) : readings after (base + Fin.ofNat _ j.val).val =
      (record d (readings m) r)[j.val]'j.isLt := by
    have h := l.contains_record hi j.isLt
    have inside : l.contains .records (l.records+i*7+j.val) := by
      convert h using 1; omega
    rw [OAI.Computability.BorderVNP.RoutingISA.Transmission.addFieldVal _ _ (by have := j.isLt; omega),bv,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside),recorded]
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings after base.val = 1
  simpa [record] using column 0

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupPhysicalRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

variable {n d blocks K h : ℕ}

private theorem neighborRow_pair (s : Fin d) (t : {t : Fin d // s ≠ t}) :
    Sym2.mk (neighborRow s t).val.1 (neighborRow s t).val.2 = Sym2.mk s t.val := by
  unfold neighborRow
  split <;> first | rfl | exact Sym2.eq_swap

/-- The square-matrix histogram reads exactly the lengths of the strict shared
records charged by the emitter, including co-located team endpoints. -/
theorem incidentWidth_eq_strict (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :
    incidentWidth blocks K h D s = SharedRows.incident blocks K h D s := by
  let width (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let cost (p : Symbols d) := if s = p.val.1 ∨ s = p.val.2 then SharedRows.reserved blocks K h D p else 0
  have injective : Function.Injective (neighborRow s) := by
    intro x y hxy
    apply Subtype.ext
    apply (Sym2.mkEmbedding s).injective
    exact (neighborRow_pair s x).symm.trans ((congrArg (fun p : Symbols d => Sym2.mk p.val.1 p.val.2) hxy).trans
      (neighborRow_pair s y))
  have uncovered (p : Symbols d) (miss : p ∉ Set.range (neighborRow s)) : cost p = 0 := by
    apply ite_eq_right
    rintro (hp|hp)
    · subst s
      exact miss ⟨⟨p.val.2,p.property.ne⟩,Subtype.ext (by simp [neighborRow,p.property])⟩
    · subst s
      exact miss ⟨⟨p.val.1,p.property.ne'⟩,Subtype.ext (by simp [neighborRow,p.property.not_gt])⟩
  have hit (t : {t : Fin d // s ≠ t}) : width (Sym2.mk s t.val) = cost (neighborRow s t) := by
    have belongs : s = (neighborRow s t).val.1 ∨ s = (neighborRow s t).val.2 := by
      unfold neighborRow
      split <;> simp
    simp only [cost,ite_eq_left belongs,SharedRows.reserved,neighborRow_pair,width,add_comm]
  calc
    incidentWidth blocks K h D s = ∑ t : {t : Fin d // s ≠ t}, width (Sym2.mk s t.val) := by
      rw [← sum_subtype (univ.filter fun t : Fin d => s ≠ t) (fun _ => by simp)
        (fun t => width (Sym2.mk s t)),sum_filter]
      simp only [incidentWidth,ne_eq,ite_not,width]
    _ = ∑ p, cost p := Fintype.sum_of_injective (neighborRow s) injective _ cost uncovered hit
    _ = _ := rfl

/-- The exact group words read for routing are the integer joint costs used by
the least-load pass. Both physical enumerations use the same original deliveries. -/
theorem PhysicalImage.weight_eq_groupWords {l : Layout} {mem : ℕ → ℕ} {b : ℕ}
    {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l mem blocks b K h D label recv w) (s : Fin l.groups) :
    l.weight mem s.val = SharedRows.groupWords (label ∘ recv) w blocks K h b D s.val := by
  rw [image.weight_eq,incidentWidth_eq_strict,SharedRows.groupWords,dite_eq_left s.isLt]
  rfl

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

private theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLastWriteLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem writes_iff_mem (mode : Role) (s : Bank w) (a : ℕ) :
    mode.writes s a ↔ ∃ d ∈ mode.destinations, a = (s d + s 16).val := by
  cases mode <;> simp [Role.writes,Role.destinations,or_and_right,exists_or]

/-- For a fitted slot, the actual write set is the list of selected destination bases
translated by the ordinary natural offset. -/
theorem Role.writes_bitBank_iff (mode : Role) (r : Range w) (team : Word w) {k a : ℕ}
    (hk : k < r.width.val)
    (fit : ∀ d ∈ mode.destinations, (r.bank team d).val + r.width.val ≤ 2^w) :
    mode.writes (r.bitBank team k) a ↔ ∃ d ∈ mode.destinations, a = (r.bank team d).val + k := by
  rw [writes_iff_mem]
  have addr (d : Reg) (hd : d ∈ mode.destinations) :
      (r.bitBank team k d + r.bitBank team k 16).val = (r.bank team d).val + k := by
    have room := fit d hd
    simp only [Range.bitBank,Function.update_of_ne (OAI.Computability.BorderVNP.RoutingISA.Transmission.dest_ne_cursor hd),Function.update_self,
      Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (hk.trans r.width.isLt),Nat.mod_eq_of_lt (by omega :
        (r.bank team d).val + k < 2^w)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd).symm⟩⟩

/-- An allocated read-only cell is absent from every selected in-range bit handler's
physical write set. -/
theorem Range.protectsCell.not_writes {r : Range w} {team : Word w} {a k : ℕ}
    (protect : r.protectsCell team a) {mode : Role} (sel : r.selected team = some (some mode))
    (hk : k < r.width.val) : ¬mode.writes (r.bitBank team k) a := by
  rw [mode.writes_bitBank_iff r team hk (fun d hd => (protect mode sel d hd).1)]
  rintro ⟨d,hd,h⟩
  have := (protect mode sel d hd).2
  omega

/-- Natural interval layout certifies the last writer of a consumer slot. A co-located
wire may use exactly the same base for its two destinations. Every other destination in
the row must be disjoint from the nominated span, and subsequent rows must protect the slot. -/
theorem LastWrite.of_intervals {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (row_lt : i < count) (slot_lt : j < (rows i).width.val)
    (sel : (rows i).selected team = some (some mode)) (d : Reg) (hd : d ∈ mode.destinations)
    (address : a = ((rows i).bank team d).val + j)
    (fit : ∀ e ∈ mode.destinations, ((rows i).bank team e).val + (rows i).width.val ≤ 2^w)
    (apart : ∀ e ∈ mode.destinations,
      ((rows i).bank team e).val = ((rows i).bank team d).val ∨
      ((rows i).bank team e).val + (rows i).width.val ≤ ((rows i).bank team d).val ∨
      ((rows i).bank team d).val + (rows i).width.val ≤ ((rows i).bank team e).val)
    (later : ∀ n, i < n → n < count → (rows n).protectsCell team a) :
    LastWrite rows team count i mode j a := by
  refine ⟨row_lt,slot_lt,sel,(mode.writes_bitBank_iff (rows i) team slot_lt fit).mpr ⟨d,hd,address⟩,?_,?_⟩
  · intro k hjk hk
    rw [mode.writes_bitBank_iff (rows i) team hk fit]
    rintro ⟨e,he,ha⟩
    have := apart e he
    omega
  · intro n hin hn next hnext k hk
    exact (later n hin hn).not_writes hnext hk

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataLastWrite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- On the receiver, a data row selects either a local copy or a physical read
from team A. A data row never writes its nominal A destination. -/
theorem Range.receivingData (r : Range w) (hw : 0 < w) (tag : r.kind = 1) :
    r.selected r.teamB = some (some (if r.teamA = r.teamB then .dataHere else .receiveB)) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  by_cases here : r.teamA = r.teamB <;>
    simp [Range.selected,Range.bank,decision,Decision.role,tag,one,here,Ne.symm]

private theorem data_dest {r : Range w} {team : Word w} (hw : 0 < w) (tag : r.kind = 1)
    {mode : Role} (sel : r.selected team = some (some mode)) {reg : Reg}
    (dst : reg ∈ mode.destinations) : reg = 14 := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag] at sel
  split_ifs at sel <;> cases sel <;> simp_all [Role.destinations]

/-- In the completed data-plus-shared directory, each bit of a genuine populated
data demand is the last writer of its assigned cell input. Compaction retains the
candidate, the two slicing schemes distinguish logical lanes, and the supplied-word
allocation gives distinct absolute addresses even for two ranges on the same team. -/
theorem data_lastWrite_disjoint {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        (origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∨
         ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ origin) ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let team := (rows i).teamB
  let mode : Role := if (rows i).teamA = team then .dataHere else .receiveB
  let a := d.deliveredAt pp lp origin stride ⟨i,j⟩
  have addr (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      d.deliveredAt pp lp origin stride ⟨n,k⟩ = (rows n).dstB.val+k.val :=
    congrArg (· + k.val) (cols.destination n).symm
  have input_lt (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      (rows n).dstB.val+k.val < origin+cells*stride := addr n k ▸ place.deliveredAt_lt bound origin stride room ⟨n,k⟩
  have positive (n : Fin (d.directory pp lp).length) : 0 < (d.directory pp lp)[n.val].width := by
    have mem := List.getElem_mem n.isLt
    exact of_decide_eq_true (List.mem_filter.mp (show (d.directory pp lp)[n.val] ∈ d.directory pp lp from mem)).2
  have fit (n : Fin (d.directory pp lp).length) :
      (rows n).dstB.val+(rows n).width.val ≤ 2^w := by
    let k : Fin (d.directory pp lp)[n.val].width := ⟨_,Nat.sub_lt (positive n) (by decide : 0 < 1)⟩
    have h := (input_lt n k).trans_le fits
    dsimp [k] at h
    rw [cols.width]; omega
  have selected : (rows i).selected team = some (some mode) := (rows i).receivingData hw (cols.kind i)
  apply LastWrite.of_intervals (i.isLt.trans_le enough) (show j.val < (rows i).width.val by rw [cols.width]; exact j.isLt)
    selected 14 (by dsimp [mode]; split <;> decide) (addr i j)
  · intro e he; rw [data_dest hw (cols.kind i) selected he]; exact fit i
  · intro e he; exact Or.inl (congrArg (fun x => ((rows i).bank team x).val) (data_dest hw (cols.kind i) selected he))
  · intro n hin hn m hm reg hr
    by_cases raw : n < (d.directory pp lp).length
    · let p : Fin (d.directory pp lp).length := ⟨n,raw⟩
      have hreg : reg = 14 := data_dest hw (cols.kind p) hm hr
      subst reg
      refine ⟨fit p,?_⟩
      change a < (rows p).dstB.val ∨ (rows p).dstB.val+(rows p).width.val ≤ a
      by_contra! clash
      let k : Fin (d.directory pp lp)[p.val].width := ⟨a-(rows p).dstB.val,by rw [← cols.width p]; omega⟩
      have he : d.deliveredAt pp lp origin stride ⟨i,j⟩ = d.deliveredAt pp lp origin stride ⟨p,k⟩ := by
        rw [addr p k]; change a = (rows p).dstB.val+(a-(rows p).dstB.val); omega
      have same := congrArg (fun b : d.PopulatedBit pp lp => b.1.val) (place.deliveredAt_injective bound origin stride room he)
      exact (Nat.ne_of_lt hin) same
    · obtain ⟨start,cap⟩ := shared n (by omega) hn m hm reg hr
      refine ⟨cap,start.elim (fun lo => Or.inl ((place.deliveredAt_lt bound origin stride room ⟨i,j⟩).trans_le lo)) ?_⟩
      intro hi
      have lo : origin ≤ a := by
        change origin ≤ origin + _ + _ + _
        omega
      exact Or.inr (hi.trans lo)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

/-- Native scheduled rows have the destination columns used by `data_lastWrite`
whenever the public owner table encodes the fixed-stride bank allocation and the
shared-row appender retains the data prefix written by the native compiler. -/
theorem DataColumns.of_image {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (m : Memory w) (count : (d.directory pp lp).length ≤ l.count)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride)
    (recorded : ∀ i : Fin (d.directory pp lp).length, ∀ j : Fin 7,
      before (l.records+i.val*7+j.val) =
        (DataWriter.record emit (readings m) (d.directory pp lp)[i.val])[j.val]'j.isLt) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  have fields (i : Fin (d.directory pp lp).length) :=
    DataWriter.range_fields image al (i.isLt.trans_le count) emit m (d.directory pp lp)[i.val] (recorded i)
  refine ⟨fun i => ?_,fun i => (fields i).2.2.1.trans (owners i).1,
    fun i => (fields i).2.2.2.1,fun i => ?_⟩
  · apply Fin.ext
    have bound := (tableRange l after i).kind.isLt
    rw [(fields i).1] at bound ⊢
    rw [Fin.val_one',Nat.mod_eq_of_lt bound]
  · rw [(fields i).2.2.2.2.2.2,(owners i).2]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSharedLastWrite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM

variable {w : ℕ}

/-- All shared descriptor columns survive the scheduler. This applies directly to
the emitted record words after the count update and also to the image before it. -/
theorem Layout.shared_range_fields (l : Layout) {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j)
    {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    let r := tableRange tab m (l.rowIndex s t)
    r.kind.val = 0 ∧ r.teamA.val = src (l.owners+s) ∧ r.teamB.val = src (l.owners+t) ∧
      r.width.val = l.selectors+l.crossWidth src s t ∧ r.source.val = 0 ∧
      r.dstA.val = l.view s t ∧ r.dstB.val = l.view t s := by
  let i := l.rowIndex s t
  have hi : i < tab.count := count ▸ l.index_lt hs ht
  let base := cursorAt (Fin.ofNat _ tab.records : Word w) 7 i
  have cap := al.address (tab.contains_record hi (by decide : 6 < 7))
  have bv : base.val = tab.records+i*7 := OAI.Computability.BorderVNP.RoutingISA.Transmission.cursorVal tab.records 7 i (by omega)
  have column (j : Fin 7) : readings m (base + Fin.ofNat _ j.val).val = l.row src s t j := by
    have inside := tab.contains_record hi j.isLt
    rw [OAI.Computability.BorderVNP.RoutingISA.Transmission.addFieldVal _ _ (by have := j.isLt; omega), bv,
      show tab.records+i*7+j.val = 7*i+tab.records+j.val by omega,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside)]
    simpa only [Layout.address,← recordBase,Nat.add_comm (7*i) tab.records] using records t ht s hs j
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings m base.val = 0
  simpa [Layout.row] using column 0

/-- The actual scheduler image and the shared emitter's exact seven-word rows supply
all fields needed for last-writer reconstruction. -/
theorem Layout.LastWriteFields.of_scheduled {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (fit : l.Fits w src) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j) :
    l.LastWriteFields (tableRange tab m) := by
  have cols t ht s hs := l.shared_range_fields image al recordBase count records (s := s) (t := t) hs ht
  exact ⟨fun t ht s hs => (cols t ht s hs).2.2.2.2.2.1,
    fun t ht s hs => (cols t ht s hs).2.2.2.2.2.2,
    fun t ht s hs => (cols t ht s hs).2.2.2.1 ▸ fit.widthFit t ht s hs⟩

private theorem destination_key {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (team : Word w) {s t : ℕ} (hs : s < t) (ht : t < l.groups) {mode : Role} {d : Reg}
    (hd : d ∈ mode.destinations) : ∃ k < l.groups^2,
    ((rows (l.rowIndex s t)).bank team d).val = l.banks+l.stride*k ∧
      (k = s*l.groups+t ∨ k = t*l.groups+s) := by
  have cases : d = 13 ∨ d = 14 := by cases mode <;> simp_all [Role.destinations]
  rcases cases with rfl | rfl
  · exact ⟨_,OAI.Computability.BorderVNP.Cube.SharedRows.square_key (hs.trans ht) ht,fields.first t ht s hs,Or.inl rfl⟩
  · exact ⟨_,OAI.Computability.BorderVNP.Cube.SharedRows.square_key ht (hs.trans ht),fields.second t ht s hs,Or.inr rfl⟩

private theorem ordered_span {l : Layout} {a b : ℕ} (h : a < b) :
    l.banks+l.stride*a+l.stride ≤ l.banks+l.stride*b := by
  have n := Nat.mul_le_mul_left l.stride h
  rw [Nat.mul_succ] at n
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

private theorem loads_owned (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    TeamNative.loads r ws k j =
      ∑ i ∈ range k, if TeamNative.owner r ws i = j then ws i else 0 := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hit : TeamNative.owner r ws k = j
    · subst j
      simp only [TeamNative.owner,TeamNative.loads,Function.update_self,ite_true] at ih ⊢
      rw [ih]
    · have miss : j ≠ firstMinimum (TeamNative.loads r ws k) := Ne.symm hit
      simp [TeamNative.loads,miss,ih,hit]

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The scaled team word is exactly the sum over its stored owner fiber. -/
theorem stored_team_eq (result : GroupWeights.ScheduleResult l teams orig mem) (team : Fin (teams.r+1)) :
    mem (teams.totals+team.val) =
      ∑ u : Fin l.groups, if mem (teams.owners+u.val) = team.val then mem (l.weights+u.val) else 0 := by
  rw [result.totals, loads_owned, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  simp only [result.owners u.val u.isLt, result.weights u.val u.isLt, Fin.val_inj]

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteIncidentLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Every shared width and every delivery into a group's cell is charged in full
to the actual team holding that group. The raw-wire contribution of the schedule
can only increase its stored load. -/
theorem charge_le_stored (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) :
    1000000*(∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤
      assigned (teams.totals+team.val) := by
  rw [Finset.mul_sum,TeamRowClock.stored_team_eq sched team]
  apply Finset.sum_le_sum
  intro x _
  simp only [owners,Fin.val_inj,sched.weights x.val x.isLt,image.weight_eq,GroupWeights.incidentWidth_eq_strict]
  by_cases e : group x = team <;> simp [e,TeamNative.scaledWeight]

/-- A passing native per-team limit bounds the sum of real incident shared and
incoming widths in ordinary (unscaled) bits, with the advertised integer rounding. -/
theorem charge_le_teamLimit (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    (∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤ X/256 := by
  have charged := charge_le_stored sched image group owners team
  have lim := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).mpr cap
  change assigned (teams.totals+team.val) ≤ 1000000*X/256 at lim
  omega

/-- A public ordering of the emitted data records preserves their full incoming
symbol sum, even when a delivery is split across processor boundaries. -/
theorem incoming_compact {A : Type*} [Fintype A] {n d : ℕ} {C : Type*}
    (data : List Packing.Directory.Row) (order : Fin data.length ≃ A) (label : C → Label (n+1) d)
    (recv : A → C) (width : A → ℕ) (sizes : ∀ j : Fin data.length, data[j.val].width = width (order j))
    (i : Fin (n+1)) (s : Fin d) :
    (∑ j : Fin data.length, if label (recv (order j)) i = s then data[j.val].width else 0) =
      incomingWidth label recv width i s := by
  simp_rw [sizes]
  exact order.sum_comp (fun x => if label (recv x) i = s then width x else 0)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataMaterialized
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The shared writer appends after every lowered delivery and updates only the
separate count word. Thus every scalar, including the absolute receiver address
and substituted source, survives with its initial data-row meaning. -/
theorem DataWriter.retained_record {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output) (count : g.dataCount = emit.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    {i : ℕ} (hi : i < emit.count) {r : Row}
    (raw : demandAt (readings m) (emit.input+i*7) = r)
    (fitted : ∀ x ∈ record emit (readings m) r, x < 2^w) (j : Fin 7) :
    before (emit.output+i*7+j.val) = (record emit (readings m) r)[j.val]'j.isLt := by
  rw [shared.outside]
  · have val := (publish_read emit pub m sep).2 i hi j
    change (publish emit pub m (emit.output+i*7+j.val)).val = _
    rw [val]
    unfold encoded
    simp only [List.getElem_map,raw]
    apply word_val
    exact fitted _ (List.getElem_mem j.isLt)
  · rw [frame]; have := j.isLt; rcases sep with lo | hi'; all_goals omega
  · left; unfold Cube.SharedRows.Layout.address; rw [output,count]; have := j.isLt; omega

/-- Feed the actual two consecutive writer outputs into the scheduler. A true cell-owner
table and the compacted placement records yield the exact columns used in the final
last-write proof. -/
theorem DataColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  apply DataColumns.of_image image al d pp lp owner origin stride emit m (data.trans_le full) owners
  intro i j; rw [sched]
  exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedData
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

/-- Every selected shared destination lies in the fitted symbol-pair arena. This is
derived from the two real ordered endpoints of every emitted strict symbol pair. -/
theorem shared_destination_span {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ g.banks+g.stride*g.groups^2 := by
  obtain ⟨t,ht,s,hs,rfl⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.index_covered g after doneAt
  obtain ⟨v,hv,base,_⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.destination_key shared team hs ht dest
  rw [base]
  have hi := OAI.Computability.BorderVNP.Cube.SharedRows.ordered_span (l := g) hv
  have wid := shared.width t ht s hs
  omega

/-- Each fitted pair bank supplies a fitted word interval for an actual shared role. -/
theorem shared_destination_bounds {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ 2^w := by
  obtain ⟨lo,hi⟩ := shared_destination_span shared k after doneAt team mode reg dest
  exact ⟨lo,hi.trans room⟩

/-- With the packed-cell and pair arenas disjoint, every actual populated data bit is
the final physical store at its assigned consumer slot. Both writer images may be
obtained from the native programs via `DataColumns.of_writers` and
`Cube.SharedRows.Layout.LastWriteFields.of_scheduled`. -/
theorem placed_data_lastWrite_disjoint {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint placement bound origin stride room hw dataRoom cols _ (by omega)
  intro k hk hke mode _ reg hreg
  obtain ⟨lo,hi⟩ := shared_destination_span shared k (by rwa [← count]) hke (rows i).teamB mode reg hreg
  exact ⟨disjoint.elim (fun h => Or.inl (h.trans lo)) (fun h => Or.inr (hi.trans h)),hi.trans capacity⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedProtection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

/-- Every reached store of a populated data row lies inside its cell allocation. -/
theorem data_destination_bounds {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    (i : Fin (d.directory pp lp).length) (team : Word w) (mode : Role)
    (sel : (rows i).selected team = some (some mode)) (reg : Reg) (dest : reg ∈ mode.destinations) :
    origin ≤ ((rows i).bank team reg).val ∧
      ((rows i).bank team reg).val+(rows i).width.val ≤ origin+cells*stride := by
  obtain rfl := OAI.Computability.BorderVNP.RoutingISA.Transmission.data_dest hw (cols.kind i) sel dest
  let r := (d.directory pp lp)[i.val]
  have positive : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
    r ∈ d.directory pp lp)).2
  let j : Fin r.width := ⟨r.width-1,by omega⟩
  have upper := placement.deliveredAt_lt bound origin stride room ⟨i,j⟩
  change origin+r.cell*stride+r.slot+j.val < origin+cells*stride at upper
  change origin ≤ (rows i).dstB.val ∧ (rows i).dstB.val+(rows i).width.val ≤ _
  rw [cols.destination,cols.width]
  change origin ≤ origin+r.cell*stride+r.slot ∧ origin+r.cell*stride+r.slot+r.width ≤ _
  dsimp only [j] at upper
  omega

/-- All native data and symbol-pair writes protect every processor or prepared pin
address below the first cell bank. The statement holds for any selected role on any
team, even when a later shared row is local to both endpoints. -/
theorem placed_protects_below_banks {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < min origin g.banks) : (rows k).protectsCell team a := by
  intro mode sel reg dest
  by_cases hd : k < (d.directory pp lp).length
  · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,hd⟩ team mode sel reg dest
    exact ⟨hi.trans (by omega),Or.inl ((lt_min_iff.mp low).1.trans_le lo)⟩
  · obtain ⟨lo,hi⟩ := shared_destination_bounds shared capacity k (by omega) reached team mode reg dest
    exact ⟨hi,Or.inl ((lt_min_iff.mp low).2.trans_le lo)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The three read regions fit below their common exclusive end. -/
theorem TableLayout.readExtent_bounds (tab : TableLayout) (p : Pins.Layout) :
    tab.ordinals+tab.count ≤ tab.readExtent p ∧ p.processors*p.stride ≤ tab.readExtent p ∧
    p.ibase+p.count ≤ tab.readExtent p := by unfold readExtent; omega

end RoutingISA

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- Source columns from the scheduled image of the true seven-word data compiler. -/
theorem SourceColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w) :
    SourceColumns (tableRange l after) d pp lp emit.pins := by
  have fields (i : Fin (d.directory pp lp).length) := DataWriter.range_fields image al
    (i.isLt.trans_le (data.trans_le full)) emit m (d.directory pp lp)[i.val] (fun j => by
      rw [sched]; exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j)
  exact ⟨fun i => (fields i).2.1,fun i => (fields i).2.2.2.2.1⟩

/-- The verified cell placement and actual native pair-row fields provide the
writer and preservation facts simultaneously for all consumers. -/
theorem PlacedImage.of_disjoint_layout {cutoff : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (cut : cutoff ≤ min origin g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins cutoff := by
  refine ⟨cols,sources,by omega,by have := cut.trans (min_le_left ..); omega,?_,?_⟩
  · intro i j
    rw [returned]
    exact placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count disjoint dataRoom capacity i j
  · intro k hk a ha
    exact placed_protects_below_banks placement bound origin stride room hw cols shared count dataRoom capacity
      (returned ▸ hk) h.team (ha.trans_le cut)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterTeamClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- A successful native budget guard supplies the exact rational cap on its stored
team-total word. This also covers equality at the rounded integer threshold. -/
theorem teamCap_of_budget_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (budget : TeamBudget.Layout) (s : Bank w) (m : Memory w)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros TeamBudget.check s m es t mt) (team : Fin budget.teams) :
    TeamNative.unscale (readings m (budget.totals+team.val)) ≤ (budget.X₀ : ℚ)/256 := by
  have passed := ((TeamBudget.check_test pub macros budget s m fields fit).sound run).1
  exact (budget.le_teamLimit _).1 (passed.1 team.val team.isLt)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function

variable {w : ℕ}

/-- Resource conditions for the native route follow from the true populated
literal/pin rows, appended symbol pairs, and separated fitted address arenas.
The proof is available before constructing any transmission return. -/
theorem RouteRanges.of_banks {tab : TableLayout} {row : ℕ → TableRow} {before src : ℕ → ℕ}
    {m : Memory w} (pub : Arg → Word w) (image : tab.Image row before (readings m)) (al : tab.Allocated w)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns (tableRange tab m) d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns (tableRange tab m) d pp lp pins)
    (processors : d.processors = pins.processors) (literal : d.literal = pins.literal)
    (input : pins.processors*pins.stride ≤ origin) (substitute : pins.ibase+pins.count ≤ origin)
    {g : Cube.SharedRows.Layout} (shared : g.Emitted src before) (fit : g.Fits w src)
    (records : tab.records = g.records) (count : (d.directory pp lp).length = g.dataCount)
    (total : tab.count = g.dataCount+g.groups.choose 2) (after : tab.ordinals+tab.count ≤ origin)
    (sharedAfter : tab.ordinals+tab.count ≤ g.banks) (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    RouteRanges tab pub m := by
  have sharedFields := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit records total shared.rows
  constructor
  · intro k hk r self mode sel reg dest
    by_cases data : k < (d.directory pp lp).length
    · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,data⟩
        (directoryFrame pub m 0) mode sel reg dest
      exact ⟨after.trans lo,hi.trans dataRoom⟩
    · obtain ⟨lo,hi⟩ := shared_destination_bounds sharedFields capacity k (by omega) (total ▸ hk)
        (directoryFrame pub m 0) mode reg dest
      exact ⟨sharedAfter.trans lo,hi⟩
  · intro k hk r _
    by_cases data : k < (d.directory pp lp).length
    · let i : Fin (d.directory pp lp).length := ⟨k,data⟩
      let r := (d.directory pp lp)[i.val]
      have pos : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
        r ∈ d.directory pp lp)).2
      have hi := d.source_below pp lp (List.getElem_mem i.isLt) bound.processors
        (Nat.sub_lt pos (by decide : 0 < 1)) pins processors literal origin input substitute
      change (tableRange tab m i).source.val+(tableRange tab m i).width.val ≤ 2^w
      rw [sources.source i,cols.width i]
      change r.sourceBase pins+(r.width-1) < origin at hi
      change r.sourceBase pins+r.width ≤ _
      omega
    · obtain ⟨t,ht,s,hs,rfl⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.index_covered g (by omega : g.dataCount ≤ k) (total ▸ hk)
      have zero := (g.shared_range_fields image al records total shared.rows hs ht).2.2.2.2.1
      rw [zero,Nat.zero_add]
      exact (tableRange tab m _).width.isLt.le

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionRouteFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function

variable {w : ℕ}

/-- Build the complete pre-scheduler certificate from the memory written by the
data lowering and the shared appender, together with the canonical cell slab placement.
The raw rows can be read directly using `DataWriter.demandAt_published`. -/
theorem WrittenPlacement.of_disjoint_writers {tab : TableLayout} {row : ℕ → TableRow} {before m : Memory w}
    (pub : Arg → Word w) (al : tab.Allocated w) (emit : DataWriter.Layout) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings before))
    (fit : g.Fits w (readings (DataWriter.publish emit pub m)))
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : tab.records = emit.output) (count : g.dataCount = emit.count)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (data : (d.directory pp lp).length = emit.count) (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧ readings m (emit.owners+cell*2+1) = origin+cell*stride)
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (hw : 0 < w)
    (processors : d.processors = emit.pins.processors) (literal : d.literal = emit.pins.literal)
    (input : emit.pins.processors*emit.pins.stride ≤ origin) (substitute : emit.pins.ibase+emit.pins.count ≤ origin)
    (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (readRoom : tab.readExtent emit.pins ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    WrittenPlacement tab row before pub d pp lp owner origin stride emit.pins := by
  have cut : tab.readExtent emit.pins ≤ min origin g.banks := by
    exact le_min (by unfold TableLayout.readExtent; omega) readRoom
  have sharedAfter := (tab.readExtent_bounds emit.pins).1.trans readRoom
  have full : emit.count ≤ tab.count := by omega
  have columns {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    DataColumns.of_writers image al d pp lp owner origin stride emit pub m g shared frame output sched count
      data full sep raw fitted owners
  have sources {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    SourceColumns.of_writers image al d pp lp emit pub m g shared frame output sched count data full sep raw fitted
  have recBase := sched.trans output.symm
  have cnt := data.trans count.symm
  refine ⟨hw,data.trans_le full,bound.processors,⟨processors,literal⟩,⟨input,substitute⟩,after,?_,?_,?_,?_,?_⟩
  · intro mt image
    exact RouteRanges.of_banks pub image al placement bound origin stride room hw (columns image) (sources image)
      processors literal input substitute shared fit recBase cnt total after sharedAfter dataRoom capacity
  · exact fun _ image => ⟨columns image,sources image⟩
  · intro mt image i lo hi
    obtain ⟨t,ht,s,hs,rfl⟩ := OAI.Computability.BorderVNP.Cube.SharedRows.index_covered g (cnt ▸ lo) (total ▸ hi)
    exact Fin.ext (g.shared_range_fields image al recBase total shared.rows hs ht).1
  · intro mt image i hi self a ha
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    exact placed_protects_below_banks placement bound origin stride room hw (columns image) pairs cnt dataRoom capacity
      (total ▸ hi) self (ha.trans_le cut)
  · intro h rows returned image
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    apply PlacedImage.of_disjoint_layout placement bound origin stride room hw (rows ▸ columns image) (rows ▸ sources image)
      (rows ▸ pairs) cnt (returned.trans total) disjoint dataRoom cut capacity

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- The true routing allocation uses exactly the announced pointers and lies
completely below every ordered pair view. -/
theorem Layout.table_allocated (l : Layout) {w frame count : ℕ} (R : 2 < l.teams)
    (low : frame+31 ≤ l.records) (rows : count ≤ l.maxRows) (high : l.stop < 2^w) :
    (l.table frame count).Allocated w ∧
      (l.table frame count).ordinals+(l.table frame count).count ≤ l.pairBase := by
  have near : l.pairBase ≤ l.stop := by unfold stop cellBank; omega
  exact ⟨TableLayout.reserve_allocated R low rows (near.trans_lt high),TableLayout.reserve_extent rows⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator

/-- The actual cube allocation places the shared views before the opaque
cell inputs. Both lie above every word of the live scheduler and its sources. -/
theorem Layout.bank_bounds (a : Layout) (frame count w : ℕ) (pins : Pins.Layout)
    (rows : count ≤ a.maxRows) (input : pins.processors*pins.stride ≤ a.pairBase)
    (sub : pins.ibase+pins.count ≤ a.pairBase) (fit : a.stop ≤ 2^w) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.cellBank ∧
    a.cellBank+a.cells*a.cellStride ≤ 2^w ∧
    (a.table frame count).readExtent pins ≤ a.pairBase := by
  have table := TableLayout.reserve_extent (frame := frame) (records := a.records)
    (R := a.teams) rows
  refine ⟨?_,fit,?_⟩
  · unfold Layout.cellBank
    rw [Nat.mul_comm]
  · change max ((a.table frame count).ordinals+count)
      (max (pins.processors*pins.stride) (pins.ibase+pins.count)) ≤ a.pairBase
    exact max_le table (max_le input sub)

/-- Both true native row writers preserve every earlier word except the
single frame field where they publish the evolving transmission count. -/
theorem emitted_before_records {w : ℕ} (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    {g : BorderVNP.Cube.SharedRows.Layout} {after : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) after)
    (frame : g.frame=(pub 0).val) (records : g.records=emit.output) (x : ℕ)
    (lo : x < emit.output) (field : x ≠ (pub 0).val+13) : after x = readings m x := by
  rw [shared.outside x (frame ▸ field) (Or.inl (by unfold BorderVNP.Cube.SharedRows.Layout.address; omega))]
  exact congrArg Fin.val (show DataWriter.publish emit pub m x = m x by
    rw [DataWriter.publish,Function.update_of_ne field,Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl lo)])

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteWrittenRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- The shared ordinal is exactly the addressable triangular rank after the data prefix. -/
theorem ordinal_shared (count : ℕ) (p : Symbols q) :
    (ordinal count q (.inr p)).val = count+p.val.2.val.choose 2+p.val.1.val := by
  change count+(p.val.2.val.choose 2+p.val.1.val) = _
  omega

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

/-- At a populated prefix position the semantic table reads its actual data row. -/
theorem data_at (i : Fin data.length) :
    combinedRow data owner blocks K h D group i.val = dataRow owner data[i.val] :=
  atOrdinal data owner blocks K h D group (.inl i)

/-- At a native shared suffix position the semantic table reads exactly that symbol pair. -/
theorem shared_at (g : SharedRows.Layout) (count : g.dataCount = data.length) (p : Symbols q) :
    combinedRow data owner blocks K h D group (g.rowIndex p.val.1 p.val.2) = sharedRow blocks K h D group p := by
  rw [SharedRows.Layout.rowIndex,count,← ordinal_shared data.length p]
  exact atOrdinal data owner blocks K h D group (.inr p)

/-- The native scheduler's total width consists exactly of the populated data
widths and one reserved list per strict symbol pair, including co-owned rows. -/
theorem sum_width :
    (∑ i ∈ Finset.range (data.length+q.choose 2), (combinedRow data owner blocks K h D group i).width) =
      (∑ i : Fin data.length, data[i.val].width) + ∑ p : Symbols q, SharedRows.reserved blocks K h D p := by
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).width
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun e _ => congrArg TableRow.width (atOrdinal data owner blocks K h D group e))
    _ = _ := Fintype.sum_sum_type f

/-- The complete post-state of the data writer and appended shared writer has all
four common scheduler columns, including their exact physical widths. -/
theorem recordsMatch_of_writers {w : ℕ} (tab : TableLayout) (g : SharedRows.Layout) (emit : DataWriter.Layout)
    (pub : Arg → Word w) (m : Memory w) (before : ℕ → ℕ)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : SymbolFrame g (readings (DataWriter.publish emit pub m)) blocks K h D group)
    (frameBase : g.frame = (pub 0).val) (output : g.records = emit.output) (sched : tab.records = emit.output)
    (count : g.dataCount = emit.count) (dataCount : data.length = emit.count)
    (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin data.length, DataWriter.demandAt (readings m) (emit.input+i.val*7) = data[i.val])
    (fitted : ∀ i : Fin data.length, ∀ x ∈ DataWriter.record emit (readings m) data[i.val], x < 2^w)
    (owners : ∀ i : Fin data.length, readings m (emit.owners+data[i.val].cell*2) = (owner data[i.val].cell).val) :
    tab.recordsMatch (combinedRow data owner blocks K h D group) before := by
  have gCount := count.trans dataCount.symm
  have size : tab.count = data.length+q.choose 2 := by rw [total,gCount,frame.groups]
  intro k hk
  let ord : Fin (data.length+q.choose 2) := ⟨k,size ▸ hk⟩
  obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective ord
  have ind : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
  cases key with
  | inl i =>
    change i.val = k at ind
    subst k
    rw [data_at]
    have field (j : Fin 7) := DataWriter.retained_record emit pub m shared frameBase output count sep
      (dataCount ▸ i.isLt) (raw i) (fitted i) j
    simp only [sched,Nat.mul_comm 7 i.val,Nat.add_comm (i.val*7) emit.output]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [DataWriter.record,dataRow] using field 0
    · exact field 1
    · exact (field 2).trans (owners i)
    · exact field 3
  | inr p =>
    have ki : g.rowIndex p.val.1 p.val.2 = k := by rw [SharedRows.Layout.rowIndex,gCount,← ordinal_shared]; exact ind
    rw [← ki]
    rw [shared_at data owner blocks K h D group g gCount p]
    have field (j : Fin 7) := shared.rows p.val.2.val (frame.groups ▸ p.val.2.isLt) p.val.1.val p.property j
    have addr : 7*g.rowIndex p.val.1 p.val.2+tab.records = g.address (g.rowIndex p.val.1 p.val.2) := by
      rw [SharedRows.Layout.address,sched,output,Nat.add_comm]
    simp only [addr]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [SharedRows.Layout.row,sharedRow] using field 0
    · exact (field 1).trans (frame.owners p.val.1)
    · exact (field 2).trans (frame.owners p.val.2)
    · exact (field 3).trans (frame.toDeclarationFields.width p)

/-- Valid source teams and the bound on the two physical volume sums furnish the
native scheduler's full `RowsFit` property. -/
theorem rowsFit {w : ℕ} (tab : TableLayout) (total : tab.count = data.length+q.choose 2)
    (teams : R+1 = tab.teams) (senders : ∀ i : Fin data.length, data[i.val].team < R+1)
    (room : (∑ i : Fin data.length, data[i.val].width) + (∑ p : Symbols q, SharedRows.reserved blocks K h D p) < 2^w) :
    tab.RowsFit w (combinedRow data owner blocks K h D group) := by
  constructor
  · intro k hk
    obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective (⟨k,total ▸ hk⟩ : Fin (data.length+q.choose 2))
    have hv : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
    rw [← hv,atOrdinal]
    cases key with
    | inl i => exact ⟨by change 1 < 2; decide,teams ▸ senders i,teams ▸ (owner data[i.val].cell).isLt⟩
    | inr p => exact ⟨by change 0 < 2; decide,teams ▸ (group p.val.1).isLt,teams ▸ (group p.val.2).isLt⟩
  · rwa [total,sum_width]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteIncidentSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset
open Packing.Directory (Row)

variable {q a R : ℕ}

set_option maxHeartbeats 900000 in
/-- The actual compact ordinal charges each remote row to this team only if it
sends or receives that row. The outgoing data charge is taken in physical
directory order; shared and incoming charges are collected over its owned groups. -/
theorem incident_le (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (recvGroup : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell = group (recvGroup i))
    (team : Fin (R+1)) :
    (∑ i : Fin (data.length+q.choose 2), (combinedRow data owner blocks K h D group i.val).exteriorWidth team.val) ≤
      (data.map (fun r => if r.team = team.val then r.width else 0)).sum +
        ∑ x : Fin q, if group x = team then SharedRows.incident blocks K h D x +
          (∑ i : Fin data.length, if recvGroup i = x then data[i.val].width else 0) else 0 := by
  let sent (i : Fin data.length) := if data[i.val].team = team.val then data[i.val].width else 0
  let recv (x : Fin q) (i : Fin data.length) := if group x = team then
    if recvGroup i = x then data[i.val].width else 0 else 0
  let shared (x : Fin q) (p : Symbols q) := if group x = team then
    if x = p.val.1 ∨ x = p.val.2 then SharedRows.reserved blocks K h D p else 0 else 0
  have sends : (data.map (fun r => if r.team = team.val then r.width else 0)).sum = ∑ i, sent i := by
    conv_lhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  have chargeData (i : Fin data.length) : (dataRow owner data[i.val]).exteriorWidth team.val ≤ sent i+∑ x, recv x i := by
    have credit : (∑ x : Fin q, recv x i) = if group (recvGroup i) = team then data[i.val].width else 0 := by
      rw [sum_eq_single (recvGroup i)]
      · simp [recv]
      · intro x _ ne
        simp [recv,Ne.symm ne]
      · simp
    rw [credit]
    by_cases sender : data[i.val].team = team.val <;> by_cases receiver : group (recvGroup i) = team
    all_goals simp [dataRow,TableRow.exteriorWidth,sent,matchOwner,sender,receiver,Fin.val_inj]
    all_goals split_ifs <;> omega
  have chargeShared (p : Symbols q) : (sharedRow blocks K h D group p).exteriorWidth team.val ≤ ∑ x, shared x p := by
    unfold TableRow.exteriorWidth
    split
    next test =>
      have hit : group p.val.1 = team ∨ group p.val.2 = team := by simpa [sharedRow,Fin.val_inj] using test.2
      rcases hit with left | right
      · calc
          _ = shared p.val.1 p := by simp [sharedRow,shared,left]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
      · calc
          _ = shared p.val.2 p := by simp [sharedRow,shared,right]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).exteriorWidth team.val
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (sum_congr rfl fun e _ => congrArg (fun r : TableRow => r.exteriorWidth team.val) (atOrdinal ..))
    _ = (∑ i, (dataRow owner data[i.val]).exteriorWidth team.val) +
        ∑ p, (sharedRow blocks K h D group p).exteriorWidth team.val := Fintype.sum_sum_type f
    _ ≤ (∑ i, (sent i+(∑ x, recv x i))) + ∑ p, ∑ x, shared x p :=
      Nat.add_le_add (sum_le_sum fun i _ => chargeData i) (sum_le_sum fun p _ => chargeShared p)
    _ = (∑ i, sent i) + ∑ x, ((∑ p, shared x p) + ∑ i, recv x i) := by
      rw [sum_add_distrib,sum_comm (f := fun i x => recv x i),sum_comm (f := fun p x => shared x p),sum_add_distrib]
      omega
    _ = _ := by
      rw [sends]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hit : group x = team <;> simp [shared,recv,SharedRows.incident,hit]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteWrittenVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical GroupWeights RoutingISA RoutingISA.Transmission TeamContraction Packing.Directory

/-- A populated private row comes from an occupied block of the reserved processor tails.
A live row comes from the enumerated team in its candidate index. -/
theorem populated_sender (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (r : Row) (populated : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,pos⟩ := (d.mem_directory_iff pp lp r).mp populated
  by_cases branch : i < 2*d.entries
  · simp only [Packing.Directory.Layout.row,ite_eq_left branch] at pos ⊢
    let start := (i/2)*d.description
    let proc := start/(d.literal/2)+i%2
    let part := slice start d.description (d.literal/2) (i%2)
    change 0 < part.2 at pos
    have bit := (mem_slice_iff start d.description (d.literal/2) (i%2) part.1).mp
      (show part.1 ≤ part.1 ∧ part.1 < part.1+part.2 by omega)
    have entry : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    have high : start+d.description ≤ d.entries*d.description := by
      rw [show start+d.description = (i/2+1)*d.description by simp [start,Nat.add_mul]]
      exact Nat.mul_le_mul_right _ entry
    have lt : proc*(d.literal/2) < d.teams*d.processors*(d.literal/2) :=
      lt_of_le_of_lt bit.2.2.1 (lt_of_lt_of_le bit.2.1 (high.trans storage))
    exact (Nat.div_lt_iff_lt_mul processors).mpr (Nat.lt_of_mul_lt_mul_right lt)
  · simp only [Packing.Directory.Layout.row,ite_eq_right branch,Packing.Directory.Layout.liveRow] at ⊢
    apply (Nat.div_lt_iff_lt_mul processors).mpr
    apply (Nat.div_lt_iff_lt_mul fields).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (d.literal/d.block+1))).mpr
    change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
    change i-2*d.entries < d.teams*d.processors*d.fields*(d.literal/d.block+2)
    omega

/-- The aggregate group histogram dominates the scheduler's unscaled sum of widths.
This remains true for shared lists whose two symbol owners are the same team. -/
theorem widths_le_weights {A : Type*} [Fintype A] {l : GroupWeights.Layout} {mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ} (image : PhysicalImage l mem blocks b K h D label recv width) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) ≤
      ∑ i ∈ Finset.range l.groups, l.weight mem i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hist := Finset.sum_le_sum (s := Finset.univ) (f := fun s : Fin l.groups =>
    SharedRows.incident blocks K h D s + SharedRows.dataAt (label ∘ recv) width D.1 s)
    (g := fun s => l.weight mem s.val) (fun s _ => by
      rw [image.weight_eq_groupWords s,SharedRows.groupWords,dite_eq_left s.isLt,TeamNative.scaledWeight]
      simp only [Fin.eta]
      omega)
  rw [Finset.sum_add_distrib,SharedRows.sum_incident,SharedRows.sum_dataAt] at hist
  omega

/-- The native aggregate guard provides word room for the scheduler's exact
width sum at the returned team schedule. -/
theorem widths_fit_of_guard {A : Type*} [Fintype A] {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) < 2^w :=
  lt_of_le_of_lt ((widths_le_weights image).trans ((schedule.passes_iff X).mp guard).2) room

/-- The allocated word envelope for the native budget test includes its aggregate cap. -/
theorem budgetLimit_fit {budget : TeamBudget.Layout} {frame w : ℕ} (fit : budget.Fits frame w) :
    budget.totalLimit < 2^w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) fit.allScaled

/-- A genuine populated directory and checked physical group histogram furnish all
label and aggregate bounds consumed by the native router. -/
theorem rowsFit_of_schedule {l : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (owners : ℕ → Fin (t.r+1)) (group : Fin l.groups → Fin (t.r+1))
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w)
    (volume : (∑ i : Fin (d.directory pp lp).length, (d.directory pp lp)[i.val].width) = ∑ a, width a)
    (tab : TableLayout) (count : tab.count = (d.directory pp lp).length+l.groups.choose 2)
    (teams : t.r+1 = tab.teams) (sources : d.teams = t.r+1) :
    tab.RowsFit w (combinedRow (d.directory pp lp) owners blocks K h D group) := by
  apply rowsFit _ _ _ _ _ _ _ tab count teams
  · intro i
    rw [← sources]
    exact populated_sender d pp lp processors fields storage _ (List.getElem_mem i.isLt)
  · rw [volume]
    exact widths_fit_of_guard image schedule guard room

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteIncidentCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- At any team the real data and shared table has at most its outgoing literal
allocation plus one checked load of incident shared and incoming bits. -/
theorem table_exterior_le (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (block : 0 < dir.block)
    (X : ℕ) (team : Fin (teams.r+1)) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2),
      (combinedRow data owner blocks K h decl group i).exteriorWidth team.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  rw [← Fin.sum_univ_eq_sum_range]
  have bound := incident_le data owner blocks K h decl group (fun j => label (recv (order j)) decl.1) cells team
  apply bound.trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp team.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes decl.1]
  exact charge_le_teamLimit sched image group owners team X cap

/-- The successful native budget check, the literal source layout and the
rounded link scale furnish the capacity required by every physical scheduler
pair, using the actual published data and strict-row table. -/
theorem capacity_of_budget_return {α ξ : ℝ} {n w : ℕ}
    (calibrated : FitsLinksAt α ξ n) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Bank w) (m : Memory w) (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (f : BroadcastFrame)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (proc_eq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α n)
    (teamRoom : (tab.teams : ℝ) ≤ (n:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(n:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams n) :
    let X := TeamScales.exterior ξ f.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows → budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es t mt}, Runs pub mac TeamBudget.check regs m es t mt →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix rows) u v +
        Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro X budget rows fitted guardFields guardFit es t mt run
  apply calibrated tab rows (fun i hi => (fitted.labels i hi).2) hR f (proc_eq ▸ procs) teamRoom headerRoom link
  intro u
  let j : Fin (teams.r+1) := Fin.cast teamCount.symm u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget regs m guardFields guardFit run j
  have amount := table_exterior_le sched image dir pp lp order sizes owner group cells owners procs fields block X j cap
  have source : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*(f.processors*TeamScales.literal α n) :=
    Nat.mul_le_mul (by omega) (proc_eq ▸ Nat.mul_le_mul_left dir.processors literal)
  rw [total]
  exact amount.trans (Nat.add_le_add_right source _)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing

variable {w d : ℕ} {P : Pins.Layout}

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

variable {w : ℕ}

/-- Only the five indicated addresses are needed when a later native pass overwrites other core fields. -/
theorem TablePointers.transfer {tab : TableLayout} {m m' : ℕ → ℕ} (p : TablePointers tab m)
    (keep : ∀ j ∈ [12,16,17,18,20], m' (tab.frame+j) = m (tab.frame+j)) : TablePointers tab m' :=
  ⟨(keep 12 (by decide)).trans p.records,(keep 16 (by decide)).trans p.widths,
    (keep 17 (by decide)).trans p.offsets,(keep 18 (by decide)).trans p.used,(keep 20 (by decide)).trans p.ordinals⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteNativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- All seven descriptor words fit. The team number and width are original machine words;
the new source and destination addresses have already been checked by the data writer. -/
theorem DataReady.record_fitted {m : Memory w} (ok : DataReady pub m) (i : ℕ)
    (hi : i < (DataWriter.layout (readings pub) (readings m)).count) (raw : Row)
    (atRow : DataWriter.demandAt (readings m) ((DataWriter.layout (readings pub) (readings m)).input+i*7) = raw) :
    ∀ x ∈ DataWriter.record (DataWriter.layout (readings pub) (readings m)) (readings m) raw, x < 2^w := by
  let d := DataWriter.layout (readings pub) (readings m)
  have fit := ok.rows i hi
  have dest := fit.destination
  have src := fit.source
  have lt (z : ℕ) : readings m z < 2^w := (m z).isLt
  have one : 1 < 2^w := by have := ok.frame; omega
  subst raw
  intro x hx
  simp only [DataWriter.record,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one
  · exact lt _
  · exact lt _
  · exact lt _
  · exact src
  · omega
  · exact dest

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}
local notation "items" => D.directory pp lp
local notation "count" => g.dataCount+g.groups.choose 2
local notation "table" => ar.table frame (g.dataCount+g.groups.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner blocks K h decl group

/-- The actual seven-word writers determine both the common scheduler records and
the full cell placement read later by the evaluator's routing pass. -/
theorem WriterHistory.placed (H : WriterHistory n bits pub mac r m es t mt)
    (demand : DemandInput ar D pp lp owner pub H.dataInput)
    (base : (pub 0).val = frame) (gFrame : g.frame = frame) (gRecords : g.records = ar.records)
    (gCount : g.dataCount = (items).length) (gBanks : g.banks = ar.pairBase)
    (gStride : g.stride = ar.pairStride) (gGroups : g.groups = ar.header.d)
    (enough : 2 < ar.teams) (frameLow : frame+31 ≤ ar.records) (countFit : count ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (fields : g.Fields (readings H.sharedInput)) (fitted : g.Fits w (readings H.sharedInput))
    (symbols : SymbolFrame g (readings H.sharedInput) blocks K h decl group)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (cellRoom : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride)
    (procs : D.processors = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.processors)
    (literal : D.literal = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.literal)
    (inputLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.processors*p.stride ≤ ar.pairBase)
    (subLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.ibase+p.count ≤ ar.pairBase) :
    let emit := DataWriter.layout (readings pub) (readings H.dataInput)
    g.Emitted (readings H.sharedInput) (readings mt) ∧ (table).recordsMatch row (readings mt) ∧
      WrittenPlacement table row mt pub D pp lp (fun c => (owner c).val) ar.cellBank ar.cellStride emit.pins := by
  intro emit
  have im := H.dataImage demand.ready
  have shared := (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fitted (base.trans gFrame.symm) fields).asTest
    (by decide)).sound H.sharedRun).2
  refine ⟨shared,?_⟩
  rw [im] at shared fitted symbols
  have fr := gFrame.trans base.symm
  have output := gRecords.trans demand.records.symm
  have sched : (table).records = emit.output := demand.records.symm
  have prefixCount := gCount.trans demand.count
  have sep : (pub 0).val+13 < emit.output := by rw [base,demand.records]; omega
  have recFit (i : Fin (items).length) := demand.ready.record_fitted i.val (demand.count ▸ i.isLt) (items)[i.val] (demand.raw i)
  have allocated := ar.table_allocated enough frameLow countFit arenaFit
  have bounds := ar.bank_bounds frame count w emit.pins countFit inputLow subLow arenaFit.le
  have pairLow : ar.pairBase ≤ ar.cellBank := (Nat.le_add_right ..).trans bounds.1
  have pairFit : g.banks+g.stride*g.groups^2 ≤ 2^w := by
    rw [gBanks,gStride,gGroups]
    exact bounds.1.trans ((Nat.le_add_right ..).trans bounds.2.1)
  have hw : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have high := demand.ready.frame
    have tiny : 2^w = 1 := by simp [hz]
    omega
  constructor
  · exact RouteRecords.recordsMatch_of_writers (D.directory pp lp) owner blocks K h decl group table g emit pub H.dataInput (readings mt) shared symbols fr output sched
      prefixCount demand.count rfl (.inl sep) demand.raw recFit (fun i => (demand.cells i).1)
  · apply WrittenPlacement.of_disjoint_writers pub allocated.1 emit g shared fitted fr output sched prefixCount D pp lp
      (fun c => (owner c).val) ar.cellBank ar.cellStride demand.count rfl (.inl sep) demand.raw recFit demand.cells
      placement bound cellRoom hw procs literal (inputLow.trans pairLow) (subLow.trans pairLow) (allocated.2.trans pairLow)
    · exact Or.inr (by simpa only [gBanks,gStride,gGroups] using bounds.1)
    · exact bounds.2.1
    · exact gBanks.symm ▸ bounds.2.2
    · exact pairFit

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteWriterReadback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA.Transmission PackedHistoryCircuit

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The secondary header and all earlier allocations are before the first emitted transmission record. -/
theorem secondary_le_records (ar : CubeArena.Layout) : ar.header.header ≤ ar.records := by
  obtain ⟨start,_,_,_,_,_,power,gap,groups,totals,owners,pairs,host⟩ := ar.group_order
  exact start.trans (power.trans ((Nat.le_add_right ..).trans (gap.trans (groups.trans (totals.trans
    (owners.trans (pairs.trans host)))))))

/-- The public writer return preserves the processor tape, substituted input, and seven transfer
parameters. Its final count comes from the shared appender, while the five scheduler pointers
come from the pinned ordinary boot frame. -/
theorem WriterHistory.routeSources (H : WriterHistory n bits pub mac r m es t mt) (ar : CubeArena.Layout)
    (frame axis num : ℕ) (ok : DataReady pub H.dataInput) (base : (pub 0).val = frame)
    (output : (DataWriter.layout (readings pub) (readings H.dataInput)).output = ar.records)
    (emit : (ar.sharedRows frame axis num).Emitted (readings H.sharedInput) (readings mt))
    (low : frame+112 ≤ ar.header.header) (prior : ∀ x < ar.header.header, H.dataInput x = m x)
    (pins : Pins.Layout) (f : BroadcastFrame) (F : Pins.ProcessorFields pins) (guess : ℕ → Bool)
    (teams : f.teams = ar.teams) (inputRoom : F.header.length ≤ frame)
    (pinRoom : frame+13 < pins.ibase ∧ pins.ibase+pins.count ≤ ar.header.header)
    (sources : ProfileRouteInputs F f pub guess m)
    (pointers : TablePointers (ar.table frame (num+ar.header.d.choose 2)) (readings m)) :
    (ar.table frame (num+ar.header.d.choose 2)).frameFields (readings mt) ∧ ProfileRouteInputs F f pub guess mt := by
  let g := ar.sharedRows frame axis num
  let tab := ar.table frame (num+ar.header.d.choose 2)
  have image := H.dataImage ok
  rw [image] at emit
  have keep (x : ℕ) (hx : x < ar.header.header) (field : x ≠ frame+13) : mt x = m x := by
    have h₁ := CubeArena.emitted_before_records _ pub H.dataInput emit base.symm output.symm x
      (output.symm ▸ hx.trans_le (secondary_le_records ar)) (base.symm ▸ field)
    exact (Fin.ext h₁).trans (prior x hx)
  have fixed (k : ℕ) (hk : k < 112) (hne : k ≠ 13) : mt (frame+k) = m (frame+k) :=
    keep _ ((Nat.add_lt_add_left hk _).trans_le low) (by omega)
  have final := sources.congr (fun x hx => keep x (by omega) (by omega))
    (fun j hj => keep _ (by omega) (by omega)) (fun j hj => by rw [base]; apply fixed <;> simp at hj <;> omega)
  have ptr := pointers.transfer (fun j hj => by
    change readings mt (frame+j) = readings m (frame+j)
    apply congrArg Fin.val
    apply fixed <;> simp at hj <;> omega)
  have teamAt : readings mt (frame+1) = ar.teams := base ▸ final.broadcast.2.1.trans teams
  have countAt : readings mt (frame+13) = num+ar.header.d.choose 2 := emit.count
  exact ⟨⟨teamAt,ptr.records,countAt,ptr.widths,ptr.offsets,ptr.used,ptr.ordinals⟩,final⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePreparedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The group schedule's real consecutive writer returns populate a single common routing
table. Both data and shared records, every assigned receiving bank, the transfer operands,
and every original and substituted input word are certified on the returned memories. -/
theorem SharedRoutePrepared.of_scheduled_writers
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (demand : ∀ u, DemandInput ar D pp lp owner (pub u) (H u).dataInput)
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (prior : ∀ u x, x < ar.header.header → (H u).dataInput x = initial u x)
    (ptr : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputLow : ∀ u, ((PF) u).header.length ≤ frame)
    (subLow : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    (fields : ∀ u, (sharedLayout).Fields (readings (H u).sharedInput))
    (fitted : ∀ u, (sharedLayout).Fits w (readings (H u).sharedInput))
    (symbols : ∀ u, SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group)
    (pins : ∀ u, (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = (PL) u)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧ (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) := by
  have below := secondary_le_records ar
  have fr : frame+31 ≤ ar.records := by omega
  have allocated := ar.table_allocated enough fr space arenaFit
  have recLow : ar.records ≤ ar.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  have pack (u : Fin (R+1)) := by
    let d := DataWriter.layout (readings (pub u)) (readings (H u).dataInput)
    have dp : D.processors = d.pins.processors := by rw [show d.pins = _ from pins u]; exact processors
    have dl : D.literal = d.pins.literal := by rw [show d.pins = _ from pins u]; exact literal
    have inp : d.pins.processors*d.pins.stride ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      have fit := (frameFit u).input
      have stride : ((PL) u).stride = ((BF) u).stride := by
        dsimp [Wiring.pinLayout,Wiring.transferFrame,Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride]
        omega
      rw [stride]
      exact fit.trans ((base u).symm ▸ ((Nat.le_add_right ..).trans (fr.trans recLow)))
    have sub : d.pins.ibase+d.pins.count ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      exact (subLow u).2.trans (below.trans recLow)
    exact (H u).placed (ar := ar) (g := sharedLayout) (decl := decl) (demand u) (base u) rfl rfl rfl rfl rfl rfl
      enough fr space arenaFit (fields u) (fitted u) (symbols u) cell id width placement bounds slabs dp dl inp sub
  have source (u : Fin (R+1)) := (H u).routeSources ar frame decl.1.val entries (demand u).ready (base u)
    (demand u).records (pack u).1 low (prior u) ((PL) u) ((BF) u) ((PF) u) (guess u) teamCount (inputLow u)
    (subLow u) (sources u) (ptr u)
  refine ⟨⟨teamCount,widths,allocated.1,TableLayout.reserve_ordered fr space,rowFit,base,
    fun u => (source u).1,fun u => (pack u).2.1,fun u => (source u).2.broadcast,frameFit,capacity,
    fun u => (source u).2.physical,fun u => (inputLow u).trans ((Nat.le_add_right ..).trans fr),
    fun u => ?_,fun u => (source u).2.substituted,fun u => (subLow u).2.trans below⟩,fun u => ⟨(H u).runs,(pack u).1⟩⟩
  have pinEq : (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = G.pinLayout u (ib u) (hb u) (sb u) := pins u
  rw [← pinEq]
  exact (pack u).2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepCoupling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- An actual ordinary return on an empty private tape is the unique return
from that state, even when the interpreter contains dormant choice opcodes. -/
theorem return_eq_of_empty {c : Code} {s m} (native : c.nativeOnly=true) (p r : Returns c pub mac s m)
    (noBits : p.val.1.flatMap TeamRAM.Event.choices=[]) : p=r := by
  have same := DiagonalResidueRAM.unique_returns (c.program_tag_native native) p.property r.property
    (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [noBits])
  exact Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteNativeGuardInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

/-- Renumber the finite data inventory while retaining each receiving cell and width. -/
theorem PhysicalImage.comp {l : Layout} {orig : ℕ → ℕ} {n blocks b K h : ℕ} {decl : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {A B : Type*} [Fintype A] [Fintype B]
    {recv : A → Fin l.cells} {width : A → ℕ} (im : PhysicalImage l orig blocks b K h decl label recv width)
    (order : B ≃ A) : PhysicalImage l orig blocks b K h decl label (recv ∘ order) (width ∘ order) :=
  { im with demands := fun c => (im.demands c).trans (order.sum_comp (fun i => if recv i=c then width i else 0)).symm }

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset

/-- The real compact data directory, decoded header and label-prefix run construct every numerical
and state input required by the table capacity theorem. In particular, the receiving owner is
read at the actual published cell of each positive-width source row. -/
theorem native_guard_inventory {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame) (a : CubeArena.Layout)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (m : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) (rows : List Packing.Directory.Row) (selected : Memory w) {es mid}
    (labelRun : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) rawDecl.1)
    let D : LengthDeclaration a.n a.header.d := ⟨axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j)⟩
    let dir := LabelIndex.layout frame (readings m)
    let wl := weightLayout a frame axis.val
    let tl := teamLayout a R
    let orig := powerHeaderImage a f.dst (readings selected)
    let group := fun g : Fin a.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := a.receivingOwner frame axis R orig
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → declarationInRange rawDecl →
      (∑ i ∈ range a.header.d, wl.weight orig i) < 2^w → dir.deliveryCount=rows.length →
      (∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings m) i.val=(rows[i.val].cell,rows[i.val].width)) →
      ∃ (label : Fin a.cells → Label (a.n+1) a.header.d) (recv : Fin rows.length → Fin a.cells),
        PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv (fun i => rows[i.val].width) ∧
        CheckedFrame wl tl orig w X ∧ (∀ i : Fin rows.length, (recv i).val=rows[i.val].cell ∧
          owner rows[i.val].cell=group (label (recv i) axis)) ∧
        ∀ {t mt fs}, Runs pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m fs t mt →
          ScheduleResult wl tl orig (readings mt) ∧ ∀ x : Fin a.header.d, readings mt (a.ownerBase+x.val)=(group x).val := by
  intro frame raw physical ext axis D dir wl tl orig group owner pins shape low copied positive blocks bank fit labels cells
    teams reserved budget million scaled valid mass rowCount cols
  have axisEq : axis.val=readCode (a.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
  obtain ⟨tr,t,ms,first,_,atLabel,kept,seven⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell
    mac reg m G claims pad rawDecl R X pins shape low copied positive blocks bank fit labels cells teams reserved budget million scaled
  have terminal := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  have preserved := (kept (frame+11) (by have := header_le_publicBase a; omega)).trans cells
  have actualMass : (∑ i ∈ range a.header.d, (weightLayout a frame (readCode (a.n+1) rawDecl.1)).weight orig i) < 2^w := by
    rw [← axisEq]
    exact mass
  have setup := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac t selected G claims pad rawDecl
    R X atLabel shape low copied preserved teams reserved budget positive blocks bank fit million scaled valid actualMass
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad rawDecl atLabel shape low copied
    positive blocks bank fit
  obtain ⟨_,out,mout,_,_,decoded⟩ := boot.complete valid
  have alphaFit : a.alphabet < 2^w := by
    have large : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive labels.endpoints a.n
  let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm labels.endpoints
  let order := finCongr rowCount.symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have image : PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv size :=
    groupImage_pinned pub mac f a old fresh G.length gates outputs width off ell reg m pins labelRun labels fit alphaFit
      cells positive axis rawDecl (.ofWords out mout) decoded
  have eqWidth : size ∘ order=fun i : Fin rows.length => rows[i.val].width := by
    funext i
    exact congrArg Prod.snd (cols i)
  have eqCell (i : Fin rows.length) : (recv (order i)).val=rows[i.val].cell := congrArg Prod.fst (cols i)
  refine ⟨label,recv ∘ order,eqWidth ▸ image.comp order,?_,?_,?_⟩
  · change CheckedFrame (weightLayout a frame axis.val) tl orig w X
    rw [axisEq]
    exact setup
  · intro i
    refine ⟨eqCell i,?_⟩
    change TeamNative.owner R (wl.weight orig) (wl.symbol orig rows[i.val].cell)=TeamNative.owner R (wl.weight orig) (label (recv (order i)) axis).val
    rw [← eqCell i,image.symbol_eq]
  · intro t' mt fs prefixRun
    obtain ⟨sched,scanner,_⟩ := ((seven (fun _ => actualMass)).sound prefixRun).2
    constructor
    · change ScheduleResult (weightLayout a frame axis.val) tl orig (readings mt)
      rw [axisEq]
      exact sched
    · intro x
      change readings mt (a.ownerBase+x.val)=(TeamNative.owner R ((weightLayout a frame axis.val).weight orig) x.val).val
      rw [axisEq]
      exact scanner.owners x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The native pre-scheduler certificate and the actual source words required by both
directions of the transmission theorem. All writer-entry fields come from the recovered histories. -/
theorem SharedRoutePrepared.of_complete_schedules
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams) (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧
        (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  have atWriter (u : Fin (R+1)) :
      (sharedLayout).Fields (readings (H u).sharedInput) ∧ (sharedLayout).Fits w (readings (H u).sharedInput) ∧
      SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    have eqn := (H u).dataImage (done u).emission.demand.ready
    rw [eqn,← base u]
    exact ⟨(done u).emission.sharedFields,(done u).emission.sharedFit,(done u).emission.symbols⟩
  obtain ⟨ready,rs⟩ := SharedRoutePrepared.of_scheduled_writers H (fun u => (done u).emission.demand)
    teamCount enough widths space arenaFit rowFit capacity low base (fun u => (done u).low) pointers sources inputRoom subRoom
    frameFit (fun u => (atWriter u).1) (fun u => (atWriter u).2.1) (fun u => (atWriter u).2.2)
    (fun u => (done u).emission.pinLayout) cell id width placement bounds slabs processors literal
  exact ⟨ready,fun u => ⟨(rs u).1,(rs u).2,(atWriter u).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteScheduledGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube VPVNP.BurstRAM

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The physical check runs on the same RAM that the group prefix returns. Its event
stream is a genuine chronological suffix of the group's public event stream. -/
theorem groupPrefix_budget_return (run : Runs pub mac (LocalRow.groupPrefix n bits) r m es t mt) :
    ∃ prior tail u, es = prior++tail ∧ Runs pub mac TeamBudget.check u mt tail t mt := by
  let first := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum]
  change Runs pub mac (.block (first++[GroupWeights.checkedSchedule])) r m es t mt at run
  obtain ⟨v,mv,fs,gs,h,_,group⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : first ≠ []) (by decide : [GroupWeights.checkedSchedule] ≠ [])).mp run)
  obtain ⟨u,mu,ds,hs,k,_,guard⟩ := Runs.seq_iff.mp group
  have back := guard.memory_eq_of_storeFree (by decide)
  subst mu
  exact ⟨fs++ds,hs,u,by rw [h,k,List.append_assoc],guard⟩

/-- The actual group, capacity check and directory continuation within a return of the entire schedule. -/
theorem WriterHistory.groupBudget (H : WriterHistory n bits pub mac r m es t mt) :
    ∃ v mv first rest u prior guard,
      H.prefixTrace = first++rest ∧ Runs pub mac (LocalRow.groupPrefix n bits) r m first v mv ∧
      first = prior++guard ∧ Runs pub mac TeamBudget.check u mv guard v mv ∧
      Runs pub mac (.seq CellBanks.install PairDirectory.directory) v mv rest H.dataRegs H.dataInput := by
  let ps := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  have split : Runs pub mac (.block (ps++[CellBanks.install,PairDirectory.directory])) r m H.prefixTrace H.dataRegs H.dataInput :=
    H.prefixRun
  obtain ⟨v,mv,fs,gs,whole,first,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : ps ≠ []) (by decide : [CellBanks.install,PairDirectory.directory] ≠ [])).mp split)
  obtain ⟨prev,guard,u,sub,pass⟩ := groupPrefix_budget_return (n := n) (bits := bits) first
  exact ⟨v,mv,fs,gs,u,prev,guard,whole,first,sub,pass,tail⟩

/-- Numeric room and the physical frame of the guard on the actual post-assignment memory. -/
theorem scheduled_budget_frame {l : GroupWeights.Layout} {team : TeamNative.Layout} {X : ℕ}
    {orig : ℕ → ℕ} (checked : GroupWeights.CheckedFrame l team orig w X)
    (assigned : GroupWeights.ScheduleResult l team orig (readings mt)) (base : (pub 0).val = l.frame) :
    let budget : TeamBudget.Layout := ⟨team.r+1,X,team.totals⟩
    budget.Fields (readings pub 0) (readings mt) ∧ budget.Fits (readings pub 0) w := by
  intro budget
  change budget.Fields (pub 0).val (readings mt) ∧ budget.Fits (pub 0).val w
  rw [base]
  have keep (j : ℕ) (hj : j ∈ [1,31,76]) : readings mt (l.frame+j) = orig (l.frame+j) :=
    assigned.other _ (checked.keepBudget j hj).1 (checked.keepBudget j hj).2.1 (checked.keepBudget j hj).2.2
  exact ⟨⟨(keep 1 (by decide)).trans checked.budgetFields.teams,(keep 31 (by decide)).trans checked.budgetFields.X₀,
    (keep 76 (by decide)).trans checked.budgetFields.totals⟩,checked.budgetFits⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCalibratedTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
variable {a blocks b K h w : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
variable {m mt : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual group guard in the native prefix bounds the total width of the physical records
and both directions of every routed link. No second execution of the guard is required. -/
theorem groupPrefix_table_room {α ξ : ℝ} {scale bits : ℕ} (calibrated : FitsLinksAt α ξ scale)
    (f : BroadcastFrame) (base : (pub 0).val = l.frame)
    (setup : GroupWeights.CheckedFrame l teams orig w (TeamScales.exterior ξ f.processors scale))
    (prefixRun : Runs pub mac (LocalRow.groupPrefix a bits) r m events t mt)
    (sched : GroupWeights.ScheduleResult l teams orig (readings mt))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width = width (order i))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ i : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (owners : ∀ x : Fin l.groups, readings mt (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (senders : dir.teams = teams.r+1)
    (storage : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (procEq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α scale)
    (teamRoom : (tab.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(scale:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams scale) :
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows ∧ ∀ u v, f.header+Routing.legLoad hR (tab.widthMatrix rows) u v+
      Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro rows
  obtain ⟨_,_,reg,_,guard⟩ := groupPrefix_budget_return prefixRun
  obtain ⟨inputs,fits⟩ := scheduled_budget_frame setup sched base
  let budget : TeamBudget.Layout := ⟨teams.r+1,TeamScales.exterior ξ f.processors scale,teams.totals⟩
  have passed := ((TeamBudget.check_test pub mac budget reg mt inputs fits).sound guard).1
  have volume : (∑ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width) = ∑ x, width x := by
    simp_rw [sizes]
    exact order.sum_comp width
  have good := rowsFit_of_schedule dir pp lp procs fields storage owner group image sched passed (budgetLimit_fit fits)
    volume tab total teamCount senders
  exact ⟨good,capacity_of_budget_return calibrated pub mac reg mt sched image dir pp lp order sizes owner group cells owners
    tab total teamCount hR f procs fields fields_le block procEq literal teamRoom headerRoom link good inputs fits guard⟩

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCalibratedPreparation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

theorem scheduledWire_fields {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    let L := scheduledWire tab row header teams enough fits
    L.header = header ∧ L.width = tableWidth tab row teams := by
  subst N
  exact ⟨rfl,rfl⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)
local notation "weights" => LocalRow.weightLayout ar frame (Fin.val (Prod.fst decl))
local notation "teamLayout" => LocalRow.teamLayout ar R

/-- Recover the true wire allocation and a joint pre-route certificate from the physical public
schedules. The actual budget guard supplies its capacity. -/
theorem calibrated_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t)
    (orig : ℕ → ℕ) {A : Type*} [Fintype A]
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : A → Fin ar.cells) (size : A → ℕ)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h decl label recv size)
    (setup : GroupWeights.CheckedFrame weights teamLayout orig w (TeamScales.exterior ξ r scale))
    (order : Fin entries ≃ A) (sizes : ∀ i : Fin entries, (D.directory pp lp)[i.val].width = size (order i))
    (cells : ∀ i : Fin entries, owner (D.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (sourceTeams : D.teams = R+1) (storage : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (procs : 0 < D.processors) (fields : 0 < D.fields) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link = TeamScales.link ξ ar.teams scale)
    (accepted : ∀ {v mv fs}, Runs (pub 0) (mac 0) (LocalRow.groupPrefix ar.n (Tally.selectorWidth ar.n ar.K ar.h))
      (startReg 0) (initial 0) fs v mv →
      GroupWeights.ScheduleResult weights teamLayout orig (readings mv) ∧
      ∀ x : Fin ar.header.d, readings mv (ar.ownerBase+x.val) = (group x).val) :
    ∃ L : WireLayout (R+1) r link, L.header = header ∧ L.width = tableWidth tab row teamCount ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  obtain ⟨v,mv,fs,_,_,_,_,_,run,_,_,_⟩ := (H 0).groupBudget
  obtain ⟨sched,owners⟩ := accepted run
  obtain ⟨rowFit,capacity⟩ := RouteRecords.groupPrefix_table_room calibrated ((BF) 0) (base 0) setup run sched image
    D pp lp order sizes owner group cells owners tab rfl teamCount enough sourceTeams storage procs fields fieldBound
    block processors literalRoom teamRoom headerRoom linkRoom
  have cap : ∀ x y, header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤ r*link := by
    intro x y
    rw [Nat.mul_comm r link]
    exact capacity x y
  let L := scheduledWire tab row header teamCount enough cap
  obtain ⟨length,wid⟩ := scheduledWire_fields tab row header teamCount enough cap
  have rooms (u : Fin (R+1)) (x y : Fin ar.teams) :
      L.header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤
        (G.transferFrame u L.header (dst u)).capacity := by
    rw [length]
    change _ ≤ link*r
    rw [Nat.mul_comm link r]
    exact cap x y
  have physical (u : Fin (R+1)) : ProfileRouteInputs ((PF) u) (G.transferFrame u L.header (dst u))
      (pub u) (guess u) (initial u) := length.symm ▸ sources u
  have fit (u : Fin (R+1)) : (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val := length.symm ▸ frameFit u
  obtain ⟨prepared,actual⟩ := SharedRoutePrepared.of_complete_schedules (wire := L) H done teamCount enough wid space
    arenaFit rowFit rooms low base pointers physical inputRoom subRoom fit cell id width placement bounds slabs processors literal
  exact ⟨L,length,wid,prepared,fun u => (actual u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteExteriorTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical Packing.Directory RoutingISA

/-- Equality of the native routing columns only requires equal receivers at cells present in the compact data list. -/
theorem combinedRow_congr {R a q : ℕ} {xs ys : List Row} {left right : ℕ → Fin (R+1)}
    (blocks K h : ℕ) (D : LengthDeclaration a q) {g g' : Fin q → Fin (R+1)}
    (data : xs=ys) (hosts : ∀ i : Fin xs.length, left xs[i.val].cell=right xs[i.val].cell) (groups : g=g') :
    combinedRow xs left blocks K h D g = combinedRow ys right blocks K h D g' := by
  subst ys
  subst g'
  funext k
  unfold combinedRow
  split
  · rename_i hk
    cases e : (ordinal xs.length q).symm ⟨k,hk⟩ with
    | inl i => simp only [Sum.elim_inl,dataRow,hosts i]
    | inr p => rfl
  · rfl

end Cube.RouteRecords

namespace Routing.WireLayout

end Routing.WireLayout

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube BorderVNP.Cube.Physical Packing.Directory

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

/-- Bind the table's size, every receiving cell, the group histogram, its scaled guard, and the link
capacities to the real pre-scheduling word image at team zero. The canonical receipts of all teams
come from their actual eleven-stage returns. The only preliminary wire parameter is the length of
the common header. -/
theorem pinned_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (teamCount : R+1=ar.teams) (enough : 2 < ar.teams) (space : entries+ar.header.d.choose 2 ≤ ar.maxRows)
    (arenaFit : ar.stop < 2^w) (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val=frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0=Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (procs : 0 < D.processors) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link=TeamScales.link ξ ar.teams scale)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (profile : List Bool) (claims : List (List Bool))
    (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap) (selected : Memory w) {fs reg}
    (labelRun : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) fs reg selected) :
    let f := (BF) 0
    let raw := padded (spelling (profile++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh profile.length gates outputs bitWidth w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let fields := jointFields (ar.extension old) fresh profile.length gates outputs bitWidth off ell
      ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) rawDecl.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (rawDecl.2 p j)⟩
    let orig := powerHeaderImage ar f.dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun g : Fin ar.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := ar.receivingOwner frame axis R orig
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    BootPins (pub 0) f fields raw (initial 0) → ar.header=physical → f.dst+raw.length ≤ ar.header.header →
      0 < ar.header.d → 0 < ar.header.blocks → 0 < bankWidth ar.n ar.b ar.h ar.K ar.s →
      LabelPrefixFits frame w (readings (initial 0)) → readings (initial 0) (frame+11)=ar.cells →
      (old 0).val=TeamScales.exterior ξ r scale → 1000000 < 2^w → 1000000*TeamScales.exterior ξ r scale*(R+1) < 2^w →
      declarationInRange rawDecl → 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w →
      (∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
      ∃ L : WireLayout (R+1) r link, L.header=header ∧ L.width=tableWidth tab row teamCount ∧
        SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
        ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
          SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro f raw physical fields axis decl orig wl group owner g row pins shape copied groups blocks stride fit cellCount
    budget million scaled valid rawRoom done
  have columns := P.guard_columns arenaFit
  dsimp only at columns
  rw [← published] at columns
  have rawMass := P.raw_histogram_room f old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    profile claims pad rawDecl
  dsimp only at rawMass
  rw [← published,base 0] at rawMass
  have mass : (∑ i ∈ Finset.range ar.header.d, wl.weight orig i) < 2^w := by
    change (∑ i ∈ Finset.range ar.header.d, (weightLayout ar frame axis.val).weight orig i) < 2^w
    have axisEq : axis.val=readCode (ar.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
    rw [axisEq]
    exact rawMass pins shape low copied groups blocks stride arenaFit fit cellCount procs block fieldBound rawRoom labelRun valid
  have native := native_guard_inventory (pub 0) f ar old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    (initial 0) profile claims pad rawDecl R (TeamScales.exterior ξ r scale) (D.directory pp lp) selected labelRun
  dsimp only at native
  rw [base 0] at native columns
  obtain ⟨label,recv,image,setup,cells,accepted⟩ := native pins shape low copied groups blocks stride arenaFit fit
    cellCount rfl teamCount.symm budget million scaled valid mass columns.1 columns.2
  exact calibrated_sharedRoutePrepared calibrated H done teamCount enough space arenaFit low base pointers sources
    inputRoom subRoom frameFit cell id widths P.placement P.destinations P.slabs processors literal orig label recv
    (fun j : Fin entries => (D.directory pp lp)[j.val].width) image setup (Equiv.refl _) (fun _ => rfl)
    (fun i => (cells i).2) sourceTeams P.tailRoom procs P.fields fieldBound block literalRoom teamRoom headerRoom linkRoom accepted

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepWriterFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction

variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- Each deterministic writer introduces zero choices; the entire schedule
shares the actual silent epoch's choice stream. -/
theorem returnedSchedule_empty (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]) :
    (returnedSchedule epoch directory W).val.1.flatMap TeamRAM.Event.choices=[] := by
  have data := Pins.noChoices directory.property (by decide)
  have groups := Pins.noChoices W.runs (OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.groups_deterministic ..)
  simp only [returnedSchedule,List.flatMap_append,empty,data,groups,List.append_nil]

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)

local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- The genuine signed raw-input certificate and selected route scale yield the
per-exterior layout required by the signed preparation frame. In particular its
link-capacity bounds are computed from the actual returned label memory of team zero. -/
theorem signed_calibrated_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    (∀ u,ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link,L.header=header ∧ L.width=tableWidth tab row room.teamArena.symm ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
        SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro axis decl input wl group owner g row done
  apply pinned_sharedRoutePrepared fit.links H room.teamArena.symm fit.teams (fit.tables pp lp).1 fit.ceiling
    fit.frameBefore base pointers sources inputRoom subRoom frameFit cell id widths slotted dest P published
    processors literal sourceTeams room.processors room.fields room.payload literalRoom fit.teamBound headerRoom
    fit.physicalLink old fresh gates outputs bitWidth off ell profile claims pad word selected label
  · rw [published]; exact room.boot
  · exact room.geometry
  · exact room.copied
  · exact Nat.zero_lt_of_lt room.alphabet
  · exact room.blocks
  · exact room.bank
  · rw [published,←base 0]; exact room.labels
  · rw [published,←base 0]; exact room.cells
  · exact room.budget
  · exact room.million
  · exact room.scaled
  · exact valid
  · exact room.rawSpace
  · exact done

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedReferenceCalibration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- At a genuine reference return, use the geometric owner function on all valid physical cells.
The calibration follows the populated directory, so its capacity and word bounds extend to
this common representation, including headers with zero-width live rows. -/
theorem signed_reference_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (representative : ℕ → Fin (R+1)) (groups : Fin ar.header.d → Fin (R+1))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
        let row := RouteRecords.combinedRow (D.directory pp lp) representative ar.header.blocks ar.K ar.h decl groups
    (∀ c : Fin ar.cells, owner c.val=representative c.val) → group=groups →
    (∀ u, ReturnedWriters ar D pp lp representative decl groups ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link, L.header=header ∧
      SharedRoutePrepared G pin ext L D pp lp representative ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess := by
  intro axis decl input wl group owner row owners groupEq done
  have physical (u : Fin (R+1)) : ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u) :=
    (done u).congr_tables rfl P.placement P.destinations (fun c hc => (owners ⟨c,hc⟩).symm) groupEq.symm
  obtain ⟨L,head,_,prepared,_⟩ := signed_calibrated_writer_layout fit H base pointers sources inputRoom subRoom frameFit cell id
    widths slotted dest P published processors literal sourceTeams literalRoom headerRoom old fresh gates outputs bitWidth
    off ell controls profile claims pad word room valid selected label physical
  let physicalRow := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
  have eqn : physicalRow = row := RouteRecords.combinedRow_congr _ _ _ _ rfl
    (fun i => owners ⟨_,BankPlacement.populated_cell_lt P.placement P.destinations i⟩) groupEq
  dsimp only [physicalRow,row] at eqn
  refine ⟨L,head,?_⟩
  apply (SharedRoutePrepared.of_complete_schedules (wire:=L) H done room.teamArena.symm fit.teams
    (by rw [←eqn]; exact prepared.widths)
    (fit.tables pp lp).1 fit.ceiling (by rw [←eqn]; exact prepared.rowFit)
    (by rw [←eqn]; exact prepared.capacity) fit.frameBefore base pointers ?_ inputRoom subRoom
    ?_ cell id widths P.placement P.destinations P.slabs processors literal).1
  · simpa only [head] using sources
  · simpa only [head] using frameFit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointCalibratedFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "digits" => fun i => Pins.extendGuess (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h declared group

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- Calibrate the wire layout from the lead team's actual publication. The other
teams use their own returned row writers at their substituted pins. The shared
route is ready on the literal visit RAM and its entire profile trace is retained. -/
theorem joint_calibrated_front
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owner declared group (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word) :
    ∃ wire : WireLayout (R+1) r link, wire.header=hdr ∧
      SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub
        (fun u => (vst(u)).profile.val.2.2)
        (fun u => (args u).dst) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) digits ∧
      ∀ u, (vst(u)).profile.val.2=((W u).endReg,(W u).out) ∧
        (vst(u)).profile.val.1=(epoch u).val.1++((published u).val.1++(W u).events) := by
  have scan := funext scanState
  subst atWriter
  let label := (W 0).labeling
  obtain ⟨wire,head,prepared⟩ := signed_reference_writer_layout (G:=G) (pin:=pin) (ext:=ext) (header:=hdr)
    (ib:=fun u => (args u).ibase) (hb:=fun u => (args u).hbase) (sb:=fun u => (args u).starbase)
    (dst:=fun u => (args u).dst) (guess:=digits) fit (fun u => (W u).history) base pointers
    (fun u => headers u ▸ sources u) (fun u => ((inputSize u).trans (base u)).le) subRoom
    (fun u => headers u ▸ frameFit u) cell key widths mid raw writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word (headers 0 ▸ room) owner group
    valid label.val.2.2 label.property (fun c => by rw [←base 0]; exact (W 0).owners c)
    (by funext j; rw [←base 0]; exact (W 0).groups j) (fun u => (W u).done)
  have same (u : Fin (R+1)) := SignedPrep.return_eq_of_empty (pub u) (lib(u)) (OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.schedule_native ..)
    (SignedPrep.returnedSchedule (epoch u) (published u) (W u).history) (vst(u)).profile
    (SignedPrep.returnedSchedule_empty (epoch u) (published u) (W u).history (empty u))
  have states (u : Fin (R+1)) : (vst(u)).profile.val.2=((W u).endReg,(W u).out) :=
    congrArg (fun p => p.val.2) (same u).symm
  have ram := funext fun u => congrArg Prod.snd (states u)
  refine ⟨wire,head,ram ▸ prepared,fun u => ⟨states u,?_⟩⟩
  exact congrArg (fun p => p.val.1) (same u).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.BootedPinStart.joint_calibrated_front := @OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.BootedPinStart.joint_calibrated_front
