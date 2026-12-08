-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.ChosenReader.deployed_joint_prefix_early
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T22:23:05.85543+00:00
-- url     : https://prove2.me/submissions/ad4945c4-d20c-4a86-85ab-31896b7b1a12

import Mathlib
import Definitions.hex_76.hex_ce.Def_BorderPrefix433D08
import Theorems.hex_33.hex_79.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_signed_raw_writer_input
import Theorems.hex_59.hex_7a.Thm_OAI_Computability_BorderVNP_TeamContraction_ProcessorSlots_BootedPinStart_early_on_joint_prefix
import Theorems.hex_a1.hex_a4.Thm_OAI_Computability_BorderVNP_TeamContraction_ProcessorSlots_BootedPinStart_joint_calibrated_front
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

end Cube.GroupWeights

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

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSiteMacro
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- The genuine library read by the signed processor coincides at every instruction
slot with the installed compact macro evaluator. -/
theorem siteLibrary_installed {w : ℕ} (gen : Fragment IO) (n : ℕ) :
    TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n) =
      install gen n (TeamSiteEvents.macros (siteLibrary gen) (nativeClock n)) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [install,Function.update_self]
    rfl
  · rw [install,Function.update_of_ne h]

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

local notation "rows₀" => rows N cell edgeID portID dir old live gap

/-- Every typed receiver is precisely the cell on the published seven-word row. -/
theorem receiver_val (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) :
    (receiver N cell edgeID portID dir old live gap bounds i).val = rows₀[i.val].cell := by
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  let raw := dir.rawBit pp lp lane
  let dest := dir.destinationKey pp lp bounds raw
  have h := (dir.destinationKey_placement pp lp bounds raw).1
  exact (h.trans (congrArg Prod.fst (keyPair N cell edgeID portID dir old live gap dest.1))).symm.trans
    (congrArg Directory.Row.cell (dir.populatedRow pp lp i)).symm

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j, bits (live j) = dir.block)

/-- The reference-bank keys are exactly the original metadata ordinal and
the actual supplied-port ordinal used by the native writer. -/
theorem referenceBank_key (j : dir.DestinationKey) :
    (referenceBank N cell edges ports dir old live gap width).key j =
      j.elim Sum.inr (fun z => Sum.inl (Sum.inl (suppliedPort N cell (live z)))) := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockFiniteIncidence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory

set_option maxHeartbeats 900000 in
theorem endpointWidths_le {n q R : ℕ} (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration n q) (group : Fin q → Fin (R+1)) (recv : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell=group (recv i)) (u : Fin (R+1)) :
    (∑ i ∈ range (data.length+q.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (data.map (fun r => if r.team=u.val then r.width else 0)).sum +
      ∑ x : Fin q, if group x=u then SharedRows.incident blocks K h D x+
        (∑ j : Fin data.length, if recv j=x then data[j.val].width else 0) else 0 := by
  let sent (j : Fin data.length) := if data[j.val].team=u.val then data[j.val].width else 0
  let received (j : Fin data.length) (x : Fin q) := if group x=u ∧ recv j=x then data[j.val].width else 0
  let shared (p : Symbols q) (x : Fin q) := if group x=u ∧ (x=p.val.1 ∨ x=p.val.2) then SharedRows.reserved blocks K h D p else 0
  have d (j : Fin data.length) : endpointWidth (dataRow owner data[j.val]) u.val ≤ sent j + ∑ x, received j x := by
    by_cases outgoing : data[j.val].team=u.val
    · simp [endpointWidth,dataRow,sent,outgoing]
    · by_cases incoming : group (recv j)=u
      · have here := single_le_sum (f:=received j) (fun _ _ => Nat.zero_le _) (mem_univ (recv j))
        simpa only [endpointWidth,dataRow,matchOwner,incoming,or_true,ite_true,sent,ite_eq_right outgoing,
          Nat.zero_add,received,true_and] using here
      · simp [endpointWidth,dataRow,matchOwner,Fin.val_inj,outgoing,incoming]
  have sh (p : Symbols q) : endpointWidth (sharedRow blocks K h D group p) u.val ≤ ∑ x, shared p x := by
    by_cases first : group p.val.1=u
    · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.1)
      simpa [endpointWidth,sharedRow,first,shared] using here
    · by_cases second : group p.val.2=u
      · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.2)
        simpa [endpointWidth,sharedRow,second,shared] using here
      · simp [endpointWidth,sharedRow,Fin.val_inj,first,second]
  let f (e : Fin data.length ⊕ Symbols q) := endpointWidth (e.elim (fun j => dataRow owner data[j.val]) (sharedRow blocks K h D group)) u.val
  have sends : (∑ j, sent j)=(data.map (fun r => if r.team=u.val then r.width else 0)).sum := by
    conv_rhs => rw [←List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans (sum_congr rfl (fun e _ =>
      congrArg (fun r => endpointWidth r u.val) (OAI.Computability.BorderVNP.Cube.RouteRecords.atOrdinal ..)))
    _ = _ := Fintype.sum_sum_type f
    _ ≤ (∑ j, (sent j+∑ x, received j x))+(∑ p, ∑ x, shared p x) :=
      Nat.add_le_add (sum_le_sum (fun j _ => d j)) (sum_le_sum (fun p _ => sh p))
    _ = _ := by
      rw [sum_add_distrib,sends,sum_comm (f:=received),sum_comm (f:=shared),Nat.add_assoc,←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases own : group x=u <;> simp [shared,received,own,SharedRows.incident,Nat.add_comm]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingControls
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

open BinPackingGames.Foundations.Complexity.CookLevin
open OAI.Computability.VPVNP.VerifierNetwork (spliceCore)

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

end PackedHistoryCircuit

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

-- OAI.Computability.BorderVNP.DiagonalNativeCanonicalBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator

variable {w d k : ℕ}

/-- Compare the genuine geometric result after a prescribed local pin with the result
of the complete profiled startup on those very bits. The signed processor, boot trace,
initial memory and pin indices agree at the machine instruction level. -/
theorem profile_at_pin_return (f : BroadcastFrame) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {es z saved} (boot : Runs pub mac JointHeader.bootHeader s initial es z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geo : Returns GeometryAdvice.reconstruct pub mac (pins b).val.2.1 (pins b).val.2.2) :
    (profile b).val.2 = geo.val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices = [] ∧
      traceCost (profile b).val.1 = traceCost es + 2 + traceCost (pins b).val.1 + traceCost geo.val.1 := by
  obtain ⟨u,mu,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  let front := dispatchPrefix f saved pre head
  let all : Returns (withStartup pinGeometry) pub mac s initial :=
    ⟨(front++((pins b).val.1++geo.val.1),geo.val.2),
      (evaluation_startup_iff f pinGeometry start copy stable positive).mpr
        ⟨_,rfl,(pins b).property.seq geo.property⟩⟩
  have noFront : front.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    have small := (dispatchPrefix_effects f start copy).1.choices e he
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  obtain ⟨a,eq⟩ := profile.surjective all
  have stream := guesses a
  rw [eq] at stream
  change (front++((pins b).val.1++geo.val.1)).flatMap TeamRAM.Event.choices = List.ofFn a at stream
  simp only [List.flatMap_append,noFront,streams,List.nil_append] at stream
  have lengths := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at lengths
  have rest : geo.val.1.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [rest,List.append_nil] at stream
  have same := List.ofFn_injective stream
  subst a
  refine ⟨congrArg (fun p => p.val.2) eq,rest,?_⟩
  rw [eq]
  change traceCost (front++((pins b).val.1++geo.val.1)) = _
  simp only [front,dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change (traceCost pre+(traceCost head+2))+(traceCost (pins b).val.1+traceCost geo.val.1) =
    (traceCost pre+traceCost head)+2+traceCost (pins b).val.1+traceCost geo.val.1
  omega

variable {dim box lanes selectors symbols R r t link inner n : ℕ} {Edge : Type}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePublishedWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP VPVNP.BurstRAM Crossing GeometryFrameEncoding GeometryAdvice Packing
open BorderVNP.Cube CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs

variable {w u o b : ℕ}

private theorem before_iff (dim bits : ℕ) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz} :
    Runs pub mac (beforeRoute epochPlacement (scheduleGroups dim bits)) s m es z mz ↔
      Runs pub mac (.seq reconstruct (.seq (.seq PrivatePlacement.program Directory.ISA.program)
        (scheduleGroups dim bits))) s m es z mz := by
  change Runs pub mac (.seq (.seq reconstruct PrivatePlacement.program) (.seq _ _)) s m es z mz ↔ _
  rw [←OAI.Computability.BorderVNP.RoutingISA.seq_assoc]
  simp only [Runs.seq_iff (a := reconstruct),OAI.Computability.BorderVNP.RoutingISA.seq_assoc]
  rfl

variable {D sites wires ports cells axes k digit : ℕ} {Port : Type*} [Fintype Port] {width : Port → ℕ}
variable {σ : Type*} [Fintype σ]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublicationFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedScheduleWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots RoutingISA.LocalRow
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice BorderVNP.Cube

set_option maxRecDepth 6000 in
/-- The placement and directory opcodes preserve the original geometry frame;
the count consumed by the chooser is exactly the length of the array they wrote.
The original signed bootstrap supplies its product-label alphabet at frame 56. -/
theorem signed_published_label_layout {w : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (frame origin next gap : ℕ) (profile placed : Memory w) (pp lp : ℕ → ℕ × ℕ)
    (old : Fin 81 → Word w) (raw team subtotal fresh reserve gates outputs width off ell : ℕ)
    (pub : Arg → Word w) (f : BroadcastFrame) (hdr : List Bool) :
    let ar := task.cube
    let pl := privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap
    let rows := dir.directory pp lp
    let out := Directory.ISA.publish placed frame next rows
    let l := LabelIndex.layout frame (readings out)
    (pub 0).val=frame → frame+112 ≤ next → next+7*dir.candidates ≤ origin → origin < 2^w →
    0 < ar.header.d → 0 < ar.header.blocks → ar.stop < 2^w →
    Header frame origin ar.cables ar.cells dir.entries (readings profile) →
    pl.Image (readings profile) dir.entries (readings placed) →
    BootPins pub f (signedProfileExtension task old dir origin ar.cables ar.cells raw team subtotal fresh reserve
      gates outputs width off ell) hdr out →
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=rows.length ∧ l.labels=ar.alphabet := by
  intro ar pl rows out l same low span endFit symbols blocks fit header slots boot
  have keep {j : ℕ} (hj : j<112) (skip : j≠9) : readings out (frame+j)=readings profile (frame+j) := by
    have first := CableTriples.published_outside placed frame next rows (frame+j) (by omega) (Or.inl (by omega))
    have before := slots.outside (frame+j) (fun i _ => by dsimp only [pl,privateLayout,bases]; omega)
      (by dsimp only [pl,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; left; omega)
    exact (congrArg Fin.val first).trans before
  have count : rows.length < 2^w := by
    have := dir.directory_length_le pp lp
    dsimp only [rows]
    omega
  have product := (bootScalars_of_arena ar w symbols blocks fit).2
  have lab := congrArg Fin.val (boot.extension (25 : Fin 81))
  rw [same] at lab
  change readings out (frame+31+25)=ar.alphabet % 2^w at lab
  refine ⟨(keep (by decide : 11<112) (by decide)).trans header.cells,
    (keep (by decide : 7<112) (by decide)).trans header.edges,?_,?_⟩
  · change (Directory.ISA.publish placed frame next rows (frame+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt count
  · change readings out (frame+56)=ar.alphabet
    simpa only [Nat.add_assoc] using lab.trans (Nat.mod_eq_of_lt product)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s reg : Bank w} {m input : Memory w}

/-- Cut the actual profile return at the end of the genuine pinned geometry
and private-directory publication, retaining every event of the group suffix. -/
theorem groups_after_pinned {n K h : ℕ} {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg input)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule n K h) pub mac s m) :
    ∃ suffix, Runs pub mac (scheduleGroups n (selectorWidth n K h)) reg input suffix r.val.2.1 r.val.2.2 ∧
      r.val.1=pre++suffix := by
  have cut : Runs pub mac (.seq (.seq epochPlacement Packing.Directory.ISA.program) (scheduleGroups n (selectorWidth n K h)))
      s m r.val.1 r.val.2.1 r.val.2.2 :=
    (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program])
      (b := [scheduleGroups n (selectorWidth n K h)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp r.property
  obtain ⟨t,mt,es,fs,trace,prior,post⟩ := Runs.seq_iff.mp cut
  let orig : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(pre,reg,input),prefixRun⟩
  let observed : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(es,t,mt),prior⟩
  have eqn := return_eq_of_empty pub mac (show (Code.seq epochPlacement Packing.Directory.ISA.program).nativeOnly=true by decide)
    orig observed noBits
  obtain ⟨rfl,rfl,rfl⟩ : pre=es ∧ reg=t ∧ input=mt :=
    ⟨congrArg (fun z => z.val.1) eqn,congrArg (fun z => z.val.2.1) eqn,congrArg (fun z => z.val.2.2) eqn⟩
  exact ⟨fs,post,trace⟩

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
variable (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
variable (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
variable (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
variable (R X : ℕ)

local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

variable (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
  f old fresh gates outputs width off ell controls G claims pad rawDecl R X)

local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)
local notation3 (prettyPrint := false) "tl" => teamLayout ar R

include P room in
/-- A complete signed profile return forces the declared coordinate and every
row word in range, the actual least coordinate, and all team and global load
guards on the genuine native chooser and interval image. -/
theorem raw_guards {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule ar.n ar.K ar.h) pub mac s m) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ x < ar.publicBase, readings selected x=readings published x) ∧
      capacities wl tl X (powerHeaderImage ar f.dst (readings selected)) := by
  obtain ⟨es,actual,_⟩ := groups_after_pinned prefixRun noBits r
  obtain ⟨tr,mid,selected,chooser,_,low,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad rawDecl R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨range,least,cap⟩,_⟩ := test.2 actual
  exact ⟨range,least,tr,mid,selected,chooser,low,cap⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPinnedPublicationReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing CellMacro.Generator BorderVNP.Cube JointHeader

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub mac bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Publish the authenticated geometry at the actual start of a recorded
preparation. The resulting prefix has empty choice stream, even if the
unchecked declaration or later report will be rejected. -/
theorem pinnedPublicationRun {dim bits : ℕ} (v : Fin k → Bool)
    (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins v).val.2.1 (pins v).val.2.2)
    {publication : List (TeamRAM.Event w)} {dest : Bank w} {memory : Memory w}
    (publish : Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 publication dest memory) :
    ∃ es, Runs pub mac (.seq epochPlacement Directory.ISA.program)
      (pins v).val.2.1 (pins v).val.2.2 es dest memory ∧ es.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨z,m,gs,_,_,geometry,_⟩ := Runs.seq_iff.mp ((OAI.Computability.BorderVNP.RoutingISA.Evaluator.before_iff dim bits).mp p.property)
  obtain ⟨state,none,_⟩ := profile_at_pin_return f boot stable positive pins pinChoices profile readChoices v
    ⟨(gs,z,m),geometry⟩
  obtain ⟨z',m',es,ds,eq,slot,directory⟩ := Runs.seq_iff.mp publish
  change (profile v).val.2 = (z,m) at state
  rw [state] at slot
  refine ⟨(gs++es)++ds,(geometry.seq slot).seq directory,?_⟩
  have silent : publication.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr (fun a ha => (publish.unsigned_events (by decide) a ha).1)
  simpa only [eq, List.flatMap_append, none, List.nil_append] using silent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedJointClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical

/-- The actual eleven-stage writer and its measured charge pay for every group
schedule from these same published words. -/
theorem ReturnedWriters.publicSchedule {n R w : ℕ} {ar : CubeArena.Layout} {dir : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    {es : List (TeamRAM.Event w)}
    {W : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s m es t mt}
    (returned : ReturnedWriters ar dir pp lp owner decl group pins W) (cost : traceCost es≤n) :
    PublicSchedule ar dir pp lp owner decl group pins pub mac s m n True := by
  refine ⟨fun _ => ⟨es,t,mt,W,returned,cost⟩,?_⟩
  intro tr z memory run
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.groups_deterministic ..) W.runs
  exact ⟨True.intro,W,returned⟩

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedCommonPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Packing Packing.Directory TeamContraction VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Tally LocalRow JointHeader

variable {w : ℕ} {ar : CubeArena.Layout} {D : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

variable {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs widthBits off ell controls : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {word : Broadcast ar.n ar.header.d ar.header.cap}
    {R X : ℕ}

/-- The raw scheduler guard reads the identical seven-word demand list after
renumbering unused placement addresses. Its reached memory is unchanged. -/
theorem SignedPrep.PinnedRawInput.commonPlacement
    (cert : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X)
    (same : D.directory pp lp=D.directory pp' lp') :
    SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp') (lp:=lp') (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X := by
  obtain ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩ := cert
  rw [same] at boot labels cells pointers records
  exact ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPreparedBroadcastGuards
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

include P room boot stable positive pinChoices readChoices in
/-- A complete pinned native preparation on an arbitrary raw cube broadcast
passes the physical range, minimum and load checks at its actual published
slotted writer, even if the remaining private tests fail. -/
theorem prepared_raw_guards (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v)
    {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ j < ar.publicBase, readings selected j=readings published j) ∧
      capacities (weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings selected)) := by
  let stages := (visitsEquiv table pub mac (pinRun v).val.2.1 (pinRun v).val.2.2).symm prep
  obtain ⟨_,run,silent⟩ := pinnedPublicationRun f boot stable positive pinRun pinChoices profile readChoices v
    stages.profile directory
  exact raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room run silent stages.profile

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdmittedEndpointWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open RoutingISA RoutingISA.Evaluator.ScheduleClock RouteRecords TeamScales Finset

/-- The shared and received portions of every symbol fit the true native
load of its first-minimum team on any admitted declaration. -/
theorem declarationCapacity.incident_cap {n d R X blocks b K h : ℕ} {A Cell : Type*} [Fintype A]
    {decl : LengthDeclaration n d} {label : Cell → Label (n+1) d} {recv : A → Cell} {size : A → ℕ}
    (admitted : declarationCapacity R X blocks b K h decl label recv size) (u : Fin (R+1)) :
    let weight := declarationWeight blocks b K h decl label recv size
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    (∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤ X/256 := by
  intro weight group
  have loaded := admitted.1 u
  change TeamNative.loads R weight d u ≤ 1000000*X/256 at loaded
  rw [OAI.Computability.BorderVNP.Cube.TeamRowClock.loads_owned,←Fin.sum_univ_eq_sum_range] at loaded
  have share : 1000000*(∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤
      (∑ x : Fin d, if group x=u then weight x.val else 0) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hit : group x=u
    · simp only [hit,ite_true,weight,declarationWeight,dite_eq_left x.isLt,GroupWeights.incidentWidth_eq_strict,
        TeamNative.scaledWeight]
      exact Nat.le_add_right _ _
    · simp [hit]
  have bound := share.trans loaded
  omega

/-- The published seven-word directory supplies the actual width and host of
each receiver. Its data and shared rows obey the incidence bound on every team,
including when both endpoints of a row are local. -/
theorem declarationCapacity.row_endpoints {n d R X blocks b K h cells : ℕ} {decl : LengthDeclaration n d}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (label : Fin cells → Label (n+1) d)
    (recv : Fin (dir.directory pp lp).length → Fin cells)
    (hosts : ∀ i, (recv i).val=(dir.directory pp lp)[i.val].cell)
    (admitted : declarationCapacity R X blocks b K h decl label recv (fun i => (dir.directory pp lp)[i.val].width))
    (processors : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (u : Fin (R+1)) :
    let data := dir.directory pp lp
    let weight := declarationWeight blocks b K h decl label recv (fun i => data[i.val].width)
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    let owner := fun c : ℕ => if e : c<cells then group (label ⟨c,e⟩ decl.1) else 0
    let row := combinedRow data owner blocks K h decl group
    (∑ i ∈ range (data.length+d.choose 2), endpointWidth (row i) u.val) ≤
      3*dir.processors*dir.literal+X/256 := by
  intro data weight group owner row
  have same (i : Fin data.length) : owner data[i.val].cell=group (label (recv i) decl.1) := by
    rw [←hosts i]
    exact dite_eq_left (recv i).isLt
  have full := endpointWidths_le data owner blocks K h decl group (fun i => label (recv i) decl.1) same u
  have sent := dir.populated_outgoing pp lp u.val processors fields block
  have factor : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*dir.literal := by
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact full.trans (Nat.add_le_add (sent.trans factor) (admitted.incident_cap u))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedDeployment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field

local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)

/-- The scheduling guard reads the chosen limit through both the signed and
routing overlays. The processor can represent the entire exterior budget. -/
theorem signedBudgetWords_routed {w : ℕ} (task : SignedTaskArena.Layout) (directory : Directory.Layout)
    (raw team subtotal src cables cells X : ℕ) (fit : X<2^w) :
    (routingExtension (task.extension raw team subtotal (signedBudgetWords w X)) directory src cables cells 0).val = X := by
  change X % 2^w % 2^w = X
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenStartupOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r

local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)

/-- The front timing formula reads the exact packet width, tape length and
pin count of this deployed source. In particular the packet contains a full
physical word even at a zero-width private input. -/
theorem ChosenReader.frozenSignedData_frontOperands (u : Fin (R+1)) :
    let deployed := reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor
      valuation entry totals old L t boot bootBits gap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (place u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (arena).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P S place fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(arena).broadcastBase ∧ f.literal=(arena).literal ∧
      op.layout.count=f.processors*f.literal := by
  intro deployed G packet slot args op f
  have size : rw≤packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right rw (by omega)).trans (Nat.le_add_right _ _)
  exact ⟨reader.packetAt_length _,size,rfl,rfl,rfl,rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalWriterProfileClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

/-- Use the paid writer at the paired placement/directory scan's own
registers and RAM, including the four native words in its clock. -/
theorem HeaderWriterReceipt.scheduleAt
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {R w : ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {pins : Pins.Layout} {f : BroadcastFrame} {pub : Arg → Word w} {mac lib : TeamOpcode.Macros w 8}
    {s s' : Bank w} {m m' : Memory w} {frame : ℕ}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (installed : mac=lib) (returned : (s,m)=(s',m')) (base : (pub 0).val=frame) :
    PublicSchedule ar D pp lp owner decl group pins pub lib s' m'
      (rawScheduleTicks ar frame f.dst decl.1.val R (D.directory pp lp).length (readings m')) True := by
  cases installed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj returned
  subst frame
  exact receipt.done.publicSchedule receipt.cost

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}
local notation3 (prettyPrint := false) "entries" => D.directory pp lp
local notation3 (prettyPrint := false) "amount" => fun i : Fin (entries).length => (entries)[i.val].width
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h:c<ar.cells then (group) (label ⟨c,h⟩ decl.1) else 0
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow entries owner ar.header.blocks ar.K ar.h decl group
local notation3 (prettyPrint := false) "table" => ar.table frame ((entries).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

/-- The admitted load and a real local writer pay the two initial phases on
any calibrated layout for the physical memory of the entire tuple. -/
theorem ProcessorSlots.BootedPinStart.profileClock_of_writer
    {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride table row pub
      (fun i => (visit(i)).profile.val.2.2) (fun i => (args i).dst) (fun i => (args i).ibase)
      (fun i => (args i).hbase) (fun i => (args i).starbase) guess)
    (same : wire.header=header) (linkFit : link=TeamScales.link ξ (R+1) n)
    (admitted : declarationCapacity R (exterior ξ r n) ar.header.blocks ar.b ar.K ar.h decl label recv amount)
    (hosts : ∀ i,(recv i).val=(entries)[i.val].cell) (pr : D.processors=r) (lit : D.literal=G.program.length+t)
    (literalRoom : D.literal≤TeamScales.literal α n)
    (pos : 0<D.processors) (fieldsPos : 0<D.fields) (two : D.fields≤2) (block : 0<D.block)
    {pins : Pins.Layout} {lib : TeamOpcode.Macros w 8} {published : Bank w × Memory w}
    (W : SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group pins (G.transferFrame u header (args u).dst)
      (pub u) lib published.1 published.2)
    (installed : lib=install SparseExterior.driver n (B u).start.routines)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+(table).count+r+1)≤budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst decl.1.val R (entries).length (readings published.2)≤budget.before) :
    BootedPinStart.ProfileClock (ar:=ar) id B a u header count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      published budget := by
  dsimp only [BootedPinStart.ProfileClock]
  intro runs scan hdr wc cr words runCost scanState scanCost
  have load (v : Fin (R+1)) :
      (∑ i ∈ range (table).count, endpointWidth ((row) i) v.val) ≤
        3*r*(TeamScales.literal α n)+exterior ξ r n/256 := by
    calc
      _ ≤ 3*D.processors*D.literal+exterior ξ r n/256 := admitted.row_endpoints D pp lp label recv hosts pos fieldsPos two block v
      _ ≤ 3*D.processors*(TeamScales.literal α n)+exterior ξ r n/256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ literalRoom) _
      _ = _ := by rw [pr]
  have paid := W.scheduleAt installed scanState.symm (show (pub u 0).val=frame from ready.base u)
  exact BootedPinStart.early_on_joint_prefix id B a u bound ready runs words geometry count D.sites runCost
    scan scanCost _ _ paid (hdr.trans same.symm) ready.teams linkFit (lit.symm.trans_le literalRoom)
    wc cr load budget coreRoom (by rw [congrArg Prod.snd scanState]; exact beforeRoom)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalDeployedFrozenFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)

local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

/-- The true deployed pin operands have exactly the sizes and broadcast pointer
in the charged startup. The returned packet and native route loop use the same
physical word width and literal count. -/
theorem ChosenReader.deployedFrozenSites_frontOperands (u : Fin (R+1)) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (A₀).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(A₀).broadcastBase ∧ f.literal=(A₀).literal ∧ op.layout.count=f.processors*f.literal :=
  reader.frozenSignedData_frontOperands physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals) (fun v => pinned v)
    L t (signedBootStripe first) (fun _ => []) gap u

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The witness for the particular profile returned by the actual deployed
site can be reused in its entire pin-indexed equivalence. This keeps the
subsequent placement and its public schedule at precisely that returned state. -/
theorem ChosenReader.deployedFrozenSites_profile_charge (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (exterior : Exterior R r link → Bool) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v => (A₀).unitAddresses slot (reader.packetAt (sitePlace v))
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin exterior (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let cost := jointBudget packet.bits.length rw+f.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw)
    ∀ (B : BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin exterior u),
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ {dest : ℕ} {words : Fin o → ℕ} {resident : (Fin B.start.guessWidth → Bool) → Memory rw → Prop},
        ProfilePaths (withStartup pinGeometry) B.start.guessWidth pub mac bank init True cost dest words resident →
        ∀ (v : Fin B.start.guessWidth → Bool) (run : Returns (withStartup pinGeometry) pub mac bank init),
          run.val.1.flatMap TeamRAM.Event.choices=List.ofFn v →
          ∃ profile : (Fin B.start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank init,
            (∀ bits, (profile bits).val.1.flatMap TeamRAM.Event.choices=List.ofFn bits) ∧ profile v=run ∧
            traceCost run.val.1 ≤ jointBudget packet.bits.length rw+f.readTicks+2+
              (pinSetup.slots+17*(f.processors*f.literal)+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw := by
  intro G packet slot args op f F init pub bank cost B mac dest words resident paths v run read
  obtain ⟨profile,actual⟩ := paths.outputs True.intro
  have given := (actual (profile.symm run)).1
  rw [Equiv.apply_symm_apply,read] at given
  have digit : profile.symm run=v := (List.ofFn_inj.mp given).symm
  have same : profile v=run := by rw [←digit,Equiv.apply_symm_apply]
  refine ⟨profile,fun g => (actual g).1,same,?_⟩
  have paid := (actual v).2.1
  rw [same] at paid
  have count : op.layout.count=f.processors*f.literal :=
    (reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget u).2.2.2.2.2
  dsimp only [cost] at paid
  rw [count] at paid
  simpa only [Nat.add_assoc] using paid

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPublicationOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Packing.RoutingOutputs PackedHistoryCircuit

/-- The ordinary task bank installs its complete route bank, demand-base
operand, and three initial geometry fields at the addresses used by the
signed native pin publisher. -/
theorem Layout.ordinary_routed {w : ℕ} (task : Layout) (a : StartupArena)
    (origin plan entry query gates : ℕ) (old : Arg → Word w) :
    let ordinary := task.ordinary a origin plan entry query gates old
    ordinary=core (withDemandBase (task.routeBank a.frame ordinary) a.next) origin task.cube.cables task.cube.cells := by
  intro ordinary
  funext j
  fin_cases j <;> rfl

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)

local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

open Packing.RoutingOutputs CubeHeaderInstall

/-- Every real processor starts its signed publisher with the seven-word
demand destination and profile controls in the actual public argument bank.
Its stored budget is the same integral bound tested by the team scheduler. -/
theorem ChosenReader.deployedFrozenSites_publication (u : Fin (R+1)) (Xfit : exteriorBudget<2^rw) :
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet := reader.packetAt (sitePlace u)
    let B := (A₀).operands u slot packet
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let args := (A₀).unitAddresses slot packet
    let f := G.transferFrame u args.header args.dst
    (deployed).publicWords u=B.bank (core (withDemandBase (task.routeBank (A₀).frame ((ordinary).publicWords u)) (A₀).next)
      origin task.cube.cables task.cube.cells) ∧
    packet.extension=signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables
      task.cube.cells raw u.val rw fresh reserve (Table.size t) o field off ell ∧
    (routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin task.cube.cables task.cube.cells 0).val=exteriorBudget ∧
    (dir).teams=B.layout.teams ∧ (dir).processors=B.layout.processors ∧ (dir).literal=B.layout.literal ∧ (dir).link=B.layout.link ∧
    f.dst=(A₀).broadcastBase ∧ f.teams=R+1 := by
  intro slot packet B raw G args f
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change (reader.siteOperandsWith physical P ordinary sitePlace fit L.header u).bank ((ordinary).publicWords u)=_
    have op := reader.siteOperands_arenaWith physical P ordinary fit
      (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals)
      (fun v => Allocation.fields (pinned v) fresh reserve (Table.size t) o field off ell) L u
    rw [op]
    exact congrArg B.bank (task.ordinary_routed A₀ origin 0 query guesses reader.gates (S.publicWords u))
  · apply reader.deployedFrozenSites_fields
  · exact signedBudgetWords_routed task dir raw u.val rw origin task.cube.cables task.cube.cells exteriorBudget Xfit

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPreparedBroadcastAdmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit Crossing _root_.OAI.Computability.BorderVNP.Cube.GroupWeights Cube.MeanChoice Cube.LabelIndex

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

local notation3 (prettyPrint := false) "layout₀" => LabelIndex.layout (pub 0).val (readings published)

include P room boot stable positive pinChoices readChoices in
/-- Every simultaneous candidate preparation in particular reaches the complete
lead-team prefix. On its genuine directory that prefix forces both the raw range
and the eligible common declaration, even when its scalar weight later vanishes. -/
theorem prepared_allowed (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v) {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published)
    {d : ℕ} {Names A : Type*} [Fintype A] {bits : Names → ℕ} (N : Network d Names bits)
    (tile : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
    {edgeOrd : N.CrossingEdge tile ↪ Fin (layout₀).cableCount} {dataOrd : A ↪ Fin (layout₀).deliveryCount}
    (placed : RowPlacement (networkRows N tile recv amount) (fromTables layout₀ (readings published) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd)) (hd : 0<ar.header.d) :
    declarationInRange rawDecl ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl := by
  obtain ⟨range,least,tr,t,m,run,_,cap⟩ := prepared_raw_guards f boot stable positive pinRun pinChoices profile readChoices
    P old fresh gates outputs width off ell controls G claims pad rawDecl R X room table v prep directory
  have transfer := pinned_allowed_iff ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N tile recv amount hd placed range reg ⟨(tr,t,m),run⟩
  exact ⟨range,transfer.mpr ⟨least,cap⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublishedWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open Cube.MeanChoice Cube.Tally Directory.PrivateBank
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

/-- Only the rows stored in the compact native directory determine the
receiver and its size. This also covers live slots with a zero count. -/
private theorem align_directory_receivers {n c : ℕ} {P : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (native logical : List Directory.Row) (lab : LabelIndex.Layout)
    {mem : ℕ → ℕ} (ep : LabelIndex.Endpoints lab mem) (cells : lab.cells=c)
    (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (out : Fin native.length ≃ Fin lab.deliveryCount)
    (r : Fin native.length → Fin c) (s : Fin logical.length → Fin c)
    (rs : ∀ i,(r i).val=native[i.val].cell) (ss : ∀ i,(s i).val=logical[i.val].cell) (eqn : native=logical)
    (placed : RowPlacement (networkRows N cell r (fun i => native[i.val].width)) (fromTables lab mem ep)
      (finCongr cells.symm) (edges.sumMap out.toEmbedding)) :
    ∃ f : Fin logical.length ≃ Fin lab.deliveryCount, RowPlacement (networkRows N cell s (fun i => logical[i.val].width))
      (fromTables lab mem ep) (finCongr cells.symm) (edges.sumMap f.toEmbedding) := by
  subst logical
  have same : r=s := funext (fun i => Fin.ext ((rs i).trans (ss i).symm))
  exact ⟨out,same ▸ placed⟩

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

variable (rep liveRep : ℕ → ℕ × ℕ)
    (ref : Directory.BankPlacement dir rep liveRep _ (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)))
local notation3 (prettyPrint := false) "rr" => dir.directory rep liveRep
variable (recv : Fin (dir.directory rep liveRep).length → Fin task.cube.cells)
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))

/-- From the authenticated pin and directory return, run the selected raw declaration on the actual post-publication RAM. -/
theorem signed_published_row_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {g : ℕ} (v : Fin g → Bool) (mac : TeamOpcode.Macros w 8) (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w)
    (used profCost : ℕ) {field : Pins.ProcessorFields (B).layout}
    {initial : Memory w} {bank : Bank w} (kept : BootResidence (F:=field) a u slot packet f ad pub mac copy initial bank v start)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f copy field pub mac
      v postPin pinMem preRegs start used profCost)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w)
    (keys : ∀ j,ref.key j=j.elim Sum.inr (fun k => Sum.inl (Sum.inl (suppliedPort N cell (live k)))))
    (rcv : ∀ i,(recv i).val=(rr)[i.val].cell) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w),
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1 ≤ profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs field f pub (Pins.extendGuess v) published.val.2.2 ∧
      field.header.length=(pub 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout pub mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) («pub»:=pub) (slotted:=mid) (base:=a.next)
        f prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 ∧
      (∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs start,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites) ∧
      (declarationInRange word → broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f pub mac
        published.val.2.1 published.val.2.2)) ∧
      let lab := LabelIndex.layout a.frame (readings published.val.2.2)
      lab.cells=(ar).cells ∧ lab.cableCount=(ar).cables ∧ lab.deliveryCount=(rr).length ∧ lab.labels=(ar).alphabet := by
  intro label mass group owner
  obtain ⟨epoch,published,mid,lastMem,epochAt,pubAt,empty,_,cost,memEq,fit,placed,sources,pins,header,pointers,
    ⟨writer,keyEq⟩,⟨number,ep,edges,del,rcv',values,traffic⟩,scan⟩ := pubRun
  obtain ⟨_,_,_,_,state,resident⟩ := kept
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have rawInput := signed_raw_writer_input task dir a u slot packet other old raw team subtotal fresh gates
    outputs width off ell origin gap profile claims pad word R X start mid N cell aux siteID edgeID portID F original live
    (Pins.extendGuess v) net ids wireFit hk hb positive liveWidth bounds fields tail writer state resident installed dst len
    (memEq ▸ pins) operands img gapControl placed fit span controlLo dimension room sh two replay count teams budget million scaled proc
    rawSpace route envelope
  have same j := (keyEq j).trans (keys j).symm
  let originalData := dir.directory (Directory.ISA.placement (readings mid) (loc).raw)
    (Directory.ISA.placement (readings mid) (tabs).livePairs)
  have dataEq : originalData=rr := writer.placement.directory_eq ref same bounds
  have newMem : published.val.2.2 = Directory.ISA.publish mid (pub 0).val a.next rr := by
    rw [base,←dataEq]; exact pubAt.trans memEq
  let fixedWriter := writer.commonPlacement ref same
  have fixedInput := rawInput.commonPlacement dataEq
  obtain ⟨order,assigned⟩ := align_directory_receivers N cell _ _ _ ep number edges del rcv' recv values rcv dataEq traffic
  have canonical : PublishedRowPlacement N cell recv dataBits a.frame lastMem := ⟨number,ep,edges,order,assigned⟩
  have actual : PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 := by
    rw [base,pubAt]; exact canonical
  have order := (ar).writer_order
  have first : origin ≤ control := by dsimp only [controlsBase,bases]; omega
  have headerBelow := (LocalRow.header_le_publicBase ar).trans (by omega : (ar).publicBase ≤ (ar).stop)
  have smallControl : control+8<2^w := (by omega : control+8<(ar).header.header).trans_le headerBelow |>.trans replay.stopFit
  obtain ⟨shape,_,_,_⟩ := signed_publication_fields task dir a u slot packet other old origin raw team subtotal fresh
    profile.length gates outputs width off ell (ar).cellStride (Pins.extendGuess v) installed smallControl (by omega : 1<2^w)
    bounds.fields replay.stopFit room operands state resident
  have low : a.frame+112 ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have pinWords : BootPins pub f ext copy (Directory.ISA.publish mid a.frame a.next rr) := by
    rw [←installed,←dataEq,←memEq]; exact pins
  have basedHeader : Header a.frame origin (ar).cables (ar).cells dir.entries (readings start) := by simpa only [base] using shape
  have dims := signed_published_label_layout task dir a.frame origin a.next gap start mid rep liveRep old raw team subtotal
    fresh profile.length gates outputs width off ell pub f copy base low span (by omega) (Nat.zero_lt_of_lt two)
    rawInput.blocks replay.stopFit basedHeader placed pinWords
  refine ⟨epoch,published,mid,epochAt,newMem,empty,cost,pubAt.symm ▸ sources,header,pubAt.symm ▸ pointers,
    ⟨fixedWriter⟩,fixedInput,actual,scan,?_,?_⟩
  swap
  · rw [newMem,base]
    exact dims
  intro valid allowed
  rw [newMem] at actual
  obtain ⟨_,_,_,_,rows⟩ := actual
  let result := SignedPrep.geometricHeaderReceipt (mac:=mac) (reg:=published.val.2.1) fixedWriter f prev fresh gates outputs
    width off ell control profile claims pad word fixedInput N cell recv dataBits rows valid allowed ref (fun _ => rfl)
    published.val.2.2 newMem
  exact ⟨result⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPrefixAdmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start)) (u : Fin (R+1))
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n (B u).start.routines
local notation3 (prettyPrint := false) "frame₀" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local notation3 (prettyPrint := false) "dd" => dir.directory pp lp
local notation3 (prettyPrint := false) "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local notation3 (prettyPrint := false) "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- A team's own substitution and pre-call trace authenticate its reached
directory, including the decoded coordinate, minimum test and per-team capacity.
The directory's full profile return is precisely the dictionary entry at this pin. -/
theorem joint_published_admission
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (a u).1)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d) :
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    let decl : LengthDeclaration ar.n ar.header.d := (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),
      fun pair j => readCode (ar.header.cap+1) (raw.2 pair j))
    let mass := declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv sizes
    let group := fun j : Fin ar.header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<ar.cells then group (label ⟨c,h⟩ decl.1) else 0
    profile (a u).1=ret ∧ declarationInRange raw ∧
      broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw ∧
      Nonempty (HeaderWriterReceipt ar dir pp lp owner decl group pins frame₀ (pub u) lib scan.val.2.1 scan.val.2.2) := by
  intro label decl mass group owner
  have same : profile (a u).1=ret := by
    obtain ⟨v,hv⟩ := profile.surjective ret
    have tape := spelling v
    rw [hv] at tape
    exact (List.ofFn_injective (tape.symm.trans digits)) ▸ hv
  have directory : Runs (pub u) lib (.seq PrivatePlacement.program Directory.ISA.program)
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2 scan.val.1 scan.val.2.1 pubMem := by
    rw [same,←stored]
    exact scan.property
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  rw [stored] at placed
  obtain ⟨_,_,_,_,placement⟩ := placed
  have permitted := prepared_allowed frame₀ boot (B u).stable (B u).positive (B u).pins (fun v => ((B u).outputs v).1)
    profile spelling writer old fresh gates outputs bitWidth off ell controls word claims pad raw R X input
    id (a u).1 (a u).2 directory N tile recv sizes placement hd
  refine ⟨same,permitted.1,permitted.2,?_⟩
  exact ⟨SignedPrep.geometricHeaderReceipt (mac:=lib) (reg:=scan.val.2.1) writer frame₀ old fresh gates outputs
    bitWidth off ell controls word claims pad raw input N tile recv sizes placement permitted.1 permitted.2
    writer.placement (fun _ => rfl) scan.val.2.2 stored⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Cube.Tally Directory.PrivateBank
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open RoutingISA.CompactMachine
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  {R : ℕ} (X : ℕ)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) {ad : AdviceLayout}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "installedPub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

local notation3 (prettyPrint := false) "rep" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRep" => NativeDemands.livePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "rr" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))

variable {r t link inner n : ℕ} {Edge : Type} {machine : Wiring R r t d link inner n Edge}
    {pubs : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin d → Bool} {wire : Exterior R r link → Bool}
    (index : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver machine pubs regs args col wire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (i : Fin (R+1))
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n (crew i).start.routines
local notation3 (prettyPrint := false) "f₀" => machine.transferFrame i (args i).header (args i).dst
local notation3 (prettyPrint := false) "initial" => processorMemory
  (machine.processorFields i col wire (args i).ibase (args i).hbase (args i).starbase) w
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pubs i) lib (regs i) initial
local notation3 (prettyPrint := false) "sub" => (tuple i).1
local notation3 (prettyPrint := false) "pinRun" => (crew i).pins sub
local notation3 (prettyPrint := false) "used" => (crew i).used+traceCost (pinRun).val.1

include liveWidth in
/-- The actual booted pin and its seven-word directory scan suffice for admission.
The returned writer and its charge use the same output registers and memory as
that scan, starting at the dictionary entry of the original prefix. -/
theorem joint_published_pin_writer
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pf : Pins.ProcessorFields (B).layout}
    (pubEq : pubs i=installedPub)
    (paths : (Fin (crew i).start.guessWidth → Bool) ≃ Full)
    (spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (kept : BootResidence (F:=pf) a u slot packet f₀ ad (pubs i) lib copy initial (regs i) sub ret.val.2.2)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ copy pf (pubs i) lib
      sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (installed : packet.extension=ext) (dst : (f₀).dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2))
    (gapControl : ∀ i : Fin 28, readings ret.val.2.2 (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word ∧
    ∃ (epoch : Returns epochPlacement (pubs i) lib (pinRun).val.2.1 (pinRun).val.2.2)
      (published : Returns Directory.ISA.program (pubs i) lib epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pubs i) lib
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout a.frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pubs i 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs pf f₀ (pubs i) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=(pubs i 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout (pubs i) mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) (pub:=pubs i) (slotted:=mid) (base:=a.next)
        f₀ prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pubs i 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f₀ (pubs i) lib
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro label mass group owner
  have normalizedKept : BootResidence (F:=pf) a u slot packet f₀ ad installedPub lib copy initial
      (regs i) sub ret.val.2.2 := by rw [←pubEq]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap
      f₀ copy pf installedPub lib sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used
      (traceCost ret.val.1) := by rw [←pubEq]; exact pubRun
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live gap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live gap liveWidth
  have rcv := NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds
  have fixed := signed_published_row_input task dir a u slot packet other old raw team subtotal fresh gates outputs
    width off ell origin gap profile claims pad word R X ret.val.2.2 N cell aux siteID edgeID portID F original live
    rep liveRep ref recv net ids wireFit hk hb positive liveWidth bounds fields tail sub lib (pinRun).val.2.1 (pinRun).val.2.2
    ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun installed dst len operands img gapControl span controlLo
    dimension room sh two replay rfl teams budget million scaled proc rawSpace route envelope keys rcv
  rw [←pubEq] at fixed
  obtain ⟨epoch,published,mid,atEpoch,pubAt,empty,paid,sources,header,pointers,⟨writer⟩,input,placed,⟨scan,endState,time⟩,_,dims⟩ := fixed
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  obtain ⟨eqn,valid,allowed,receipt⟩ := BootedPinStart.joint_published_admission index crew tuple i writer prev
    fresh gates outputs width off ell control profile claims pad word X input paths spells ret digits scan (memory.trans pubAt)
    N cell recv placed (Nat.zero_lt_of_lt two)
  subst ret
  exact ⟨rfl,valid,allowed,epoch,published,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,header,pointers,
    ⟨writer⟩,input,placed,receipt,dims⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open ScheduleClock

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
variable (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : Fin (D.directory pp lp).length → Fin ar.cells)
local notation3 (prettyPrint := false) "amount" => fun i : Fin (D.directory pp lp).length => (D.directory pp lp)[i.val].width
local notation3 (prettyPrint := false) "groups" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h declared label recv amount) j.val
local notation3 (prettyPrint := false) "owners" => fun c : ℕ => if h:c<ar.cells then (groups) (label ⟨c,h⟩ (declared).1) else 0

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- The admitted geometric labels of this prefix determine its route, and
each team's actual writer at its scanned directory pays the same two front
windows. A single calibrated wire serves the entire tuple. -/
theorem joint_calibrated_clocks
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owners declared groups (loc(u)) (bf(u))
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
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r n) ar.header.blocks ar.b ar.K ar.h label recv amount word)
    (hosts : ∀ i,(recv i).val=(D.directory pp lp)[i.val].cell)
    (pos : 0<D.processors) (two : D.fields≤2) (block : 0<D.block)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(TeamScales.exterior ξ r n+(R+1+1)^3+(tab).count+r+1)≤budget.core)
    (beforeRoom : ∀ u, geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst (declared).1.val R (D.directory pp lp).length
        (readings (atWriter u).2)≤budget.before) :
    ∀ u, ProfileClock (ar:=ar) id B a u hdr count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      (atWriter u) budget := by
  obtain ⟨wire,head,ready,_⟩ := joint_calibrated_front id B a word epoch published empty scanState W fit
    base headers pointers sources inputSize subRoom frameFit writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad room valid
  intro u
  exact profileClock_of_writer (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (frame:=frame) (label:=label) (recv:=recv)
    (decl:=declared) (α:=α) (ξ:=ξ) (published:=atWriter u) id B a u ready head (fit.physicalLink.trans (by rw [room.teamArena]))
    allowed.2 hosts processors literal literalRoom pos writer.fields two block (headers u ▸ W u)
    rfl budget count geometry bound coreRoom (beforeRoom u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPublishedPin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

set_option maxHeartbeats 2400000 in
/-- A returned dictionary pin on this reader's deployed site table has an
allowed raw declaration and a measured writer on the original selected bank.
The limit, labels, driver and all pointer words refer to this same return. -/
theorem ChosenReader.deployedFrozenSites_pin_writer :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
    let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
      (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
    let _ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
      (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let raw := SignedTaskArena.rawAddress A₀ (ar).header.profile (ar).n (ar).header.d (ar).header.cap
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (bounds : dir.DestinationBounds)
    {col : Fin indexWidth → Bool} {extWire : Exterior R r link → Bool}
    (index : TableEntry (ar).n (ar).b (ar).h (ar).K (ar).s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver
      machine pub registers args col extWire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (u : Fin (R+1)),
    let dataGap := task.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let sub := (tuple u).1
    let subRun := (crew u).pins sub
    let used := (crew u).used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) (crew u).start.routines
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => dataGap)
    let sId := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin (crew u).start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val)
    (_shape : profile.length=reserve) (_length : (header).length=L.header) (_fitted : (op₀ u).Fits rw)
    (_ends : ctl+28≤(ar).header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^rw)
    (_teamCount : (ar).teams=R+1) (_processors : 0<r)
    (guard : SelectedRawWriterRoom ar dir rw exteriorBudget (A₀).next reserve (Table.size t) o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*(dir).teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw (A₀).frame link),
    let label := meanPackedLabel N cell rcv sz (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt guard.two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label rcv sz
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R exteriorBudget (ar).header.blocks (ar).b (ar).K (ar).h label rcv sz word ∧
    ∃ (epoch : Returns epochPlacement ((pub) u) mac (subRun).val.2.1 (subRun).val.2.2)
      (published : Returns Directory.ISA.program ((pub) u) mac epoch.val.2.1 epoch.val.2.2) (mid : Memory rw)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) ((pub) u) mac
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout (A₀).frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid ((pub) u 0).val (A₀).next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      ProfileRouteInputs pf f₀ ((pub) u) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=((pub) u 0).val ∧ (∀ count,TablePointers ((ar).table (A₀).frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rowPriv rowLive (op₀ u).layout ((pub) u) mid (A₀).next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rowPriv) (lp:=rowLive) («pub»:=(pub) u) (slotted:=mid) (base:=(A₀).next)
        f₀ previous fresh (Table.size t) o field off ell ctl profile claims pad word R exteriorBudget ∧
      PublishedRowPlacement N cell rcv sz ((pub) u 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rowPriv rowLive owner decl group (op₀ u).layout f₀ ((pub) u) mac
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire index crew tuple u
    dataGap rr rcv sz rowPriv rowLive f₀ sub subRun used mac init Full header axis decl supply sWidth sId host key sizes previous
    net ids wireFit hk hb positive privateTail pf ad paths spells ret digits kept published img controls shape length fitted ends words teamCount processors guard sparse α ξ table
    label mass group owner
  have sun : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  obtain ⟨pubEq,installed,budget,teams,procs,lit,links,dst,team⟩ := reader.deployedFrozenSites_publication physical P S fit W pos
    sites edges ports copies bundles headerFactor L t task exteriorBudget u sun
  have span : (A₀).next+7*(dir).candidates≤origin := by
    change fresh ≤ Allocation.dest fresh reserve (Table.size t) o field
    unfold Allocation.dest Allocation.temp
    omega
  exact joint_published_pin_writer task dir A₀ u slot₀ (packet₀ u) ((ordinary).publicWords u)
      (signedBudgetWords rw exteriorBudget) raw u.val rw fresh (Table.size t) o field off ell origin dataGap
      profile claims pad word exteriorBudget N cell amount siteID edgeID portID F original live liveWidth bounds
      index crew tuple u net ids wireFit hk hb positive (by decide : 0<2) privateTail pubEq paths spells ret digits
      kept published (by simpa only [shape] using installed) dst length fitted img (fun j => controls (j.castLE (by decide))) span ends
      ⟨teams,procs,lit,links⟩ words (by simpa only [shape] using guard.template) guard.two (guard.replay _ table.frameBefore) teamCount budget
      guard.million guard.scaled processors guard.rawSpace table (guard.labels _ sparse)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalDeployedJointFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine
open ScheduleClock CellMacro.Generator TeamContraction.ProcessorSlots.BootedPinStart

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 9500 in
/-- Charge every team of this prefix of the boot dictionary selected by running
the deployed signed site. The real row writers calibrate the common route. -/
theorem ChosenReader.reductionHelper930c69f45f57 :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (_bounds : dir.DestinationBounds)
    (fixed : Routing.Block (R+1)),
    let first := freeStartWith physical r 32 64 rw (k+1)
    let stripe := Allocation.stripe fresh reserve t.size o field off ell
    let bf := fun i : Fin (R+1) => machine.transferFrame i (args i).header (args i).dst
    let loc := fun i : Fin (R+1) => machine.pinLayout i (args i).ibase (args i).hbase (args i).starbase
    ∀ (regions : JointRoom dir first a (signedBootStripe first) stripe)
      (copiesFit : reader.packetBitCount≤r) (memFit : A₀.next<2^rw) (hw : 0<rw) (three : 2<R+1)
      (hdr : 0<L.header) (cap : L.header≤r*link) (bootClock : ∀ u, packetUnitBudget (args u).advice.count rw
        (bf u) (loc u)≤S.limit.val) (col : Fin indexWidth → Bool) (extWire : {v // PositiveExterior machine args col rw v}),
      let selected := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap bootClock
      let crew := selected.2.choose col extWire
      ∀ tuple : PinStart.JointPrefix task.id (fun i => (crew i).start),
      let rr := NativeDemands.rows N cell edgeID portID dir original live task.p.privateGap
      let cpu := fun i : Fin (R+1) => machine.processorFields i col extWire.val (args i).ibase (args i).hbase (args i).starbase
      let sub := fun i : Fin (R+1) => (tuple i).1
      let pinRun := fun i : Fin (R+1) => (crew i).pins (tuple i).1
      let used := fun i : Fin (R+1) => (crew i).used+traceCost (pinRun i).val.1
      let lib := fun i : Fin (R+1) => install SparseExterior.driver (k+1) (crew i).start.routines
      let init := fun i : Fin (R+1) => processorMemory (cpu i) rw
      let Full := fun i : Fin (R+1) => Returns (withStartup pinGeometry) (pub i) (lib i) (registers i) (init i)
      let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
      let geoCost := GeometryAdviceRate.ticks t.size reserve o field rw
      let cost := fun i : Fin (R+1) => jointBudget (packet₀ i).bits.length rw+(bf i).readTicks+2+
        ((pinSetup.slots+17*(op₀ i).layout.count+1)+geoCost)
      let vst := fun i : Fin (R+1) => PinStart.visits task.id (fun j => (crew j).start) (tuple i)
      ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<ar.cells)
    (_privateTail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (_shape : profile.length=reserve) (_length : header.length=L.header)
    (_ends : ctl+28≤ar.header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs ar.cellStride)<2^rw)
    (_teamCount : ar.teams=R+1) (_processors : 0<r)
    (_guard : SelectedRawWriterRoom ar dir rw exteriorBudget A₀.next reserve t.size o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*dir.teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw A₀.frame link)
    (_fixedBudget : exteriorBudget=TeamScales.exterior ξ r (k+1))
    (_lit : A₀.literal≤TeamScales.literal α (k+1)) (_headerRoom : (L.header:ℝ)≤r*((k+1:ℕ):ℝ)^(24/25:ℝ))
    (_bound : CoreAt α ξ (k+1)) (budget : PhaseCharges)
    (_window : ∀ after : ℕ → ℕ, let lab := LabelIndex.layout A₀.frame after
      lab.cells=ar.cells → lab.cableCount=ar.cables → lab.deliveryCount=rr.length → lab.labels=ar.alphabet →
      2048*(exteriorBudget+(R+1+1)^3+(rr.length+ar.header.d.choose 2)+r+1)≤budget.core ∧
        geoCost+beforeDirectory (R+1) dir.sites dir.entries+
          rawScheduleTicks ar A₀.frame A₀.broadcastBase axis.val R rr.length after≤budget.before)
    (_decoded : ∀ i : Fin (R+1), ∃ (dest : ℕ) (values : Fin o → ℕ) (ret : (Full i)),
      ProfilePaths (withStartup pinGeometry) (crew i).start.guessWidth (pub i) (lib i) (registers i)
        (init i) True (cost i) dest values
        (BootResidence (F:=(cpu i)) A₀ i slot₀ (packet₀ i) (bf i) (args i).advice (pub i) (lib i)
          header (init i) (registers i)) ∧
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub i) ∧
      PublishedPin task dir N cell edgeID portID original live A₀ i slot₀ (packet₀ i) origin task.p.privateGap (bf i)
        header (cpu i) (pub i) (lib i) (sub i) (pinRun i).val.2.1 (pinRun i).val.2.2 ret.val.2.1 ret.val.2.2
          (used i) (traceCost ret.val.1) ∧
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2) ∧
      ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val),
    ∀ u, (crew u).used+traceCost (pinRun u).val.1+traceCost (vst u).profile.val.1+
      traceCost (vst u).routing.val.1≤budget.core+budget.before := by
  intro tiles capacity desc A₀ dir gap fresh origin routed places pinned off ell sitePlace deployed
    slot₀ packet₀ op₀ args machine pub registers ar ctl tabs profile claims pad word dim nSites nPorts wordDepth portWidth
    bitWidth Port σ _ _ bits N cell amount siteID edgeID portID F z original live liveWidth bounds fixed first stripe bf loc
    regions copiesFit memFit hw three hdr cap bootClock col extWire selected crew tuple rr cpu sub pinRun used lib init
    Full header axis geoCost cost vst net ids wireFit hk hb positive privateTail shape length ends words teamCount
    processors guard sparse α ξ table fixedBudget lit headerRoom bound budget window decoded
  classical
  let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
  let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
  let ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
    (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
  let extensions := fun u : Fin (R+1) => Allocation.fields (pinned u) fresh reserve t.size o field off ell
  have fitted (i : Fin (R+1)) : (op₀ i).Fits rw := by
    have h := reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i hdr copiesFit memFit
    have op := reader.siteOperands_arenaWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i
    exact (congrArg (fun b : PacketOperands => b.Fits rw) op).mp h.1
  have block : 0<dir.block := by
    change 0<blockWidth (r*(k+1)) tiles
    have vp : 0<tiles := Fintype.card_pos
    apply Nat.pos_of_ne_zero
    intro zero
    have volume := (ceilDiv_le_iff_le_mul vp).mp zero.le
    have volumePos := Nat.mul_pos processors (Nat.succ_pos k)
    simp at volume
    omega
  let raw := SignedTaskArena.rawAddress A₀ ar.header.profile ar.n ar.header.d ar.header.cap
  let rcv := NativeDemands.receiver N cell edgeID portID dir original live task.p.privateGap bounds
  choose dest values ret paths digits pubRun image controls using decoded
  have choice := fun u => reader.deployedFrozenSites_profile_charge physical P S fit W pos sites edges ports copies
    bundles headerFactor L t task exteriorBudget u col extWire.val (crew u) (paths u) (sub u) (ret u) (digits u)
  choose dictionary spells dictAt costFit using choice
  have received := fun u => reader.deployedFrozenSites_pin_writer physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget profile claims pad word N cell amount siteID edgeID portID F original live liveWidth
    bounds task.id crew tuple u net ids wireFit hk hb positive privateTail (pf:=cpu u) (ad:=(args u).advice) (dictionary u) (spells u) (ret u) (digits u)
    ((paths u).memory (ret u) (sub u) (digits u)) (pubRun u) (image u) (controls u)
    shape length (fitted u) ends words teamCount processors guard sparse table
  choose epoch published mid scan atEpoch atPub empty paid scanAt scanCost sources inputSize pointers slotted rawInput
    rowPlacement writer dims using fun u => (received u).2.2.2
  let writer₀ := (slotted 0).some
  have budgetFits : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  have originFit (i : Fin (R+1)) : (pub i 0).val=A₀.frame := by
    have pubAt := (reader.deployedFrozenSites_publication physical P S fit W pos sites edges ports copies bundles
      headerFactor L t task exteriorBudget i budgetFits).1
    exact (congrArg Fin.val (congrFun pubAt 0)).trans ((op₀ i).frameBase_word _ (fitted i))
  have pinRoom (u : Fin (R+1)) : A₀.frame+13<(args u).ibase ∧ (args u).ibase+(loc u).count≤ar.header.header := by
    change A₀.frame+13<A₀.ibase ∧ A₀.hbase≤ar.header.header
    refine ⟨?_,(Nat.le_add_right _ A₀.count).trans ((Nat.le_add_right A₀.next _).trans writer₀.rawEnd)⟩
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have fitsClock (u : Fin (R+1)) := window (readings (scan u).val.2.2) (dims u).1 (dims u).2.1
    (dims u).2.2.1 (dims u).2.2.2
  let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live task.p.privateGap
  let rowLive := NativeDemands.livePair N cell edgeID portID dir original live task.p.privateGap
  let sizes := fun i : Fin rr.length => (rr[i.val]'i.isLt).width
  let label := meanPackedLabel N cell rcv sizes (List.finRange ar.cells) ar.n ar.header.d (Nat.zero_lt_of_lt guard.two)
  let previous := routingExtension (task.extension raw 0 rw (signedBudgetWords rw exteriorBudget)) dir origin ar.cables ar.cells
  have localClock : ∀ u, ProfileClock (ar:=ar) task.id crew tuple u L.header reader.packetBitCount geoCost
      (deliveryScanTicks dir.entries (R+1) dir.sites) (scan u).val.2 budget := joint_calibrated_clocks (ar:=ar) (G:=machine) (pub:=pub) (reg:=registers) (args:=args)
    (D:=dir) (pp:=rowPriv) (lp:=rowLive) (frame:=A₀.frame) (hdr:=L.header) (α:=α) (ξ:=ξ)
    (atWriter:=fun i => (scan i).val.2) task.id crew tuple word label rcv epoch published empty scanAt (fun i => (writer i).some)
    table originFit (fun _ => rfl) (fun i => pointers i _) sources inputSize pinRoom (fun i => (selected.1 i).1.physical)
    writer₀ (atPub 0) rfl rfl rfl lit headerRoom previous fresh t.size o field off ell ctl profile claims pad (fixedBudget ▸ rawInput 0)
    (received 0).2.1 (fixedBudget ▸ (received 0).2.2.1) (NativeDemands.receiver_val N cell edgeID portID dir original live task.p.privateGap bounds) processors (Nat.le_refl 2) block budget reader.packetBitCount
    geoCost bound (fixedBudget ▸ (fitsClock 0).1) (fun i => (fitsClock i).2)
  intro u
  have count := reader.packetAt_length (sitePlace u)
  have operands := reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
    L t task exteriorBudget u
  apply localClock u (dictionary u) (scan u) operands.2.2.1 (operands.2.1.trans_eq count) copiesFit (spells u)
  · change traceCost ((dictionary u) (sub u)).val.1 ≤ jointBudget reader.packetBitCount rw+(bf u).readTicks+2+
        (pinSetup.slots+17*((bf u).processors*(bf u).literal)+1)+geoCost
    rw [dictAt u,←count]
    exact costFit u
  · rfl
  · exact scanCost u

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Diagonal
open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)
open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine
open ScheduleClock CellMacro.Generator TeamContraction.ProcessorSlots.BootedPinStart
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 9500 in
theorem solution :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (_bounds : dir.DestinationBounds)
    (fixed : Routing.Block (R+1)),
    let first := freeStartWith physical r 32 64 rw (k+1)
    let stripe := Allocation.stripe fresh reserve t.size o field off ell
    let bf := fun i : Fin (R+1) => machine.transferFrame i (args i).header (args i).dst
    let loc := fun i : Fin (R+1) => machine.pinLayout i (args i).ibase (args i).hbase (args i).starbase
    ∀ (regions : JointRoom dir first a (signedBootStripe first) stripe)
      (copiesFit : reader.packetBitCount≤r) (memFit : A₀.next<2^rw) (hw : 0<rw) (three : 2<R+1)
      (hdr : 0<L.header) (cap : L.header≤r*link) (bootClock : ∀ u, packetUnitBudget (args u).advice.count rw
        (bf u) (loc u)≤S.limit.val) (col : Fin indexWidth → Bool) (extWire : {v // PositiveExterior machine args col rw v}),
      let selected := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap bootClock
      let crew := selected.2.choose col extWire
      ∀ tuple : PinStart.JointPrefix task.id (fun i => (crew i).start),
      let rr := NativeDemands.rows N cell edgeID portID dir original live task.p.privateGap
      let cpu := fun i : Fin (R+1) => machine.processorFields i col extWire.val (args i).ibase (args i).hbase (args i).starbase
      let sub := fun i : Fin (R+1) => (tuple i).1
      let pinRun := fun i : Fin (R+1) => (crew i).pins (tuple i).1
      let used := fun i : Fin (R+1) => (crew i).used+traceCost (pinRun i).val.1
      let lib := fun i : Fin (R+1) => install SparseExterior.driver (k+1) (crew i).start.routines
      let init := fun i : Fin (R+1) => processorMemory (cpu i) rw
      let Full := fun i : Fin (R+1) => Returns (withStartup pinGeometry) (pub i) (lib i) (registers i) (init i)
      let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
      let geoCost := GeometryAdviceRate.ticks t.size reserve o field rw
      let cost := fun i : Fin (R+1) => jointBudget (packet₀ i).bits.length rw+(bf i).readTicks+2+
        ((pinSetup.slots+17*(op₀ i).layout.count+1)+geoCost)
      let vst := fun i : Fin (R+1) => PinStart.visits task.id (fun j => (crew j).start) (tuple i)
      ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<ar.cells)
    (_privateTail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (_shape : profile.length=reserve) (_length : header.length=L.header)
    (_ends : ctl+28≤ar.header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs ar.cellStride)<2^rw)
    (_teamCount : ar.teams=R+1) (_processors : 0<r)
    (_guard : SelectedRawWriterRoom ar dir rw exteriorBudget A₀.next reserve t.size o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*dir.teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw A₀.frame link)
    (_fixedBudget : exteriorBudget=TeamScales.exterior ξ r (k+1))
    (_lit : A₀.literal≤TeamScales.literal α (k+1)) (_headerRoom : (L.header:ℝ)≤r*((k+1:ℕ):ℝ)^(24/25:ℝ))
    (_bound : CoreAt α ξ (k+1)) (budget : PhaseCharges)
    (_window : ∀ after : ℕ → ℕ, let lab := LabelIndex.layout A₀.frame after
      lab.cells=ar.cells → lab.cableCount=ar.cables → lab.deliveryCount=rr.length → lab.labels=ar.alphabet →
      2048*(exteriorBudget+(R+1+1)^3+(rr.length+ar.header.d.choose 2)+r+1)≤budget.core ∧
        geoCost+beforeDirectory (R+1) dir.sites dir.entries+
          rawScheduleTicks ar A₀.frame A₀.broadcastBase axis.val R rr.length after≤budget.before)
    (_decoded : ∀ i : Fin (R+1), ∃ (dest : ℕ) (values : Fin o → ℕ) (ret : (Full i)),
      ProfilePaths (withStartup pinGeometry) (crew i).start.guessWidth (pub i) (lib i) (registers i)
        (init i) True (cost i) dest values
        (BootResidence (F:=(cpu i)) A₀ i slot₀ (packet₀ i) (bf i) (args i).advice (pub i) (lib i)
          header (init i) (registers i)) ∧
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub i) ∧
      PublishedPin task dir N cell edgeID portID original live A₀ i slot₀ (packet₀ i) origin task.p.privateGap (bf i)
        header (cpu i) (pub i) (lib i) (sub i) (pinRun i).val.2.1 (pinRun i).val.2.2 ret.val.2.1 ret.val.2.2
          (used i) (traceCost ret.val.1) ∧
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2) ∧
      ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val),
    ∀ u, (crew u).used+traceCost (pinRun u).val.1+traceCost (vst u).profile.val.1+
      traceCost (vst u).routing.val.1≤budget.core+budget.before := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.ChosenReader.reductionHelper930c69f45f57
  | apply OAI.Computability.BorderVNP.Diagonal.ChosenReader.reductionHelper930c69f45f57 <;> assumption
end
