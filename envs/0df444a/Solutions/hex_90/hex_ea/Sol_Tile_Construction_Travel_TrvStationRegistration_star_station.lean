-- Prove2me | solution 1 for Tile.Construction.Travel.TrvStationRegistration.star_station
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:47:22.667174+00:00
-- url     : https://prove2.me/submissions/743aa23f-978e-49ed-a250-7549331ce64c

import Theorems.hex_3e.hex_d1.Thm_Tile_Construction_Passes_Lift_LftTravelReceiver_incoming_char7
import Theorems.hex_64.hex_36.Thm_Tile_Construction_Travel_TrvStationRegistration_incoming_canonical
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Theorems.hex_1b.hex_ed.Thm_Tile_Construction_Travel_TrvStationInverse_travel_station_inverse
import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_15.hex_14.Thm_Tile_Construction_Travel_TrvStationRegistration_f_receiver
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_b5.hex_29.Thm_Tile_Construction_Travel_TrvStationRegistration_SourceGrammar_q6e_base_noV
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- A landing reader emits only its source input and output ports. -/
theorem sound : family.FaceLabelsIn allows := by
  intro i e l h
  change (reader (parity i) false e).map labelSpell = some l at h
  rw [reader_eq_raw] at h
  simp only [rawTile] at h
  split_ifs at h with hz hx
  · exact ⟨parity i, Or.inr ⟨hz, (Option.some.inj h).symm⟩⟩
  · exact ⟨parity i, Or.inl ⟨hx, (Option.some.inj h).symm⟩⟩
  · cases h

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

/-- The installed base inherits its contract from the semantic reader family. -/
theorem installed_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn allows := by
  intro i e l h
  obtain ⟨r, hr⟩ := installed_reindex i
  rw [hr] at h
  exact sound r e l h

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

attribute [local irreducible] stockG

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
theorem framed_sound (F : Tile.Construction.Family.Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) s ∧
        l = Tile.Construction.Frames.Frozen.label j s) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : F.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn
    q6dSourceAllows := by
  exact Tile.Construction.Prefix.Decrement.installed_sound

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simp only [hj, if_false]
    change
        (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Family.FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily q6dSourceAllows
        q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn
        (q6dAllows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem initialLU_mem (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    initialLU μ p ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock := by
  apply (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff (initialLU μ p)).mpr
  apply Or.inl
  apply (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff (initialLU μ p)).mpr
  refine ⟨p,Tile.Construction.Travel.TrvControl.initial (travelMode μ),false,
    Tile.Construction.Travel.TrvReader.readerPos false .lu,?_⟩
  have hr : (Tile.Construction.Travel.TrvReader.readerPos false .lu,initialLU μ p) ∈
      Tile.Construction.Travel.TrvReader.readerPiece p (Tile.Construction.Travel.TrvControl.initial
          (travelMode μ)) false := by
    apply List.mem_map.mpr
    exact ⟨.lu,by simp,rfl⟩
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hr)))

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in allShapesT spellG_comp_tag)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute recv_in allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_name_hasV (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.sourceStateName p s).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.transitionTuple tr).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

attribute [local irreducible] Avoid

theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

theorem trv_name_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvControl.sourceStateName s) := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q n =>
    dsimp only [Tile.Construction.Travel.TrvControl.renderStateName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))
  | header mu => cases mu <;> simp [Tile.Construction.Travel.TrvControl.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ Tile.Construction.Travel.TrvKey.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [Tile.Construction.Travel.TrvControl.renderStateName,
        Tile.Construction.Travel.TrvControl.renderFinalKey, Avoid]

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_bit_avoids (b : Bool) : Avoid '~'
    (Tile.Construction.Travel.TrvSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell, Avoid]

theorem trv_store_avoids (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Travel.TrvSpelling.storeEdgeSpell, Avoid]

theorem trv_scoped_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

theorem trv_tuple_avoids (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                        | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                        | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))

theorem trv_reset_token_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases Tile.Construction.Travel.TrvControl.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

theorem trv_north_avoids (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply trv_north_base_avoids
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_guide_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                     first
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                               first
                                                                                                                   | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                                                   | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                                                                                                   | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                                                                                                   | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_station_avoids (gamma : Tile.Construction.Travel.J.GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true) :
        Avoid '~' (Tile.Construction.Travel.J.spellG gamma) := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Actual source membership determines the full incoming spelling. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
  rw [strTile_eq]
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

theorem incoming_receiving (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    RecvDir (spellG (tag p s b (inLab en))) en.ind := by
  exact Or.inl ⟨_, incoming_canonical p s b en hen, rfl,
    (Tile.Construction.Travel.J.recv_in p s b (allShapesT p b (written s b)) en hen).2⟩

/-- The original receiving domain excludes reset and has the TRV marker. -/
theorem incoming_hasV (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    'V' ∈ (spellG (tag p s b (inLab en))).toList := by
  rcases station_class _ (incoming_canonical p s b en hen) with
    ⟨g, hg⟩ | ⟨q, x, g, hg⟩ | ⟨_, q, x, hg⟩
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_north_hasV g
  · rw [hg]; exact Tile.Construction.Family.FReceivingCompat.trv_guide_hasV q x g
  · have hc := Tile.Construction.Travel.TrvLabelDir.reset_c7 q x
    rw [← hg] at hc
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7 p s b en hen with h | h | h <;>
      exact (absurd (char7_eq h hc) (by decide))

theorem framed_incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot, Equiv.symm_apply_apply, incoming_face p s b en hen, Option.map_some]

/-- The genuine DELAY launch is resolved by the installed directed singleton,
then by the native full TRAVEL inverse.  No initial-state premise is required. -/
theorem gate_receiver (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity)
    (hg : spellG (tag p s b (inLab en)) = Tile.Construction.Family.F0DelayTagged.gateBase mu q)
    (face : u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    u = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by
  have hr : RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
    refine Or.inl ⟨GLab.rdr q
      (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
      (.lo false 3), ?_, ?_, rfl⟩
    · rfl
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q
  have hd : en.ind = zm := Tile.Construction.Travel.TrvLabelDir.recvDir_functional
    (hg ▸ incoming_receiving p s b en hen) hr
  have hrot : rot f en.ind = zm := by
    rw [hd]
    fin_cases f <;> rfl
  have hf : u zm = some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase mu q, f)) := by
    rw [← hrot, face, framed_incoming_face p s b en hen f, hg]
    rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  have hm : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase mu q, f))) := by
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre] at hm
  have he : u = Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f mu q :=
    Finset.mem_singleton.mp hm
  have hface : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU mu q)
      (rot f en.ind) = Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
          (rot f en.ind) := by
    simpa only [he, Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU] using face
  exact he.trans (Tile.Construction.Travel.TrvStationInverse.travel_station_inverse p s b en hen
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU mu q)
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU_mem mu q) f f hface)

namespace SourceGrammar

theorem append {a b : String} (ha : NoV a) (hb : NoV b) : NoV (a ++ b) := by
  simpa only [NoV, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem nat (n : Nat) : NoV (toString n) := by
  intro h
  exact (by decide : ('V').isDigit ≠ true)
    (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h))

theorem conditional (P : Prop) [Decidable P] {a b : String}
    (ha : NoV a) (hb : NoV b) : NoV (if P then a else b) := by
  split <;> assumption

theorem bits_noV (w : List Bool) : NoV (Tile.Construction.Prefix.State.bitsCode w) := by
  induction w with
  | nil => change NoV ""; unfold NoV; decide
  | cons b w ih =>
    cases b <;> dsimp only [Tile.Construction.Prefix.State.bitsCode] <;>
      apply append <;> first | exact ih | (unfold NoV; decide)

theorem q6_name_noV (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_bool_noV (b : Bool) : NoV (Tile.Construction.Prefix.ProbeState.boolCode
    b) := by
  cases b <;> unfold NoV Tile.Construction.Prefix.ProbeState.boolCode <;> decide

theorem probe_name_noV (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_state_noV (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoV (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_transition_noV (t : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoV (Tile.Construction.Prefix.Spelling.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell,
      Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_store_noV (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoV (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by
  cases e <;> unfold NoV Tile.Construction.Prefix.Spelling.storeEdgeSpell <;> decide

theorem q6_north_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoV (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.paritySpell,
    Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_guide_noV (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoV (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell,
    Tile.Construction.Prefix.Spelling.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem q6_reset_noV (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoV (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Structural induction retains the original recursive downDown labels;
there is no bound or enumeration of Q6 states or words. -/
theorem q6_label_noV (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.Spelling.labelSpell g).toList := by
  change NoV _
  induction g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
    Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell]
  all_goals repeat first | assumption | ((
                                            first
                                                | with_reducible_and_instances
                                                    apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                                | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                                | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                                | with_reducible
                                                    exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                                | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_state_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoV (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_transition_noV (t : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoV (Tile.Construction.Prefix.ProbeReader.transitionSpell t) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                 | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                 | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                 | with_reducible
                     exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                 | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_north_noV (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoV (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
    Tile.Construction.Prefix.ProbeReader.bitSpell]
  all_goals repeat first | ((
                               first
                                   | with_reducible_and_instances
                                       apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                   | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                   | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                   | with_reducible
                                       exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                   | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide))) | split

theorem probe_guide_noV (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoV (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_noV (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoV (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- The PROBE source constructor grammar shares the same invariant, with
arbitrary original state prefixes and countdown values. -/
theorem probe_label_noV (g : Tile.Construction.Prefix.ProbeReader.Label) :
    'V' ∉ (Tile.Construction.Prefix.ProbeReader.labelSpell g).toList := by
  change NoV _
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
    Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_namespace_noV (l : String) (h : NoV l) :
    NoV (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  repeat first | assumption | ((
                                  first
                                      | with_reducible_and_instances
                                          apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                                      | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                                      | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                                      | with_reducible
                                          exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                                      | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_first_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_final_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    NoV (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem reset_edge_noV (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    NoV (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.edgeStem,
    Tile.Construction.Prefix.WorkingReset.namespaceReset]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Working-reset namespace wrapping is used only on its actual source
arguments; an unrestricted arbitrary String would not imply this invariant. -/
theorem reset_role_noV (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : NoV l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_final_noV _
      | with_reducible exact reset_edge_noV _ _
  | inr b =>
    cases b <;> simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
      Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_noV _
      | with_reducible exact reset_namespace_noV _ (by unfold NoV; decide)

theorem return_port_noV (a : Tile.Construction.Prefix.Return.Port) :
    NoV (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                           | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                           | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                           | with_reducible
                               exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                           | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem probe_reset_port_noV (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoV (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_noV (.north (.lo (!b) .head 3))
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
          Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

theorem seal_port_noV (a : Tile.Construction.Prefix.SealLN.Port) :
    NoV (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_noV (.north (.lo false .head 3))
  | edge ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.phaseName,
      Tile.Construction.Prefix.SealLN.oddNamespace]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.append
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.nat _
                             | with_reducible apply @Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.conditional
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.bits_noV _
                             | with_reducible exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_bool_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_name_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_store_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.q6_reset_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_state_noV _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_transition_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_north_noV _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_guide_noV _ _ _
                             | with_reducible
                                 exact Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.probe_reset_noV _
                             | (unfold Tile.Construction.Travel.TrvStationRegistration.SourceGrammar.NoV; decide)))

/-- Complete original Z10B core source walk. The source seed and DROP
branches remain separate because their PRIVATE strings can contain V. -/
theorem q6_core_noV : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l => 'V' ∉ l.toList) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_noV r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_noV m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_noV m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoV m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_noV a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact append (hbase _ m hm) (by unfold NoV; decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_noV m

/-- A physical suffix preserves the semantic marker exclusion. -/
theorem frame_noV (a : String) (h : NoV a) (f : Fin 4) :
    NoV (Tile.Construction.Frames.Frozen.label f a) := by
  unfold NoV at h ⊢
  fin_cases f <;> simp [Tile.Construction.Frames.Frozen.label,
                      Tile.Construction.Frames.Frozen.suffix, String.toList_append, h] <;> decide

/-- A V-free original source face cannot be the actual station input,
under independent original frame choices. -/
theorem noV_ne_incoming (a : String) (h : 'V' ∉ a.toList) (j : Fin 4)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (spellG (tag p s b (inLab en))) := by
  intro equal
  have has : 'V' ∈ (Tile.Construction.Frames.Frozen.label f
      (spellG (tag p s b (inLab en)))).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (incoming_hasV p s b en hen)
  exact frame_noV a h j (equal.symm ▸ has)

end SourceGrammar

theorem no_tilde_frame (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;> simp [Tile.Construction.Frames.Frozen.label,
                      Tile.Construction.Frames.Frozen.suffix, String.toList_append, h] <;> decide

theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem mode_marker (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port =>
    exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

theorem gate_receiving (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

theorem boundary_non_gate (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  have tagged : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

/-- The nongate fold keeps the intrinsic DELAY gate tag. All other actual
labels have a mode marker, except the literal unused excursion fallback. -/
theorem delay_boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en))) := by
  intro equal
  by_cases gate : ∃ mu q, g = .gate mu q
  · obtain ⟨mu, q, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_receiving mu q))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (incoming_receiving p s b en hen))
          equal).2
    exact notGate mu q bases.symm
  have nongate : ∀ mu q, g ≠ .gate mu q := by
    intro mu q same; exact gate ⟨mu, q, same⟩
  rw [boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu q k i, g = .excursion mu q k i
  · obtain ⟨mu, q, k, i, rfl⟩ := excursion
    exact SourceGrammar.noV_ne_incoming "UNUSED-EXCURSION-LABEL" (by decide)
      j p s b en hen f equal
  have nonexcursion : ∀ mu q k i, g ≠ .excursion mu q k i := by
    intro mu q k i same; exact excursion ⟨mu, q, k, i, same⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker g nongate nonexcursion)
  have avoids : '~' ∉ (Tile.Construction.Frames.Frozen.label f
      (spellG (tag p s b (inLab en)))).toList :=
    no_tilde_frame _ (Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids _
      (incoming_canonical p s b en hen)) f
  exact avoids (equal ▸ has)

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

theorem name_prefix (s : State) :
    ∃ tail, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ tail := by
  obtain ⟨tail, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  rw [String.toList_append]
  rw [show ("TRV.").toList = ['T', 'R', 'V', '.'] by decide]
  rw [String.toList_ofList]
  exact h

theorem north (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    StemIn heads (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨tail, h⟩ := name_prefix s
    cases p <;> dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,
          Tile.Construction.Travel.TrvSpelling.sourceStateName,
      Tile.Construction.Travel.TrvSpelling.paritySpell] <;> rw [h]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                             | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | _ =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                             | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))

theorem guide (p : Parity) (s : State) (g :
    Tile.Construction.Travel.TrvSpelling.GuidePort) :
    StemIn heads (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g with
  | fork =>
    obtain ⟨tail, h⟩ := name_prefix s
    cases p <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell,
      Tile.Construction.Travel.TrvSpelling.paritySpell] <;> rw [h]
    all_goals try simp only [← String.append_assoc, String.reduceAppend]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                             | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))
  | _ =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances apply Tile.Construction.Family.OwnedCore.StemIn.append
                             | exact Tile.Construction.Family.OwnedCore.StemIn.lit (by decide)))

/-- The head grammar is derived from the actual entry and excludes only
its impossible local reset alternative. -/
theorem incoming (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    HeadIn heads (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  apply HeadIn.of_stemIn
  apply StemIn.append
  rcases station_class _ (incoming_canonical p s b en hen) with
    ⟨g, hg⟩ | ⟨q, x, g, hg⟩ | ⟨_, q, x, hg⟩
  · rw [hg]; exact north g
  · rw [hg]; exact guide q x g
  · have hc := Tile.Construction.Travel.TrvLabelDir.reset_c7 q x
    rw [← hg] at hc
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7 p s b en hen with h | h | h <;>
      exact (absurd (char7_eq h hc) (by decide))

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

theorem regular_ne_grammar_bgate : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, bgate_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                    exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                        (by decide +kernel)))⟩

theorem regular_ne_grammar_bgateSide : ∀ side j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro side j
  exact ⟨_, bgateSide_grammar side j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                             exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                 (by decide +kernel)))⟩

theorem regular_ne_grammar_cbp : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro side
  exact ⟨_, cbp_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_cdprime : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.cdprime j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, cdprime_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                          (by decide +kernel)))⟩

theorem regular_ne_grammar_drp : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                                               exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                   (by decide +kernel)))⟩

theorem regular_ne_grammar_fan : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan side)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro side
  exact ⟨_, fan_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_fup : ∀ side, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup side)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro side
  exact ⟨_, fup_grammar side, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_leg : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.leg j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, leg_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                      (by decide +kernel)))⟩

theorem regular_ne_grammar_originGate : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originGate j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, originGate_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                             (by decide +kernel)))⟩

theorem regular_ne_grammar_originProbeRace : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originProbeRace j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, originProbeRace_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                  (by decide +kernel)))⟩

theorem regular_ne_grammar_originRetCd : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originRetCd j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, originRetCd_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                          exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                              (by decide +kernel)))⟩

theorem regular_ne_grammar_originSeal : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.originSeal j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, originSeal_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                         exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                             (by decide +kernel)))⟩

theorem regular_ne_grammar_q6eStitch : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, q6eStitch_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                            (by decide +kernel)))⟩

theorem regular_ne_grammar_race55 : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, race55_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))⟩

theorem regular_ne_grammar_ret : ∀ j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro j
  exact ⟨_, ret_grammar j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                  exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                      (by decide +kernel)))⟩

theorem regular_ne_grammar_retSide : ∀ side j, ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.retSide side j)) ∧
      ∀ a ∈ P, Sep a heads := by
  intro side j
  exact ⟨_, retSide_grammar side j, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                           exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                               (by decide +kernel)))⟩

theorem regular_ne_grammar_seed : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family (.seed)) ∧
      ∀ a ∈ P, Sep a heads := by
  exact ⟨_, seed_grammar, by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                 exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                     (by decide +kernel)))⟩

/-- Reuse the checked original catalogue source grammars, preserving all
arbitrary payloads behind their literal heads. The four shared-source
families are handled separately by their actual semantic generators. -/
theorem regular_ne (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j) (nonD : ∀ j, family ≠ .q6d j)
    (nonE : ∀ j, family ≠ .q6e j) (nonZ : ∀ j, family ≠ .z10b j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  have grammar : ∃ P, StemGrammar P (Tile.Construction.Labels.Inventory.r5Inventory.family family) ∧
      ∀ a ∈ P, Sep a heads := by
    cases family with
    | bgate j => exact regular_ne_grammar_bgate j
    | bgateSide side j => exact regular_ne_grammar_bgateSide side j
    | cbp side => exact regular_ne_grammar_cbp side
    | cdprime j => exact regular_ne_grammar_cdprime j
    | drp j => exact regular_ne_grammar_drp j
    | f j => exact (nonF j rfl).elim
    | fan side => exact regular_ne_grammar_fan side
    | fup side => exact regular_ne_grammar_fup side
    | leg j => exact regular_ne_grammar_leg j
    | originGate j => exact regular_ne_grammar_originGate j
    | originProbeRace j => exact regular_ne_grammar_originProbeRace j
    | originRetCd j => exact regular_ne_grammar_originRetCd j
    | originSeal j => exact regular_ne_grammar_originSeal j
    | q6d j => exact (nonD j rfl).elim
    | q6eStitch j => exact regular_ne_grammar_q6eStitch j
    | q6e j => exact (nonE j rfl).elim
    | race55 j => exact regular_ne_grammar_race55 j
    | ret j => exact regular_ne_grammar_ret j
    | retSide side j => exact regular_ne_grammar_retSide side j
    | seed => exact regular_ne_grammar_seed
    | z10b j => exact (nonZ j rfl).elim
  obtain ⟨P, source, separate⟩ := grammar
  intro equal
  exact not_headIn_of_stemIn separate (source t owned e _ equal)
    (incoming p s b en hen f)

namespace Z10Source

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn zheads (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn zheads Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn zheads l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn zheads (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn zheads (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn zheads (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn zheads Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn zheads ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationForeign Tile.Construction.Family.ProbeTailOwnForeign Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in (
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn zheads l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

end Z10Source

/-- The Q6D original HEAD source is decoded, rather than inferred from its
orientation or a finite row number. -/
theorem q6d_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ equal
  obtain ⟨q, source⟩ := source
  rcases source with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact SourceGrammar.noV_ne_incoming _ (SourceGrammar.q6_label_noV _) j
      p s b en hen f render.symm

/-- Q6E uses the entire original source union and actual frame image. -/
theorem q6e_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨u, hu, d, a, source, render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i
      e _ equal
  obtain ⟨k, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  exact SourceGrammar.noV_ne_incoming a
    (SourceGrammar.q6e_base_noV k d a source) j p s b en hen f render.symm

/-- The actual Z10B seed/DROP source has separating heads; the actual core
uses the independently checked semantic discriminator. -/
theorem z10_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j
      i e _ equal
  rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · have query := incoming p s b en hen f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := Z10Source.zheads) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                               exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                   (by decide +kernel))))
      ((Z10Source.seed_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Seed.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · have query := incoming p s b en hen f
    rw [← render] at query
    exact not_headIn_of_stemIn (P := Z10Source.zheads) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                               exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                   (by decide +kernel))))
      ((Z10Source.drop_stem _ (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.FrameZero.Drop.family i)
        _ a hi).append (Tile.Construction.Frames.Frozen.suffix j)) query
  · exact SourceGrammar.noV_ne_incoming a (SourceGrammar.q6_core_noV i _ a hi)
      j p s b en hen f render

/-- Exhaustive original pre-P5 inventory fold. Only F returns a receiver;
all non-F constructors are excluded by their original source generators. -/
theorem nonF_ne (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  by_cases hd : ∃ j, family = .q6d j
  · obtain ⟨j, rfl⟩ := hd
    exact q6d_ne j t owned e p s b en hen f
  by_cases he : ∃ j, family = .q6e j
  · obtain ⟨j, rfl⟩ := he
    exact q6e_ne j t owned e p s b en hen f
  by_cases hz : ∃ j, family = .z10b j
  · obtain ⟨j, rfl⟩ := hz
    exact z10_ne j t owned e p s b en hen f
  exact regular_ne family nonF (fun j h => hd ⟨j,h⟩) (fun j h => he ⟨j,h⟩)
    (fun j h => hz ⟨j,h⟩) t owned e p s b en hen f

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

theorem fresh_head (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    StemIn ["!"] (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame, ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply StemIn.append
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') := by
    unfold Tile.Construction.Passes.Delay.DepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList
        (['!'] ++ List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

theorem new_receiver_ne (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) (p : Parity) (s : State)
        (b : Bool)
    (en : Ent) (hen : en ∈ entsT p b (written s b)) (f : Fin 4)
    (notGate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
        Tile.Construction.Family.F0DelayTagged.gateBase mu q) :
    t (rot f en.ind) ≠ Tile.Construction.Frames.Frozen.tile f (strTile p s b en)
        (rot f en.ind) := by
  intro equal
  rw [framed_incoming_face p s b en hen f] at equal
  obtain ⟨a, j, i, rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    reset | fresh | final
  · exact delay_boundary_ne _ j p s b en hen f notGate reset.2.2.symm
  · obtain ⟨n, spelling⟩ := fresh
    have query := QueryHeads.incoming p s b en hen f
    rw [spelling] at query
    exact not_headIn_of_stemIn (P := ["!"]) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                    exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                        (by decide +kernel)))) (fresh_head _ j) query
  · obtain ⟨d, label, final, direction, spelling⟩ := final
    exact delay_boundary_ne label j p s b en hen f notGate spelling.symm

theorem seam_receiver_ne (j : Fin 4) (q : Bool)
    (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) := by
  intro face
  rw [framed_incoming_face p s b en hen f] at face
  by_cases output : rot f en.ind = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir
      j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    have query := QueryHeads.incoming p s b en hen f
    rw [← same] at query
    exact not_headIn_of_stemIn (P := seamStems) (by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                            (by decide +kernel))))
      (seam_grammar (j+2) q) query
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact QueryHeads.nonF_ne (.z10b j) (by intro k h; cases h)
      _ old _ p s b en hen f face

/-- Whole installed inventory inverse on the actual receiving face, for
exactly the same physical tile supplied by membership. No inventory frame
closure or designated source-owner assumption is used. -/
theorem star_station_proof (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    u = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) := by
  by_cases gate : ∃ mu q, spellG (tag p s b (inLab en)) =
      Tile.Construction.Family.F0DelayTagged.gateBase mu q
  · obtain ⟨mu, q, equal⟩ := gate
    exact gate_receiver p s b en hen u hu f mu q equal face
  have nongate : ∀ mu q, spellG (tag p s b (inLab en)) ≠
      Tile.Construction.Family.F0DelayTagged.gateBase mu q := by
    intro mu q equal; exact gate ⟨mu, q, equal⟩
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old, surviving⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, surviving⟩ | ⟨j, q, side, rfl⟩
    · obtain ⟨family, source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j, rfl⟩ := isF
        exact f_receiver j u source p s b en hen f nongate face
      · rw [framed_incoming_face p s b en hen f] at face
        exact (QueryHeads.nonF_ne family (fun j equal => isF ⟨j,equal⟩)
          u source _ p s b en hen f face).elim
    · exact (seam_receiver_ne j q p s b en hen f face).elim
  · exact (new_receiver_ne u fresh p s b en hen f nongate face).elim

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvStationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (ym yp xm xp zm zp) in
open Tile.Construction.Travel.TrvControl (State written) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK) in
open Tile.Construction.Travel.TrvStationOrient (strTile rot) in
open Tile.Construction.Travel.TrvLabelDir (RecvDir) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
theorem solution :
    ∀ (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f : Fin 4)
    (face : u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)),
    u = Tile.Construction.Frames.Frozen.tile f (strTile p s b en) :=
  @Tile.Construction.Travel.TrvStationRegistration.star_station_proof
end
