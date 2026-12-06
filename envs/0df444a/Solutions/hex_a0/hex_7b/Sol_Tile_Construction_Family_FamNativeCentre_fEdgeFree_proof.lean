-- Prove2me | solution 1 for Tile.Construction.Family.FamNativeCentre.fEdgeFree_proof
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:01:20.831685+00:00
-- url     : https://prove2.me/submissions/bde24f19-fb8f-425f-946a-eaf2d3a8324d

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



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

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

/-- Membership: a standard frame generator, or (on odd frames) a source role's standard
image, which is itself a frame generator. -/
theorem mem_stock_family_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family j).stock ↔
      (∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t) ∨
      ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
        seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) = t) := by
  rw [← mem_stock_baseFamily_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨-, r, rfl⟩)
    · exact h
    · exact seedRuntimeImage_mem_base j r

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).gen i ∈
      (Tile.Construction.Family.F0.family j).stock := Tile.Construction.Family.Family.mem_stock.mpr
          ⟨i, rfl⟩
  rcases (Tile.Construction.Family.F0.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (Tile.Construction.Family.F0.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Family.FEdgeFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep)

namespace FEdgeStructuralProof

theorem CentreStem.lit {ℓ : String} (h : CentreSep ℓ) : CentreStem ℓ :=
  ⟨ℓ, "", h, by simp⟩

theorem CentreStem.append {ℓ : String} (h : CentreStem ℓ) (x : String) :
    CentreStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem CentreStem.ne_edge {ℓ : String} (h : CentreStem ℓ) {L : String}
    (hL : ∃ tail, L = edgeStem ++ tail) : ℓ ≠ L := by
  obtain ⟨p, rest, ⟨hpc, hcp⟩, rfl⟩ := h
  intro heq
  obtain ⟨tail, htail⟩ := hL
  have hab : p.toList ++ rest.toList = edgeStem.toList ++ tail.toList := by
    simpa only [String.toList_append] using congrArg String.toList (heq.trans htail)
  have hp : p.toList <+: edgeStem.toList ++ tail.toList := ⟨rest.toList, hab⟩
  have hc : edgeStem.toList <+: edgeStem.toList ++ tail.toList :=
    List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hc with h' | h'
  · exact hpc h'
  · exact hcp h'

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : CentreStem (northPortSpell g) := by
  cases
      g <;> ((try simp only [←
              String.append_assoc]) <;> ((repeat (first | unfold northPortSpell | (first | unfold northBase | (fail "r5fe_unfold: nothing to unfold"))))) <;> (try dsimp only) <;> (try simp only [←
              String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : CentreStem (guidePortSpell p next g) := by
  cases g <;> ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold guidePortSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    CentreStem (resetStartSpell p s) := by
  ((try simp only [←
      String.append_assoc]) <;> ((repeat (first | unfold resetStartSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [←
      String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (resetStart p k) := by
  ((try simp only [←
      String.append_assoc]) <;> ((repeat (first | unfold resetStart | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [←
      String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (routeLabel k family fields) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold"))))) <;> (try dsimp only) <;> (try simp only [←
      String.append_assoc]))
  repeat (first | exact CentreStem.lit h | apply CentreStem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (b : Bool) :
    CentreStem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    CentreStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (nextLaunch p k) := by
  cases k <;>
    ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold nextLaunch | (first | unfold trvLaunch | (first | unfold delayLaunch | (first | unfold tdmLaunch | (first | unfold tdnLaunch | (first | unfold northPortSpell | (first | unfold northBase | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (first | unfold Tile.Construction.Passes.Tdm.North.lo | (first | unfold Tile.Construction.Passes.Tdm.North.localLab | (first | unfold Tile.Construction.Passes.Tdm.North.baseLab | (first | unfold Tile.Construction.Passes.Tdm.North.rawLab | (first | unfold Tile.Construction.Passes.Tdm.Core.modeSpell | (fail "r5fe_unfold: nothing to unfold")))))))))))))))))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : CentreStem a) (hb : CentreStem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : CentreStem a) (hb : CentreStem b)
    (hc : CentreStem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

section DLY

open Tile.Construction.Passes.Delay.Core

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (fail "r5fe_unfold: nothing to unfold")))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  | guide μ p next port =>
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell | (fail "r5fe_unfold: nothing to unfold")))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  | excursion μ p k port =>
    ((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (fail "r5fe_unfold: nothing to unfold")))))
    (try dsimp only)
    exact CentreStem.lit (by decide)
  | resetStart μ p token =>
    (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell | (fail "r5fe_unfold: nothing to unfold")))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc]))
    ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.WestSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.WestSpelling.portSpell | (fail "r5fe_unfold: nothing to unfold"))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  | route μ p k port =>
    cases port <;>
      (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.spell | (first | unfold Tile.Construction.Passes.Delay.Spelling.routeSpell | (first | unfold Tile.Construction.Passes.Delay.Spelling.routePortSpell | (fail "r5fe_unfold: nothing to unfold"))))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  | gate μ p =>
    (((repeat (first | unfold Tile.Construction.Family.F0DelayTagged.taggedSpell | (first | unfold Tile.Construction.Family.F0DelayTagged.gateBase | (first | unfold Tile.Construction.Passes.Delay.WestSpelling.paritySpell | (fail "r5fe_unfold: nothing to unfold")))))) <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc]))
    ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => CentreStem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : CentreStem ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest, hp.1, rfl⟩

/-- **Copy spelling keeps the stem.** The two LFT1 renamings cannot touch a
good stem, and the mode suffix only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : CentreStem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
      (by decide) h2
  refine ⟨p, t2 ++ "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu, hs, ?_⟩
  ((try simp only [ht1, ht2, String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell | (first | unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell | (first | unfold Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [ht1, ht2, String.append_assoc]))

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g <;>
    ((try simp only [←
        String.append_assoc]) <;> ((repeat (first | unfold northPortSpell | (first | unfold northBase | (fail "r5fe_unfold: nothing to unfold"))))) <;> (try dsimp only) <;> (try simp only [←
        String.append_assoc])) <;>
    ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> (((repeat (first | unfold guidePortSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)) <;> ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  (((repeat (first | unfold resetStartSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  (((repeat (first | unfold resetStart | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  (((repeat (first | unfold tailFork | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  (((repeat (first | unfold lowerStart | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  (((repeat (first | unfold westIn | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  (((repeat (first | unfold westArrive | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  (((repeat (first | unfold upperStart | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  (((repeat (first | unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  (((repeat (first | unfold shearLabel | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact LStem.lit (by decide) | apply LStem.append)))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn CentreStem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn CentreStem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j
                                            mu t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j :
    Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        CentreStem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · (((repeat (first | unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))
  · ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Travel.TrvRoute.trvLaunch | (first | unfold Tile.Construction.Travel.TrvSpelling.northPortSpell | (first | unfold Tile.Construction.Travel.TrvSpelling.northBase | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc]))
    ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem allIn_copyOrderedPass (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn CentreStem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn CentreStem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu
        b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => CentreStem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : CentreStem a) (μ : Mode) :
    CentreStem (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String) :
    CentreStem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab
  apply modeSpell_stem
  ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : CentreStem (Tile.Construction.Passes.Tdm.North.localLab j μ p family
        fields) :=
  baseLab_stem _ _ _

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String) :
    CentreStem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    CentreStem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := localLab_stem _ _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := localLab_stem _ _ _ _ _

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : CentreStem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    CentreStem (guidePortSpell j p g) := by
  cases g <;> (((repeat (first | unfold guidePortSpell | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)) <;> ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem shearSpelling_stem (c : String) (k : Nat) :
    CentreStem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · (((repeat (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only))
    ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : CentreStem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, CentreStem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n)) (hg : CentreStem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α)
    (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α)
    (f : α → List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact localLab_stem _ _ _ _ _
                                                                                     | exact transitionLab_stem _ _ _ _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact localLab_stem _ _ _ _ _
                                                                                       | exact transitionLab_stem _ _ _ _ _ _
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | exact localLab_stem _ _ _ _ _
                       | exact transitionLab_stem _ _ _ _ _ _
                       | exact bridgeLab_stem _ _ _ _ _ _
                       | exact shearSpelling_stem _ _
                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | exact localLab_stem _ _ _ _ _
                        | exact transitionLab_stem _ _ _ _ _ _
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact localLab_stem _ _ _ _ _
                                                                                       | exact transitionLab_stem _ _ _ _ _ _
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_stem _ _ _ _
            | exact sa_stem _ _ _ _
            | exact localLab_stem _ _ _ _ _
            | exact transitionLab_stem _ _ _ _ _ _
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | exact localLab_stem _ _ _ _ _
                      | exact transitionLab_stem _ _ _ _ _ _
                      | exact bridgeLab_stem _ _ _ _ _ _
                      | exact shearSpelling_stem _ _
                      | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact localLab_stem _ _ _ _ _
                                                                                     | exact transitionLab_stem _ _ _ _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact localLab_stem _ _ _ _ _
        | exact transitionLab_stem _ _ _ _ _ _
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | exact localLab_stem _ _ _ _ _
                         | exact transitionLab_stem _ _ _ _ _ _
                         | exact bridgeLab_stem _ _ _ _ _ _
                         | exact shearSpelling_stem _ _
                         | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact localLab_stem _ _ _ _ _
        | exact transitionLab_stem _ _ _ _ _ _
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FamNativeCentre Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Construction.Seed.RootedNative in (repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append))))))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : CentreStem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem northBase_stem (raw : String) : CentreStem (northBase raw) := by
  unfold northBase; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : CentreStem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo; exact northBase_stem _

theorem q6serLaunch_stem (p : Parity) : CentreStem (q6serLaunch p) := by
  unfold q6serLaunch; exact northBase_stem _

theorem nextLaunch_stem (j : Pass) (p : Parity) : CentreStem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

theorem shear_stem (crossed : String) (k : Nat) : CentreStem (shearSpelling crossed k) := by
  unfold shearSpelling; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem guideIn_stem (j : Pass) (p : Parity) : CentreStem (guideIn j p) := by
  unfold guideIn; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) :
    CentreStem (guideEdge j p k) := by
  unfold guideEdge; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem guideFork_stem (j : Pass) (p : Parity) : CentreStem (guideFork j p) := by
  unfold guideFork; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem resetStart_stem (j : Pass) (p : Parity) : CentreStem (resetStart j p) := by
  unfold resetStart; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem baseLab_stem (family : String) (fields : List String) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab; exact northBase_stem _

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((CentreStem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.tailEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem tailFork_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.lowerEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem westIn_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.westEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

theorem westArrive_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]) <;> ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.headEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fe_unfold: nothing to unfold")))))) <;> (try dsimp only) <;> (try simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact CentreStem.lit (by decide) | apply CentreStem.append)))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact localLab_stem _ _ _ _
                                                                                              | exact transitionLab_stem _ _ _ _ _
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact lo_stem _ _ _
                                   | exact nextLaunch_stem _ _
                                   | exact shear_stem _ _
                                   | exact guideIn_stem _ _
                                   | exact guideEdge_stem _ _ _
                                   | exact guideFork_stem _ _
                                   | exact resetStart_stem _ _
                                   | exact localLab_stem _ _ _ _
                                   | exact transitionLab_stem _ _ _ _ _
                                   | exact sa_stem _ _ _
                                   | exact bridgeLab_stem _ _ _ _ _
                                   | exact tailEdge_stem _ _ _
                                   | exact tailFork_stem _ _
                                   | exact lowerStart_stem _ _ _
                                   | exact lowerEdge_stem _ _ _ _
                                   | exact westIn_stem _ _
                                   | exact westEdge_stem _ _ _
                                   | exact westArrive_stem _ _
                                   | exact upperStart_stem _ _
                                   | exact headEdge_stem _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact lo_stem _ _ _
                                                                        | exact nextLaunch_stem _ _
                                                                        | exact shear_stem _ _
                                                                        | exact guideIn_stem _ _
                                                                        | exact guideEdge_stem _ _ _
                                                                        | exact guideFork_stem _ _
                                                                        | exact resetStart_stem _ _
                                                                        | exact localLab_stem _ _ _ _
                                                                        | exact transitionLab_stem _ _ _ _ _
                                                                        | exact sa_stem _ _ _
                                                                        | exact bridgeLab_stem _ _ _ _ _
                                                                        | exact tailEdge_stem _ _ _
                                                                        | exact tailFork_stem _ _
                                                                        | exact lowerStart_stem _ _ _
                                                                        | exact lowerEdge_stem _ _ _ _
                                                                        | exact westIn_stem _ _
                                                                        | exact westEdge_stem _ _ _
                                                                        | exact westArrive_stem _ _
                                                                        | exact upperStart_stem _ _
                                                                        | exact headEdge_stem _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact lo_stem _ _ _
            | exact nextLaunch_stem _ _
            | exact shear_stem _ _
            | exact guideIn_stem _ _
            | exact guideEdge_stem _ _ _
            | exact guideFork_stem _ _
            | exact resetStart_stem _ _
            | exact localLab_stem _ _ _ _
            | exact transitionLab_stem _ _ _ _ _
            | exact sa_stem _ _ _
            | exact bridgeLab_stem _ _ _ _ _
            | exact tailEdge_stem _ _ _
            | exact tailFork_stem _ _
            | exact lowerStart_stem _ _ _
            | exact lowerEdge_stem _ _ _ _
            | exact westIn_stem _ _
            | exact westEdge_stem _ _ _
            | exact westArrive_stem _ _
            | exact upperStart_stem _ _
            | exact headEdge_stem _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact lo_stem _ _ _
                                                                                         | exact nextLaunch_stem _ _
                                                                                         | exact shear_stem _ _
                                                                                         | exact guideIn_stem _ _
                                                                                         | exact guideEdge_stem _ _ _
                                                                                         | exact guideFork_stem _ _
                                                                                         | exact resetStart_stem _ _
                                                                                         | exact localLab_stem _ _ _ _
                                                                                         | exact transitionLab_stem _ _ _ _ _
                                                                                         | exact sa_stem _ _ _
                                                                                         | exact bridgeLab_stem _ _ _ _ _
                                                                                         | exact tailEdge_stem _ _ _
                                                                                         | exact tailFork_stem _ _
                                                                                         | exact lowerStart_stem _ _ _
                                                                                         | exact lowerEdge_stem _ _ _ _
                                                                                         | exact westIn_stem _ _
                                                                                         | exact westEdge_stem _ _ _
                                                                                         | exact westArrive_stem _ _
                                                                                         | exact upperStart_stem _ _
                                                                                         | exact headEdge_stem _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _
  · split
    · exact transitionLab_stem _ _ _ _ _
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact lo_stem _ _ _
                                                                          | exact nextLaunch_stem _ _
                                                                          | exact shear_stem _ _
                                                                          | exact guideIn_stem _ _
                                                                          | exact guideEdge_stem _ _ _
                                                                          | exact guideFork_stem _ _
                                                                          | exact resetStart_stem _ _
                                                                          | exact localLab_stem _ _ _ _
                                                                          | exact transitionLab_stem _ _ _ _ _
                                                                          | exact sa_stem _ _ _
                                                                          | exact bridgeLab_stem _ _ _ _ _
                                                                          | exact tailEdge_stem _ _ _
                                                                          | exact tailFork_stem _ _
                                                                          | exact lowerStart_stem _ _ _
                                                                          | exact lowerEdge_stem _ _ _ _
                                                                          | exact westIn_stem _ _
                                                                          | exact westEdge_stem _ _ _
                                                                          | exact westArrive_stem _ _
                                                                          | exact upperStart_stem _ _
                                                                          | exact headEdge_stem _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact lo_stem _ _ _
                                        | exact nextLaunch_stem _ _
                                        | exact shear_stem _ _
                                        | exact guideIn_stem _ _
                                        | exact guideEdge_stem _ _ _
                                        | exact guideFork_stem _ _
                                        | exact resetStart_stem _ _
                                        | exact localLab_stem _ _ _ _
                                        | exact transitionLab_stem _ _ _ _ _
                                        | exact sa_stem _ _ _
                                        | exact bridgeLab_stem _ _ _ _ _
                                        | exact tailEdge_stem _ _ _
                                        | exact tailFork_stem _ _
                                        | exact lowerStart_stem _ _ _
                                        | exact lowerEdge_stem _ _ _ _
                                        | exact westIn_stem _ _
                                        | exact westEdge_stem _ _ _
                                        | exact westArrive_stem _ _
                                        | exact upperStart_stem _ _
                                        | exact headEdge_stem _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact nextLaunch_stem _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact localLab_stem _ _ _ _
                                      | exact transitionLab_stem _ _ _ _ _
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact nextLaunch_stem _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact localLab_stem _ _ _ _
                                      | exact transitionLab_stem _ _ _ _ _
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact lo_stem _ _ _
                                    | exact nextLaunch_stem _ _
                                    | exact shear_stem _ _
                                    | exact guideIn_stem _ _
                                    | exact guideEdge_stem _ _ _
                                    | exact guideFork_stem _ _
                                    | exact resetStart_stem _ _
                                    | exact localLab_stem _ _ _ _
                                    | exact transitionLab_stem _ _ _ _ _
                                    | exact sa_stem _ _ _
                                    | exact bridgeLab_stem _ _ _ _ _
                                    | exact tailEdge_stem _ _ _
                                    | exact tailFork_stem _ _
                                    | exact lowerStart_stem _ _ _
                                    | exact lowerEdge_stem _ _ _ _
                                    | exact westIn_stem _ _
                                    | exact westEdge_stem _ _ _
                                    | exact westArrive_stem _ _
                                    | exact upperStart_stem _ _
                                    | exact headEdge_stem _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS
    (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (((repeat (first | unfold Tile.Construction.Passes.Tdn.GuideFork.guideRelabel | (fail "r5fe_unfold: nothing to unfold")))) <;> (try dsimp only)) <;> ((
                                                                                                                   repeat (with_reducible first
                                                                                                                       | apply tile2_TS
                                                                                                                       | apply tile3_TS
                                                                                                                       | apply ite_TS
                                                                                                                       | apply withFace_TS
                                                                                                                       | exact OS_none
                                                                                                                       | apply OS_some
                                                                                                                       | exact lo_stem _ _ _
                                                                                                                       | exact nextLaunch_stem _ _
                                                                                                                       | exact shear_stem _ _
                                                                                                                       | exact guideIn_stem _ _
                                                                                                                       | exact guideEdge_stem _ _ _
                                                                                                                       | exact guideFork_stem _ _
                                                                                                                       | exact resetStart_stem _ _
                                                                                                                       | exact localLab_stem _ _ _ _
                                                                                                                       | exact transitionLab_stem _ _ _ _ _
                                                                                                                       | exact sa_stem _ _ _
                                                                                                                       | exact bridgeLab_stem _ _ _ _ _
                                                                                                                       | exact tailEdge_stem _ _ _
                                                                                                                       | exact tailFork_stem _ _
                                                                                                                       | exact lowerStart_stem _ _ _
                                                                                                                       | exact lowerEdge_stem _ _ _ _
                                                                                                                       | exact westIn_stem _ _
                                                                                                                       | exact westEdge_stem _ _ _
                                                                                                                       | exact westArrive_stem _ _
                                                                                                                       | exact upperStart_stem _ _
                                                                                                                       | exact headEdge_stem _ _ _
                                                                                                                       | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact nextLaunch_stem _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact localLab_stem _ _ _ _
          | exact transitionLab_stem _ _ _ _ _
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact nextLaunch_stem _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact localLab_stem _ _ _ _
                                             | exact transitionLab_stem _ _ _ _ _
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> ((try simp only [baseTile,
                  clearAndSet]) <;> ((repeat (first | unfold shearLabel | (fail "r5fe_unfold: nothing to unfold")))) <;> (try
                                                          dsimp only) <;> (try simp only [baseTile,
                  clearAndSet])) <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact lo_stem _ _ _
                                                                                     | exact nextLaunch_stem _ _
                                                                                     | exact shear_stem _ _
                                                                                     | exact guideIn_stem _ _
                                                                                     | exact guideEdge_stem _ _ _
                                                                                     | exact guideFork_stem _ _
                                                                                     | exact resetStart_stem _ _
                                                                                     | exact localLab_stem _ _ _ _
                                                                                     | exact transitionLab_stem _ _ _ _ _
                                                                                     | exact sa_stem _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _
                                                                                     | exact tailEdge_stem _ _ _
                                                                                     | exact tailFork_stem _ _
                                                                                     | exact lowerStart_stem _ _ _
                                                                                     | exact lowerEdge_stem _ _ _ _
                                                                                     | exact westIn_stem _ _
                                                                                     | exact westEdge_stem _ _ _
                                                                                     | exact westArrive_stem _ _
                                                                                     | exact upperStart_stem _ _
                                                                                     | exact headEdge_stem _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems.** Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route)
begins with a separating literal stem.  Proof: each generator index produces a
stock tile, and every stock tile satisfies `TdnStem.TS` by the structural walk
above. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

theorem render_edgeStem {g : FGlue} (h : CentreStem g.1) :
    CentreStem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

theorem edgeStem_of_stock {F : Family String}
    (hF : F.FaceLabelsIn (fun _ ℓ => CentreStem ℓ))
    {t : PhysicalTile 3 String} (ht : t ∈ F.stock) {e : Direction 3} {l : String}
    (h : t e = some l) : CentreStem l := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact hF i e l h

/-- The actual installed F family has a centre-separating head on every face. -/
theorem installed_edgeStem (j : Fin 4) :
    (r5Inventory.family (.f j)).FaceLabelsIn (fun _ ℓ => CentreStem ℓ) := by
  intro i e l hl
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_edgeStem
    change CentreStem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FLCTrv.trv_stem k _ s hs
    · exact FLCTrv.delay_stem k _ a ha
    · exact FLCLft.lft_stem k _ s hs
    · exact FLCTdm.tdm_stem k _ s hs
    · exact FLCTdn.tdn_stem k _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact render_edgeStem (g := (a, j))
      (edgeStem_of_stock FLCTdn.tdn_stem
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r) ha)

end FEdgeStructuralProof

/-- **Every face of every installed F frame avoids every label beginning with the
bridge-edge stem.** -/
theorem fEdgeFree_proof_proof : ∀ (j : Fin 4) (i : (r5Inventory.family (.f j)).Index)
    (e : Direction 3) (L : String), (∃ tail, L = edgeStem ++ tail) →
      (r5Inventory.family (.f j)).gen i e ≠ some L := by
  intro j i e L hL h
  exact FEdgeStructuralProof.CentreStem.ne_edge
    (FEdgeStructuralProof.installed_edgeStem j i e L h) hL rfl

end Tile.Construction.Family.FamNativeCentre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FamNativeCentre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.Construction.Family.F0TaggedCore in
theorem solution :
    ∀ (j : Fin 4) (i : (r5Inventory.family (.f j)).Index)
    (e : Direction 3) (L : String), (∃ tail, L = edgeStem ++ tail) →
      (r5Inventory.family (.f j)).gen i e ≠ some L :=
  @Tile.Construction.Family.FamNativeCentre.fEdgeFree_proof_proof
end
