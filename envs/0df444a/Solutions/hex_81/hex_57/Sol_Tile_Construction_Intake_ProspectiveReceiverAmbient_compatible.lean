-- Prove2me | solution 1 for Tile.Construction.Intake.ProspectiveReceiverAmbient.compatible
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:15:03.469531+00:00
-- url     : https://prove2.me/submissions/2410541f-a44c-4455-9016-5104d9ebdc92

import Theorems.hex_98.hex_ec.Thm_Tile_Construction_Intake_ProspectiveReceiverAmbient_desired_seed_vacant
import Definitions.hex_af.hex_93.Def_Tile_Construction_Select_SeedFree
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_3b.hex_fb.Def_Tile_Construction_Take_LastNative
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_21.hex_3b.Thm_Tile_Construction_Seed_KeyClassification_side_source_roles_all
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Theorems.hex_70.hex_a1.Thm_Tile_Construction_Intake_ProspectiveWordCoupling_prospective_chosen_decoded
import Theorems.hex_58.hex_e3.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_registrationEnvelope_of_roots
import Theorems.hex_6f.hex_6a.Thm_Tile_Construction_Labels_BFNamespaceCensus_f_faceB
import Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
import Theorems.hex_69.hex_26.Thm_Tile_Construction_Intake_ProspectiveReceiverAmbient_desired_occupied_q6
import Theorems.hex_63.hex_9f.Thm_Tile_Construction_Labels_ForeignIntakeGeometry_foreign_edge
import Theorems.hex_ed.hex_cd.Thm_Tile_Construction_Labels_ForeignIntakePrefix_same_word_q6_miss
import Theorems.hex_45.hex_cf.Thm_Tile_Construction_Labels_ForeignIntakeDisjoint_foreign_lane_window
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

end Reach

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.MacroSeedGlue
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedGlue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

section Sub

variable {α : Type} [DecidableEq α]

/-- Every occupied cell of a manifest's raw assembly comes from a listed cell. -/
theorem raw_eq_some_mem {M : Manifest 3 α} {p : Position 3} {t : PhysicalTile 3 α}
    (h : M.raw p = some t) : ∃ c ∈ M, c.position = p ∧ c.tile = t := by
  induction M with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hp : p = c.position
      · subst hp
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self .., rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hp] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

end Sub

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

end Move

end Tile.Construction.Seed.MacroSeedGlue



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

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

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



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

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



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

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Seed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Seed

open Tile.ATAM Tile.Geometry

/-- The normalized diagnostic generator has exactly the three source roles
admitted by `allows`. -/
theorem base_sound : Tile.Construction.Family.Seed.seedFamily.FaceLabelsIn allows := by
  intro i e l h
  unfold Tile.Construction.Family.Seed.seedFamily at i h
  change GlueLift.liftTile Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.rawFamily.gen i) e = some l at h
  rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
  · exact Or.inl ⟨parent, mask, h⟩
  · exact Or.inr (Or.inl ⟨parent, mask, tag, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mask, h⟩))

/-- Each appended TDN root is generated by `rootAtLaunch`, and its face
labels satisfy the fourth source clause. -/
theorem tdn_sound : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.FaceLabelsIn allows := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2) ∨
      i.val = Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2) := by
    have hm := i.property
    change i.val ∈ [Tile.Construction.Family.SeedFrozenRoots.tdnRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot (1 : Fin 2),
          Tile.Construction.Family.SeedFrozenRoots.oddRoot (0 : Fin 2),
      Tile.Construction.Family.SeedFrozenRoots.oddRoot (1 : Fin 2)].toFinset at hm
    simpa only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using hm
  change i.val e = some l at h
  rcases hi with hi | hi | hi | hi
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by simpa [hi] using h⟩)))

  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by simpa [hi] using h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by simpa [hi] using h⟩)))

/-- The installed inventory's SEED entry is the union of the structural
diagnostic family and the four structural TDN roots. -/
theorem installed_sound :
    (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).FaceLabelsIn allows := by
  change Tile.Construction.Family.SeedFrozenRoots.seedFamily.FaceLabelsIn allows
  intro i e l h
  change (Tile.Construction.Family.Seed.seedFamily.union
      Tile.Construction.Family.SeedFrozenRoots.tdnRoots).gen i e = some l at h
  cases i with
  | inl i => exact base_sound i e l h
  | inr i => exact tdn_sound i e l h

end Tile.Construction.Labels.LabelOwnershipR1Seed



end

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem rot_eq_rotSide (s : Side) (p : Pt) : rot p s.val = rotSide s p := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · show (-p.2.1, -(-p.1), p.2.2) = (-p.2.1, p.1, p.2.2)
    rw [neg_neg]

/-- Chain 0's final landing (`leg n .c0tdn).landing 12`) in the sender's
unrotated frame: `(px L − 1, 17h + 285, 0)`. -/
theorem landing12_eq (n : ℕ) :
    (leg n .c0tdn).landing 12 = (-32 * Lz n - 18, 17 * hz n + 285, 0) := by
  simp only [leg, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id,
    Tile.Construction.Model.Scale.px]
  ext <;> simp <;> ring

theorem recv_rotSide (n : ℕ) (s : Side) (z : ℤ) :
    recv (Tile.Construction.Model.Scale.scaleR5 n) s (rotSide s
        (-32 * Lz n - 18, 17 * hz n + 285, z)) =
      rotSide s (gX n, gY n, z) := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  fin_cases s <;>
    simp only [recv, rotSide, dirOf, gX, gY,
      Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The gate as a cube offset of the destination block. -/
theorem gateCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    gateCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 0)) := by
  rw [gateCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq, recv_rotSide]

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

theorem laneCell_gate (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 0) : laneCell n e q = gateCell n e.1 e.2 := by
  rw [gateCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (0 : ℤ)) : Pt) = (gX n, gY n, 0) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

variable {SL : Type} [DecidableEq SL]

section Cube

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_gate)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedProgram
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedDecode (placeR5 SeedCentreCensus)

open Tile.Construction.Seed.MacroSeedCensus (seedRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_bounds)

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Model.ServiceInstallLayout (slice)

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedProgram



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode position_posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

end Platform

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact Tile.Construction.Seed.Columns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Model.WordCodec
section

set_option autoImplicit false

namespace Tile.Construction.Model.WordCodec

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Model.ServiceInstallLayout (Payload incoming destination receivingSide opp sideStep)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Select.Payload (Encodes)

open Tile.Construction.Select.CarriedWordSelection (recTile side4)

open Tile.Construction.Encoding.SideEncoder (TargetTile tileAt Binds)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

theorem tileOfId_eq_getElem (i : ℕ) (hi : i < code.tiles.length) :
    code.tileOfId i = (code.tiles.map code.decodeTile)[i]'(by simpa using hi) := by
  simp only [CanonicalTargetCode.tileOfId, List.getElem_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

include hcode in
theorem tileIdx_tileOfId (i : ℕ) (hi : i < code.tiles.length) :
    tileIdx code (code.tileOfId i) = i := by
  rw [tileIdx, tileOfId_eq_getElem code i hi]
  exact List.Nodup.idxOf_getElem hcode.tiles_nodup _ _

variable (n : ℕ) (hn : code.tiles.length = n)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render pfxPass pfxMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Model.ServiceInstallLayout (exitSide slotSite)

open Tile.Construction.Passes.Out.CarriedWord (outSide)

end Tile.Construction.Model.WordCodec



end

-- source: Tile.Construction.Seed.ApexSeamSeedPreservation
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ApexSeamSeedPreservation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Every normalized raw SEED constructor avoids the terminal input. The kernel checks the
closed statement once over the 655 raw indices, the four frames and both parities. -/
theorem rawSeed_guide_ne (i : Tile.Construction.Family.Seed.rawFamily.Index)
    (j : Fin 4) (p : Bool) :
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.rawFamily.gen i) (guideFace j) ≠
      oldFork j p (guideFace j) := by
  revert i j p
  decide +kernel

/-- The four additional native TDN roots also have no terminal PROBE guide
input. This checks the actual root constructors, including both odd roots. -/
theorem nativeRoot_guide_ne (i : Tile.Construction.Family.SeedFrozenRoots.tdnRoots.Index)
    (j : Fin 4) (p : Bool) :
    Tile.Construction.Family.SeedFrozenRoots.tdnRoots.gen i (guideFace j) ≠
        oldFork j p (guideFace j) := by
  fin_cases j <;> cases p <;> revert i <;> decide +kernel

/-- Every tile of the actual native SEED family differs from every terminal
fork on that fork's guide input face. The membership proof is decomposed into
source constructors; the full physical inventory is not evaluated. -/
theorem seed_guide_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) (j : Fin 4) (p : Bool) :
    t (guideFace j) ≠ oldFork j p (guideFace j) := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at ht
  rcases Finset.mem_union.mp ht with hbase | hroot
  · rw [Tile.Construction.Family.Seed.seedFamily_eq, Tile.Construction.Family.Family.stock_map]
      at hbase
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hbase
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact rawSeed_guide_ne i j p
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hroot
    exact nativeRoot_guide_ne i j p

/-- No native SEED tile is one of the six deleted physical keys. This is a
uniform stock fact; it has no target-code, mask, origin or reachability premise. -/
theorem seed_not_delete6 (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) : ¬ Delete6 t := by
  rintro ⟨s, p, _, he⟩
  exact seed_guide_ne t ht (s + 2) p (congrFun he (guideFace (s + 2)))

/-- Each native TDN.12/e role avoids the terminal PROBE guide input after
any macroseed frame. The finite check uses the source role datatype, not the
installed family or a generated inventory table. -/
theorem sourceImage_guide_ne (k : Fin 4) (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole)
    (j : Fin 4) (p : Bool) :
    Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r)
        (guideFace j) ≠ oldFork j p (guideFace j) := by
  revert k r j p
  decide +kernel

/-- Every native runtime role in every macroseed frame survives Delete6.
The quantifier includes station, bridge, guide, fork and sheared-route roles. -/
theorem sourceImage_not_delete6 (k : Fin 4)
    (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    ¬ Delete6 (Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
      (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r)) := by
  rintro ⟨s, p, _, he⟩
  exact sourceImage_guide_ne k r (s + 2) p (congrFun he (guideFace (s + 2)))

end Tile.Construction.Seed.ApexSeamSeedPreservation



end

-- source: Tile.Construction.Seed.AllFrameStockTransport
section

set_option autoImplicit false

namespace Tile.Construction.Seed.AllFrameStockTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile)

open Tile.Construction.Seed.OddRuntimeTransport (sourceImage)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The catalog/importer compatibility equation: branch `k`'s source image is the
standard frame image of the side `sideIdx k` it serves. -/
theorem seedRuntimeImage_eq_sourceImage (k : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Family.F0.seedRuntimeImage (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
        u = sourceImage k u := by
  fin_cases k <;> rfl

/-- Runtime-only numeric labels acquire tag k without entering the private
SEED relabelling branch. The equality holds on all four frames. -/
theorem runtime_tile_sourceImage (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      sourceImage k (mapTile labelName t) := by
  funext d
  simp only [sourceImage, mapTile, rotateTile, GlueLift.liftTile_apply,
    Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := hr _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- Every transformed source role has its installed F owner, frame `sideIdx k`, on
every side.  This consumes the explicit source-role index inclusion, not a carried stock
premise. -/
theorem odd_sourceImage_mem_inventory (k : Fin 4)
    (r : SourceRole) : sourceImage k (sourceTile r) ∈ r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.f (Tile.Construction.Seed.MacroSeedLane.sideIdx k), ?_⟩
  change sourceImage k (sourceTile r) ∈
    (Tile.Construction.Family.F0.family (Tile.Construction.Seed.MacroSeedLane.sideIdx k)).stock
  rw [← seedRuntimeImage_eq_sourceImage]
  exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- The exact native source witness supplies all-frame runtime stock. -/
theorem runtime_sourceRole_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) (r : SourceRole)
    (hrole : mapTile labelName t = sourceTile r) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rw [runtime_tile_sourceImage k t hr, hrole]
  exact odd_sourceImage_mem_inventory k r

/-- The original source classification gives old-catalog membership on every
side. Keep this witness independent of the repaired platform. -/
theorem sideKey_mem_old_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact seed_mem_inventory hs
  · exact runtime_sourceRole_stock k t hr r hrole

/-- Actual seed and runtime source roles exclude all six removed P5 keys,
without restricting the productive mask or the macroseed frame. -/
theorem sideKey_not_delete6 (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact Tile.Construction.Seed.ApexSeamSeedPreservation.seed_not_delete6 _ hs
  · rw [runtime_tile_sourceImage k t hr, hrole]
    exact Tile.Construction.Seed.ApexSeamSeedPreservation.sourceImage_not_delete6 k r

/-- All SideKeys remain installed after the physical six-key replacement.
Their old source witness and unconditional key exclusion supply the transfer. -/
theorem sideKey_uses_platform (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
    (sideKey_mem_old_stock k t ht) (sideKey_not_delete6 k t ht)

/-- The exact hstockS interface of codeDataOfSeed at the installed runtime
label map; instantiate mask with the actual input.mask hcode. -/
theorem productiveSideKey_uses_platform (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  intro k _ t ht
  exact sideKey_uses_platform k t ht

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory

end Tile.Construction.Seed.AllFrameStockTransport



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest mem_seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile raw_eq_some_mem)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- **The native simulator's seed is the emitted manifest** (`decodeSeed_eq_raw`), with
the stock hypotheses supplied by the installed all-code bridges. -/
theorem native_seed_eq (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      = (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length
          (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words
              hcode)).raw := by
  change (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
      Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).origin
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex = _
  exact decodeSeed_eq_raw ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
      hseed).words_length hcode)
    ((Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    ((Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_stock_iff_generator
      ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    scalePred decoder

end SeedEq

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : Tile.Construction.Family.Seed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = Tile.Construction.Seed.Closure.up) := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, Tile.Construction.Seed.Closure.up]

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A stemmed label is not in the BF namespace.** -/
theorem Stem.not_BFNs {ℓ : String} (h : Stem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  have hp : p.toList <+: (p ++ rest).toList := by
    rw [String.toList_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hb with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem FaceB.noBF {F : Tile.Construction.Family.Family String} (h : FaceB F) : NoBF F :=
  fun i e l hl => (h i e l hl).not_BFNs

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

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

theorem seed_launch_stem : Stem Tile.Construction.Family.Seed.launch := by
  unfold Tile.Construction.Family.Seed.launch; exact Stem.lit (by decide)

theorem tdnLaunch_stem : Stem Tile.Construction.Family.SeedFrozenRoots.tdnLaunch := by
  unfold Tile.Construction.Family.SeedFrozenRoots.tdnLaunch; exact Stem.lit (by decide)

theorem normalize_stem {s : String} (h : Stem s) :
    Stem (Tile.Construction.Family.Seed.normalize s) := by
  unfold Tile.Construction.Family.Seed.normalize
  split_ifs
  · exact seed_launch_stem
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact seed_launch_stem.append _
  · exact h

theorem bond_stem (k : Nat) (a : String) (h : Tile.Construction.Family.Seed.bond k = some a) :
    Stem a := by
  simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
  subst h
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem rawLaunch_stem (t : Fin 5) : Stem (Tile.Construction.Family.Seed.rawLaunch t) := by
  unfold Tile.Construction.Family.Seed.rawLaunch
  exact seed_launch_stem.append _

theorem tile_stem (f : Fin 6 → GluePort String) (hf : ∀ k a, f k = some a → Stem a)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.Seed.tile f d = some a) :
        Stem a := by
  obtain ⟨k, hk, -⟩ := Tile.Construction.Seed.RootedNative.tile_face f d a h
  exact hf k a hk

theorem rootAtLaunch_stem (p : Fin 5) (m : Fin 16) (launch : String) (hl : Stem launch)
    (d : Direction 3) (a : String) (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m
        launch d = some a) :
    Stem a := by
  unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
  refine tile_stem _ ?_ _ _ h
  intro k b hb
  try dsimp only at hb
  split_ifs at hb
  all_goals first | exact bond_stem _ _ hb | (cases hb; exact hl) | cases hb

/-- **SEED: no BF-namespace label on any face.** -/
theorem seed_faceB : FaceB (r5Inventory.family .seed) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e l h with
    ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.node at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.root at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | (cases hb; exact rawLaunch_stem _) | cases hb
  · simp only [GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    apply normalize_stem
    unfold Tile.Construction.Family.Seed.centre at ha
    refine tile_stem _ ?_ _ _ ha
    intro k b hb
    try dsimp only at hb
    split_ifs at hb
    all_goals first | exact bond_stem _ _ hb | cases hb
  · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ tdnLaunch_stem _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
  · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
    split_ifs at h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h
    · exact rootAtLaunch_stem _ _ _ (tdnLaunch_stem.append _) _ _ h

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Take.LastClosed
section

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

end Tile.Construction.Take.LastClosed



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Existing source centre membership in U5, retained as the physical
comparison reference for re-indexing. -/
theorem old_centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet :=
  (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input mask).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC mask)

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.Platform.platform)
    (index := Tile.Construction.Platform.Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

/-- Numeric ids may change; decoding the old and new emitted programs
still gives exactly the same physical seed at every lattice cell. -/
theorem decodeSeed_eq_old (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
          runtimeLabel n y₀ mask words).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex := by
  rw [decodeSeed_eq_raw scalePred decoder n y₀ mask words hlen]
  symm
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.TileNumbering.platform)
    (index := Tile.Construction.Platform.TileNumbering.tileIndex) (ι := runtimeLabel) (n := n)
        (y₀ := y₀)
    (mask := mask) (words := words) hlen (old_centre_stock mask)
    (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_uses_platform mask) scalePred
        decoder

end Tile.Construction.Seed.Seed



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- A framed store label is in the BF namespace. -/
theorem storeLabel_BFNs (i : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.BFNs (Tile.Construction.Frames.Frozen.label j
        (storeLabel i p bp s t)) :=
  (Tile.Construction.Take.LastClosed.storeLabel_digit i p bp s t j).BFNs

end Tile.Construction.Labels.LabelHead



end

-- source: Tile.Construction.Select.SeedFree
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeedFree

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.SelExhaustion (DigitBF)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.Construction.Seed.MacroSeedValid (fullM centreTiles SideKey)

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

theorem sideKey_seedF (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    mapTile (Tile.Construction.Seed.Inventory.runtimeLabel ∘
        Tile.Construction.Seed.MacroSeedValid.sideLabel k)
      (rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈ seedFStock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
      hs | ⟨hr, r, hrole⟩
  · exact Finset.mem_union_left _ hs
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨sideIdx k, Finset.mem_univ _, ?_⟩
    change _ ∈ (Tile.Construction.Family.F0.family (sideIdx k)).stock
    rw [Tile.Construction.Seed.AllFrameStockTransport.runtime_tile_sourceImage k t hr, hrole,
      ← Tile.Construction.Seed.AllFrameStockTransport.seedRuntimeImage_eq_sourceImage]
    exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- **Every native seed tile is a SEED or an F tile.** -/
theorem seed_tile_family (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    {q : Position 3} {τ : TileType 3 (GluePort String)}
    (h : (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      q = some τ) : τ ∈ seedFStock := by
  rw [Tile.Construction.Seed.RootedNative.native_seed_eq] at h
  obtain ⟨c, hc, -, rfl⟩ := Tile.Construction.Seed.MacroSeedGlue.raw_eq_some_mem h
  exact Tile.Construction.Seed.MacroSeedValid.fullM_tiles (platform := seedFPlatform)
    (fun t ht => Finset.mem_union_left _
      (Tile.Construction.Seed.AllCodeSeedStockCentre.centre_seed_stock _ t ht))
    (fun k _ t ht => sideKey_seedF k t ht) c hc

/-- SEED and F tiles carry no BF-namespace face. -/
theorem seedF_no_bf {τ : TileType 3 (GluePort String)} (hτ : τ ∈ seedFStock) (e : Direction 3)
    (ℓ : String) (h : τ e = some ℓ) : ¬ Tile.Construction.Labels.BFNamespaceCensus.BFNs ℓ := by
  rcases Finset.mem_union.mp hτ with hs | hf
  · obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact Tile.Construction.Labels.BFNamespaceCensus.seed_faceB.noBF idx e ℓ h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hj
    exact (Tile.Construction.Labels.BFNamespaceCensus.f_faceB j).noBF idx e ℓ h

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4)

end Tile.Construction.Select.SeedFree



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- Physical seed equality does not assert equality of indices, ids or systems. -/
theorem simulator_seed_eq_native :
    (simulator code hcode hseed scalePred decoder).seed =
      (Tile.Construction.Take.LastNative.ND code hcode hseed scalePred decoder).simulator.seed := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex =
    (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
        Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length input.origin (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.TileNumbering.tileIndex
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_old scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

/-- Physical side d uses the actual source index sideIdx d. -/
theorem take_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsTake d k t ↔
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k t :=
          Iff.rfl

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Seed.Receiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

include hcode hseed

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

end

end Tile.Construction.Seed.Receiver



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Progress.OwnerDescent
section

set_option autoImplicit false

namespace Tile.Construction.Progress.OwnerDescent

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem selectDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : SelectDescent y s) : ClaimOf y s := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact h.elim | exact hP.elim | exact hP
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact h.elim
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem selectDescent_edge (y : Position 2) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : SelectDescent y t) : ClaimOf y t ∨ SelectDescent y s := by
  cases hedge with
  | receiver context before after edge =>
    cases edge <;> first
      | exact (hP : False).elim
      | exact Or.inl hP
      | exact Or.inr hP
  | receiverSelect context index after last word side parity frame column first =>
    right
    change after.word.sender = y at hP
    change context.receiver = y
    rw [word] at hP
    exact hP
  | selectStation before after oldChoice newChoice edge choice =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    cases edge with
    | serial word => rw [word]; exact hP
    | pending refinement next =>
      obtain ⟨word,-⟩ := refinement
      rw [word]; exact hP
    | nextColumn word => rw [word]; exact hP
  | selectReset before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectReturn before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectDispatch => exact (hP : False).elim
  | dispatch => exact (hP : False).elim
  | dispatchOutgoing => exact (hP : False).elim
  | outgoing => exact (hP : False).elim
  | outgoingReceiver => exact (hP : False).elim

theorem claimOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ClaimOf y s) :
    ∃ context : ReceiverContext code, s = .receiver context .claim ∧ context.receiver = y := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact (hs : False).elim | exact ⟨context,rfl,hs⟩
  | selectStation => exact (hs : False).elim
  | selectReturn => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- M4 §1 line 87: owner-`y` SELECT material has an earlier actual claim of `y`. -/
theorem selectPresent_claimPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    (h : SelectPresent ancestry y) : ClaimPresent ancestry y := by
  obtain ⟨child,hchild⟩ := h
  have hP : SelectDescent y (ancestry.registration child).source := by
    rcases hchild with ⟨role,choice,hreg,hy⟩ | ⟨role,choice,hreg,hy⟩
    · rw [hreg]; exact hy
    · rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (selectDescent_init y) (selectDescent_edge y) ancestry child hP
  obtain ⟨context,hreg,hy⟩ := claimOf_inv hQ
  exact ⟨c,context,hreg,hy⟩

end State

section Owner

open Tile.Construction.Passes.Out.OutgoingSource

end Owner

section State2

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State2

end

end Tile.Construction.Progress.OwnerDescent



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

end Tile.Construction.Select.Cube



end

end

-- source: Tile.Construction.Progress.CaseHeadNoClaim
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaim

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_intakeRoles (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (h : IsIntake r) : r ∈ intakeRoles hcode hseed c := by
  unfold intakeRoles
  cases r with
  | q6 column i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    exact List.mem_flatMap.mpr ⟨column,List.mem_finRange _,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  | chain i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | probe row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨row,List.mem_finRange _,
      List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)⟩
  | reset row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨row.castSucc,List.mem_finRange _,List.mem_append_right _ ?_⟩
    unfold resetRolesAt
    rw [dif_pos (show row.castSucc.val < c.height from row.isLt)]
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | apex i =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | claim => exact List.mem_append_right _ (List.mem_singleton_self _)
  | ret i => exact h.elim
  | cd i => exact h.elim

end

end Tile.Construction.Progress.CaseHeadNoClaim



end

-- source: Tile.Construction.Take.Classification
section

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- **(C) The native seed has no prime TAKE tile.** -/
theorem seedNoTakePrime : Tile.Construction.Invariant.FirstDecodeChronology.SeedNoTakePrime code
    hcode hseed := by
  intro p τ d k hτ hprime
  obtain ⟨s, u, -, hz⟩ := hprime
  rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native code hcode hseed 0 []] at hτ
  have hmem := Tile.Construction.Select.SeedFree.seed_tile_family code hcode hseed 0 [] hτ
  exact Tile.Construction.Select.SeedFree.seedF_no_bf hmem _ _ hz
    (storeLabel_BFNs (Tile.Construction.Seed.MacroSeedLane.sideIdx d) .e true s u _)

end Tile.Construction.Take.Classification



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

/-- `parAt p m = p ⊕ [m odd]`. -/
theorem parAt_eq (p : Bool) (m : ℕ) : Tile.Construction.Passes.Fup.Stage.parAt p m =
    xor p (oddB m) := by
  induction m generalizing p with
  | zero => simp [Tile.Construction.Passes.Fup.Stage.parAt, oddB]
  | succ m ih =>
      rw [Tile.Construction.Passes.Fup.Stage.parAt, ih, oddB_succ]
      cases p <;> cases oddB m <;> rfl

theorem flips_append (l l' : List Arm) : flips (l ++ l') = flips l + flips l' := by
  simp [flips]

theorem flips_replicate (n : ℕ) (a : Arm) :
    flips (List.replicate n a) = n * (if a.flip then 1 else 0) := by
  simp [flips, List.map_replicate, List.sum_replicate]

theorem flips_delayArms (g : ℕ) : flips (delayArms g) = 0 := by
  simp [delayArms, flips_append, flips_replicate, Arm.flip, flips]

theorem flips_travelArms (v : ℕ) : flips (travelArms v) = v + 1 := by
  simp [travelArms, flips_replicate, Arm.flip]

theorem flips_tdnArms (off : ℕ) : flips (tdnArms off) = 11 - off := by
  simp [tdnArms, flips_replicate, Arm.flip]

theorem flips_liftArms : flips liftArms = 4 := by
  simp [liftArms, flips, Arm.flip]

/-- The source-correct flip count from OUT to `tdnRoute _ 11 _`. -/
theorem flips_schedule (g₁ g₂ g₃ : ℕ) (k : ℕ) (V : List ℕ)
    (hk : k ∈ Tile.Construction.Model.Scale.chains)
    (hV : V.length = (Tile.Construction.Model.Scale.counters 0 0 0 k).length) :
    flips (schedule g₁ g₂ g₃ k V) =
      4 + (V.map (· + 1)).sum + (if k = 3 then 3 else 0) + (11 - tdnOffset k) := by
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · match V, hV with
    | [a, b], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms]
        simp; omega
  · match V, hV with
    | [a, b, c], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms]
        simp; omega
  · match V, hV with
    | [a, b, c, d, e], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms, flips_replicate]
        simp [Arm.flip]; omega

/-- **The arithmetic of ParityOdd**: on the solved counters, for every `n`,
widths and chain, the parity reached at `tdnRoute _ 11 _` from OUT parity
`!parAt false (n+11)` is `false`. -/
theorem tdn11_parity_false (n w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ Tile.Construction.Model.Scale.chains) :
    xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11))
      (oddB (flips (schedule g₁ g₂ g₃ k (Tile.Construction.Model.Scale.counters n w wh k)))) =
          false := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n w wh
  have key : ∀ t : ℕ, t % 2 = n % 2 →
      xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11)) (oddB t) = false := by
    intro t ht
    rw [parAt_eq]
    unfold oddB
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 11) % 2 = 1 := by omega
      simp [h1, ht, hn]
    · have h1 : (n + 11) % 2 = 0 := by omega
      simp [h1, ht, hn]
  apply key
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Tile.Construction.Model.Scale.passRows] at hR
  rcases hk with rfl | rfl | rfl
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, flips_replicate, tdnOffset,
          Tile.Construction.Model.Scale.passRows]
    simp only [Arm.flip, if_true, mul_one]
    omega

/-- The FAN parity of an even root is `parAt false (n+11)`. -/
theorem fanParity_eq (root : Dispatch.Root) (h : root.parity = false) :
    root.fanParity = Tile.Construction.Passes.Fup.Stage.parAt false (root.content.n + 11) := by
  simp only [Dispatch.Root.fanParity, Dispatch.Root.fupFirstParity, h, parAt_eq]
  rw [Bool.xor_assoc, ← oddB_add]

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem anchored_parity {ρ : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ) :
    ρ.parity = false := by
  obtain ⟨_, before, -, -, hodd, -, -, -, -, hp, -⟩ := h
  rw [hp, hodd]

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

/-- `φ` at the last TDN pass is the flip count of the chain's schedule. -/
theorem phi_last (n : ℕ) (bay : Fin 3) :
    phi n bay (len bay - 1) (11 - tdnOff bay) =
      Tile.Construction.Passes.Out.OutgoingParity.flips
          (Tile.Construction.Passes.Out.OutgoingParity.schedule 0 0 0 (chainId bay)
        (Tile.Construction.Model.Scale.counters n (Tile.Construction.Model.Scale.widths n).1
            (Tile.Construction.Model.Scale.widths n).2 (chainId bay))) := by
  have hk : chainId bay ∈ Tile.Construction.Model.Scale.chains := by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.chains]
  rw [Tile.Construction.Passes.Out.OutgoingParity.flips_schedule 0 0 0 _ _ hk (by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.counters])]
  have hv : ∀ j, j < (chainVals n (chainId bay)).length →
      stageVal n (chainId bay) j = (chainVals n (chainId bay)).getD j 0 :=
    fun j hj => Tile.Construction.Travel.Word.stageVal_eq_chain n _ j hj
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  fin_cases bay
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h3 := hv 3 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h4 := hv 4 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2 h3 h4
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2, h3, h4]
    omega

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The native seed holds, at the centre of its own block, a tile that the prime decoder's seed
table reads as the seed tile. -/
theorem seed_centre :
    ∃ τ : TileType 3 (GluePort String),
      (simulator code hcode hseed).seed
        (cellPos (nativeSeedInput code hseed).origin
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center) = some τ ∧
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf τ =
        some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
    (simulator code hcode hseed).seed = (code.system hcode).seed at hrep
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR] at hrep
  have hdec : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (simulator code hcode hseed).seed
        (Tile.Construction.Encoding.GridLayout.slice.embed (nativeSeedInput code hseed).origin)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
    have := congrFun hrep (nativeSeedInput code hseed).origin
    rw [Tile.Construction.Seed.Receiver.target_seed_origin code hcode hseed] at this
    exact this
  obtain ⟨τ, hc, hbranch⟩ :=
    (Tile.Construction.Native.CommitDecoder.CommitLayout.decode_eq_some_iff _ _ _).mp hdec
  rw [Blocks.extract_apply] at hc
  refine ⟨τ, hc, ?_⟩
  rcases hbranch with hs | ⟨-, d, k, -, ⟨-, ⟨tt, htp, hcls⟩, -⟩, -⟩
  · exact hs
  · exfalso
    rw [Blocks.extract_apply] at htp
    rw [Tile.Construction.Platform.Construction.take_iff] at hcls
    exact Tile.Construction.Take.Classification.seedNoTakePrime code hcode hseed _ tt d k htp hcls

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

end

end Tile.Construction.Labels.SenderOutputs



end

-- source: Tile.Construction.Intake.DeliveryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

theorem exitSide_eq (w : Fin 4) (bay : Fin 3) :
    (exitSide w bay).val = (w.val + chainId bay) % 4 := by
  fin_cases bay <;> fin_cases w <;> rfl

theorem exitSide_injective (w : Fin 4) : Function.Injective (exitSide w) := by
  intro a b
  fin_cases w <;> fin_cases a <;> fin_cases b <;> decide

/-- **The landing of the last TDN pass**: one pass `(0, 17, -7)` past the last TDN pass of the
chain `k = chainId bay` is the point `rot (-32L-17, 17h+284, 0) k`. -/
theorem tdn_landing (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hs : segAt bay idx = .tdn) :
    (legAt n bay idx).place (legAt n bay idx).hi (0, 17, -7) =
      Tile.Construction.Model.Scale.rot (-32 * Lz n - 17, 17 * hz n + 284, 0) (chainId bay) := by
  (open Tile.Construction.Passes Tile.Construction.Passes.Out Tile.Construction.Chain.Footprint Tile.Construction.Passes.Out.OutgoingFrames Tile.Construction.Travel.Word Tile.Construction.Travel.RouteOK in (
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;>
    simp only [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.px,
        chainId,
      Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T33] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Tile.Construction.Model.Scale.rot1] <;> ring

/-- The lane cell of edge `(b, e')` at the origin, as a block placement of `b` on side `e'`. -/
theorem laneCell_zero (n : ℕ) (b : Position 2) (e' : Fin 4) :
    Tile.Construction.Intake.Lane.laneCell n (b, e') 0 =
      Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate n (b, e')
      (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
    (Tile.Checker.TreeStock.pos (-1) 1 0)
  have h0 : Position.translate (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
      (Tile.Checker.TreeStock.pos (-1) 1 0) = 0 := by
    funext k; fin_cases k <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
      Tile.Checker.TreeStock.pos]
  rw [h0, Tile.Construction.Intake.Lane.laneCell_gate (q := Tile.Checker.TreeStock.pos (-1) 1 0) _ _
      rfl rfl rfl] at h
  rw [h]
  have hp : Tile.Construction.Chain.RetentionHome.place n
      (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) =
      Position.translate (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 18, 17 * hz n + 285, 0))
        (Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Model.Scale.rot (1, -1, 0)
            e'.val)) := by
    have he : ((-32 * Lz n - 17, 17 * hz n + 284, 0) : Tile.Construction.Model.Scale.Pt) =
        (((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).1 +
            ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.1 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.2 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
    rw [he, Tile.Construction.Passes.Out.OutgoingFrames.place_add]
  rw [hp, Tile.Construction.Model.ServiceInstallLayout.gateCell,
      Tile.Construction.Model.ServiceInstallLayout.landing12_eq,
    Tile.Construction.Passes.Out.OutgoingFrames.vec_rot, Nat.mod_eq_of_lt e'.isLt]
  show _ + _ = _ + _
  rw [add_comm]
  rfl

/-- **TdnFrameLanding.** The frame handed on by the last TDN pass of the chain of bay `bay` in
block `b`, side `s`, is the lane frame of the edge `(b, e')`, `e' = (chainId bay + s) % 4`. -/
theorem tdnFrameLanding (n : ℕ) (b : Position 2) (s : ℕ) (bay : Fin 3) {idx : ℕ}
    (h : idx < len bay) (hs : segAt bay idx = .tdn) (e' : Fin 4)
    (he : e'.val = (chainId bay + s) % 4) :
    (Tile.Construction.Passes.Out.OutgoingFrames.legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed b) s (legAt n bay idx)
        (legAt n bay idx).hi).shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
      ⟨Tile.Construction.Intake.Lane.laneCell n (b, e') 0, e'⟩ := by
  have hj := Tile.Construction.Transport.ReceiverGeometry.tdn_leg_j n bay h hs
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ ?_
  · show (Tile.Construction.Passes.Out.OutgoingFrames.legFrame _ _ _ _ _).place _ = _
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place, laneCell_zero]
    have hpt : Tile.Construction.Passes.Out.OutgoingFrames.ptOf
        (Tile.Checker.TreeStock.pos 0 17 (-7)) = (0, 17, -7) := rfl
    rw [hpt, tdn_landing n bay h hs]
    unfold Tile.Construction.Chain.RetentionHome.place
    funext k
    congr 2
    rw [Tile.Construction.Passes.Out.OutgoingFrames.rot_rot,
        Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ (chainId bay + s),
      Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ e'.val, he, Nat.mod_mod]
  · apply Fin.ext
    show ((legAt n bay idx).j + s) % 4 = e'.val
    rw [hj, he]

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Intake.DeliveryGeometry



end

-- source: Tile.Construction.Tower.Chronology
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The registration envelope, proved from the transport lanes. -/
theorem registrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope
        code hcode hseed :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))

namespace TowerData

variable (T : TowerData code hcode hseed)

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Labels.ForeignIntakeCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

/-- The actual TAKE binding of a root supplies an actual claim of the same
sender, and preserves the receiver context's SELECT side. -/
theorem selected_root_claim_side (child : history.NonseedOccurrence) (root : Dispatch.Root)
    (hbind : SelectedRootBinding ancestry.registration child root) :
    ∃ (claim : history.NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration claim).source=.receiver c .claim ∧
      c.receiver=root.word.sender ∧ root.side=c.selectSide := by
  obtain ⟨selected,terminal,role,final,lastChoice,hselected,hearlier,hterminal,
    hselect,hreturn,htake,hword,hprefix,houtput,hextra,hlast,howner,hside,hrest⟩ := hbind
  obtain ⟨src,c,index,hanc,hcd,hwordC,hsideC,hoddC,hframeC⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor ancestry selected role
        (some root.selected) hselect
  obtain ⟨claim,hclaimAnc,hclaim⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor ancestry src c (.cd index) hcd trivial
  refine ⟨claim,c,hclaim,?_,hside.symm.trans hsideC⟩
  have hsender : role.word.sender=c.receiver := congrArg WordVersion.sender hwordC
  exact hsender.symm.trans howner

/-- Every actual registered dispatch carries the precise side of its
actual sender claim context, without an added ancestry premise. -/
theorem registered_dispatch_claim_side (child : history.NonseedOccurrence)
    (dispatch : Dispatch.Occurrence)
    (hreg : (ancestry.registration child).source=.dispatch dispatch) :
    ∃ (claim : history.NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration claim).source=.receiver c .claim ∧
      c.receiver=dispatch.source.root.word.sender ∧ dispatch.source.root.side=c.selectSide :=
  selected_root_claim_side ancestry child dispatch.source.root
      (ancestry.selected_root child dispatch hreg)

/-- Keep the actual registered dispatch witness when extracting an outgoing
chain root. An arbitrary root satisfying O_at is not substituted for it. -/
theorem registered_outgoing_dispatch (child : history.NonseedOccurrence)
    (x : Occurrence) (hreg : (ancestry.registration child).source=.outgoing x) :
    ∃ (src : history.NonseedOccurrence) (dispatch : Dispatch.Occurrence) (bay : Fin 3),
      (ancestry.registration src).source=.dispatch dispatch ∧
      Tile.Construction.Invariant.SourceAncestry.Anc raw src child ∧
          history.rank src<history.rank child ∧
      Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed dispatch.source.root bay
          x := by
  obtain ⟨ρ,bay,src,dispatch,hsrc,hroot,hanc,hlt,hO⟩ :=
      Tile.Construction.Labels.SenderOutputs.outgoing_O
    (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) ancestry child x hreg
  obtain ⟨b,hbay,hO,hout⟩ := hO
  refine ⟨src,dispatch,b,hsrc,hanc,hlt,?_⟩
  rw [hroot]
  exact hO

end History

include hcode in
/-- Canonical inventory records identify their index under the original
code validity condition; no uniqueness of raw tile encodings is assumed. -/
theorem recTile_injective (a b : Nat)
    (ha : 1≤a ∧ a≤code.tiles.length) (hb : 1≤b ∧ b≤code.tiles.length)
    (h : Tile.Construction.Select.CarriedWordSelection.recTile code a
        ha=Tile.Construction.Select.CarriedWordSelection.recTile code b hb) : a=b := by
  have he : (code.tiles.map code.decodeTile)[a-1]'(by simp only [List.length_map]; omega) =
      (code.tiles.map code.decodeTile)[b-1]'(by simp only [List.length_map]; omega) := by
    simpa only [List.getElem_map,Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt] using h
  have hi := (List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp he
  omega

/-- Canonical roots with the same selected record and side deliver the same
final word on a bay. Initial root digits and control versions are irrelevant
because the bay fixes its digits before the counter block is spent. -/
theorem wFin_eq_of_canonical (ρ₁ ρ₂ : Dispatch.Root) (bay : Fin 3)
    (hc₁ : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ₁)
    (hc₂ : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ₂)
    (hside : ρ₁.side=ρ₂.side) (hchosen : ρ₁.chosen.val=ρ₂.chosen.val) :
    Tile.Construction.Passes.Out.OutgoingEnvelope.wFin ρ₁
        bay=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin ρ₂ bay := by
  have hm : Tile.Construction.Passes.Out.OutgoingEnvelope.mk0 ρ₁
      bay=Tile.Construction.Passes.Out.OutgoingEnvelope.mk0 ρ₂ bay := by
    simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.mk0,
        Tile.Construction.Passes.Out.CarriedWord.outMarks,
        Tile.Construction.Passes.Out.OutgoingEnvelope.cK,hside,hchosen]
  unfold Tile.Construction.Passes.Out.OutgoingEnvelope.wFin
  rw [Tile.Construction.Transport.RenderFields.render_congr
      (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_spent
      (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_cK hc₁ bay) _),
    Tile.Construction.Transport.RenderFields.render_congr
        (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_spent
      (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_cK hc₂ bay) _),hm]

end

end Tile.Construction.Labels.ForeignIntakeCoupling

open Tile.Construction.Labels.ForeignIntakeCoupling in
#print axioms registered_dispatch_claim_side

open Tile.Construction.Labels.ForeignIntakeCoupling in
#print axioms registered_outgoing_dispatch



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

/-- An actual registered dispatch and the actual TAKE defining a prospective
root use the same SELECT side at a common sender. -/
theorem registered_prospective_side (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d)
    (howner : d.source.root.word.sender=sel.root.word.sender) :
        d.source.root.side=sel.root.side := by
  obtain ⟨qA,cA,hA,hrA,hsA⟩ :=
    Tile.Construction.Labels.ForeignIntakeCoupling.registered_dispatch_claim_side cert.ancestry src
        d hreg
  obtain ⟨cd,cP,index,-,hcd,hw,hs,-,-⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice sel.take_reg
  obtain ⟨qP,-,hP⟩ := Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cd cP
      (.cd index) hcd trivial
  have hrP : cP.receiver=sel.root.word.sender := by
    calc
      cP.receiver=cP.selectWord.sender := rfl
      _=sel.role.word.sender := (congrArg WordVersion.sender hw).symm
      _=x := by rw [sel.word_eq]; exact sel.receiver_eq
      _=sel.root.word.sender := sel.root_sender.symm
  have hc := claim_context_unique_any cert.ancestry hA hP (hrA.trans (howner.trans hrP.symm))
  exact hsA.trans ((congrArg ReceiverContext.selectSide hc).trans (sel.root_side.trans hs).symm)

/-- Exact final words agree on a common edge. The prospective root is
identified by its actual TAKE, rather than an assumed future dispatch. -/
theorem registered_prospective_edge_wFin (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d) (b₁ b₂ : Fin 3)
    (hedge : (d.source.root.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d.source.root.side) b₁)=
      (sel.root.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex sel.root.side) b₂)) :
    Tile.Construction.Passes.Out.OutgoingEnvelope.wFin d.source.root
        b₁=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root b₂ := by
  have howner : d.source.root.word.sender=sel.root.word.sender := congrArg Prod.fst hedge
  have hside := registered_prospective_side cert sel src d hreg howner
  obtain ⟨hp,hdP⟩ := prospective_chosen_decoded cert sel
  have hi := Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) cert.ancestry src
  rw [hreg] at hi
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src d.source.root at hi
  obtain ⟨-,hc,a,ha,he,b,hb,w,-⟩ := hi
  have hd := w.represented_eq
  rw [cert.decode_eq,hb,howner,sel.root_sender] at hd
  have ht := Option.some.inj (hd.symm.trans hdP)
  have hi := Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective (hcode := hcode)
    a (sel.root.chosen.val+1) ha hp ht
  have hchosen : d.source.root.chosen.val=sel.root.chosen.val := by omega
  have hface := congrArg Prod.snd hedge
  rw [hside] at hface
  have hbay := Tile.Construction.Intake.DeliveryGeometry.exitSide_injective _ hface
  subst b₂
  exact Tile.Construction.Labels.ForeignIntakeCoupling.wFin_eq_of_canonical _ _ _ hc sel.canonical
      hside hchosen

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Intake.ProspectiveReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.SourceSelection

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)

open Tile.Construction.Passes.Out.CarriedWord (outMarks)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}

variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The actual selected root names the inventory index of its decoded source tile. -/
theorem selected_tile (sel : SourceSelection cert x u) :
    code.tileOfId sel.root.chosen.val = u := by
  obtain ⟨hp, hu⟩ := sel.value
  have ht : Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1)
      hp =
      code.tileOfId sel.root.chosen.val := by
    simp [Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.symm.trans hu.symm

theorem selected_index (sel : SourceSelection cert x u) :
    Tile.Construction.Model.WordCodec.tileIdx code u = sel.root.chosen.val := by
  calc
    _ = Tile.Construction.Model.WordCodec.tileIdx code (code.tileOfId sel.root.chosen.val) :=
      congrArg (Tile.Construction.Model.WordCodec.tileIdx code) (selected_tile sel).symm
    _ = _ := Tile.Construction.Model.WordCodec.tileIdx_tileOfId code hcode _ sel.chosen_lt

/-- Rendered equality is sufficient; no equality of the unused content table is claimed. -/
theorem final_word_completed (sel : SourceSelection cert x u) (bay : Fin 3) :
    Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root bay =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length
        (-sel.root.side) (chainDigits bay) u := by
  have hr := Tile.Construction.Chain.FactsOfEnvelope.renderedEq_spent
    (Tile.Construction.Chain.FactsOfEnvelope.renderedEq_cK sel.canonical bay) (chainId bay)
  have hm : { Tile.Construction.Passes.Out.OutgoingEnvelope.mk0 sel.root bay with sstar := none } =
      outMarks sel.root.side
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode (chainDigits bay)
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Model.WordCodec.tileIdx code u + 1) := by
    rw [selected_index sel]
    rfl
  unfold Tile.Construction.Passes.Out.OutgoingEnvelope.wFin
  rw [Tile.Construction.Transport.RenderFields.render_congr hr, hm,
      Tile.Construction.Intake.DeliverySource.completedWord_eq,
    neg_neg, digVal_chainDigits]

theorem context_original_bits (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    (context sel bay futureGate futureHead futureVersion).original.bits =
      Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root bay :=
  (final_word_completed sel bay).symm

end

end Tile.Construction.Intake.ProspectiveReceiver



end

-- source: Tile.Construction.Labels.ForeignIntakeDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Final-pass even parity depends on the actual run context, so applies to
station cells as well as the terminal route. -/
theorem tdn11_kind_parity {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ bay x) {p : Bool}
    (hkind : x.source.context.kind = .tdn 11 p) : p = false := by
  obtain ⟨ha,hc,s,-,idx,i,hidx,-,-,hbit,hcl⟩ := h
  rw [hkind] at hbit
  simp only [Tile.Construction.Passes.Out.OutgoingParity.runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    obtain ⟨-,-,hq,-⟩ := hcl
    rw [hkind] at hq
    cases hq
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ <;>
      rw [hkind] at hq <;> cases hq
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨q,hq⟩,-⟩ := hcl; rw [hkind] at hq; cases hq
  | dly j => rw [hseg] at hcl; obtain ⟨run,hctx,-⟩ := hcl; rw [hctx] at hkind; cases hkind
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,q,hq,-⟩ := hcl; rw [hkind] at hq; cases hq
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-,hoff,q,hq,-⟩ := hcl
    rw [hkind] at hq
    simp only [RunKind.tdn.injEq,Fin.mk.injEq] at hq
    obtain ⟨h11,rfl⟩ := hq
    obtain ⟨hlast,-,-⟩ := tdn_leg code.tiles.length bay hidx hseg
    have hidx' : idx = len bay - 1 := by omega
    have hi : i = 11 - tdnOff bay := by
      have he : (11 : Fin 12).val = tdnOff bay + i := congrArg Fin.val h11
      simp at he
      omega
    rw [hidx',hi,phi_last,Tile.Construction.Passes.Out.OutgoingParity.fanParity_eq ρ
        (anchored_parity ha),
      canonical_n hc] at hbit
    rw [hbit]
    have hk : Tile.Construction.Passes.Fan.StructuralWord.chainId bay ∈
        Tile.Construction.Model.Scale.chains := by
      rcases chainId_cases bay with h | h | h <;> simp [h,Tile.Construction.Model.Scale.chains]
    exact Tile.Construction.Passes.Out.OutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk

/-- A final crossing window identifies the actual TDN pass number. -/
theorem final_window_index (n : Nat) (bay : Fin 3) (idx i : Nat)
    (site : Tile.Construction.Chain.RetentionHome.Site)
    (hidx : idx < len bay)
    (hsite : Tile.Construction.Chain.CrossSplit.siteLeg n site = chainLegAt n bay idx)
    (hf : Tile.Construction.Head.EvenTemplates.IsFinal site (i : Int)) : segAt bay idx = .tdn ∧
        tdnOff bay + i = 11 := by
  rcases hf with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  all_goals (open Tile.Construction.Passes Tile.Construction.Passes.Out Tile.Construction.Chain.Footprint Tile.Construction.Chain.RetentionHome Tile.Construction.Passes.Out.OutgoingFrames Tile.Construction.Travel.Word Tile.Construction.Travel.RouteOK in (
                (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                              at hidx <;>
                    interval_cases idx <;>
                    simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
                      List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;>
    first | exact
                ⟨by trivial,by simp [tdnOff]; omega⟩ | simp
                                                        [Tile.Construction.Chain.CrossSplit.siteLeg]
                                                        at hsite

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

/-- At an intake lane point of height at least -1, a foreign crossing is
an even final TDN pass. The incoming edge is proved from the original setting. -/
theorem foreign_lane_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles
        hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
  obtain ⟨s,idx,i,site,hAt,hsite,-,-,hfin,-⟩ :=
    foreign_lane_window ancestry materials o x hx c r hne hr hp q hq hy hO
  obtain ⟨hseg,hi⟩ := final_window_index code.tiles.length bay idx i site hAt.1 hsite hfin
  have hcl := hAt.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,hpass,p,hkind,-⟩ := hcl
  have hpassEq : (⟨tdnOff bay+i,hpass⟩ : Fin 12) = 11 := Fin.ext hi
  rw [hpassEq] at hkind
  have he : x.source.context.kind = .tdn 11 p := hkind
  rw [tdn11_kind_parity hO he] at he
  exact he

omit materials

include materials

/-- Foreign material meeting a structural Q6 site is an even final TDN pass. -/
theorem foreign_q6_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  let q := Position.translate (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
      c.original.bits.length column.val) mv.1
  have hq : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
      (.q6 column index)).1 =
      c.place q := by
    change ((c.q6Moves column).get index).1 = _
    unfold ReceiverContext.q6Moves
    exact congrArg Prod.fst heq.symm
  have hb := Tile.Construction.Intake.ReceiverCube.q6Piece_bounds c.original.bits c.word_eq
      c.fields.fields_length
    column.val column.isLt hmv
  have hc := (Tile.Construction.Intake.ReceiverCube.q6_station_coords c.original.bits.length
      column.val column.isLt mv.1).2.1
  have hy : -1 ≤ q 1 := by
    change -1 ≤ Position.translate _ mv.1 1
    rw [hc]
    exact hb.2.1.1
  exact foreign_lane_final ancestry materials o x hx c (.q6 column index) hne
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _ trivial) hp q hq hy hO

end ActualLane

end

end Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn11_kind_parity

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_lane_final

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_q6_final



end

-- source: Tile.Construction.Labels.ForeignIntakePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakePrefix

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

/-- The TDN context clause identifies the actual source word, rather than
only its length or its represented payload. -/
theorem tdn_word {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (hO : O_at code hcode hseed ρ bay x) (j : Fin 12) (p : Bool)
    (hkind : x.source.context.kind=.tdn j p) : x.source.context.word.bits=wFin ρ bay := by
  have hctx : x.source.context=⟨x.source.context.word,.tdn j p⟩ := by
    cases h : x.source.context with
    | mk word kind => simp only [h] at hkind ⊢; cases hkind; rfl
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl
  obtain ⟨hseg,-⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  exact hword

/-- The entire final TDN pass has the receiver's exact next-pass frame,
including station atoms that do not themselves carry a handoff. -/
theorem tdn_final_frame {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hedge : (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)=
      Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) :
    x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame := by
  have hctx : x.source.context=⟨x.source.context.word,.tdn 11 false⟩ := by
    cases h : x.source.context with
    | mk word kind => simp only [h] at hkind ⊢; cases hkind; rfl
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  rw [hctx] at hcl
  obtain ⟨hseg,hfr⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  rw [hseg] at hcl
  obtain ⟨-,hpass,q,hkind,hword⟩ := hcl
  have hi : (i : Int)=(legAt code.tiles.length bay idx).hi := by
    rw [(tdn_leg code.tiles.length bay hidx hseg).2.1]
    have hv := congrArg Fin.val (RunKind.tdn.inj hkind).1
    simp only [Fin.val_natCast] at hv
    omega
  have he : (Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).val =
      (Tile.Construction.Passes.Fan.StructuralWord.chainId bay+s)%4 := by
    rw [Tile.Construction.Intake.DeliveryGeometry.exitSide_eq,← ρ.frame_eq,hs,Nat.add_comm,
        Nat.add_mod_mod]
  rw [hfr]
  unfold fr
  rw [hi,Tile.Construction.Intake.DeliveryGeometry.tdnFrameLanding code.tiles.length ρ.word.sender s
      bay hidx hseg _ he]
  change ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) 0,
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).2⟩=c.firstFrame
  rw [hedge]
  rfl

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

end

end Tile.Construction.Labels.ForeignIntakePrefix

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms tdn_final_frame

open Tile.Construction.Labels.ForeignIntakePrefix in
#print axioms same_word_q6_miss



end

-- source: Tile.Construction.Intake.DesiredTakeContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chosen_roles_native (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.prefixStation] using hrole
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.currentStation] using hrole

open Tile.Construction.Progress.CaseClaimNoEntry

theorem receiverRoles_moves (c : ReceiverContext code) :
    (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move =
      intakeScript hcode hseed c ++ c.retMoves hcode hseed ++ c.cdMoves hcode hseed := by
  simp only [receiverRoles, List.map_append, intakeScript]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    ReceiverRole.ret ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    ReceiverRole.cd ReceiverRole.move (fun _ => rfl)]

theorem desiredList_eq (c : ReceiverContext code) (take : SelectStationRole) :
    desiredList (hcode := hcode) (hseed := hseed) c take =
      (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move ++
        entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take) := by
  rw [receiverRoles_moves]
  simp only [desiredList, List.append_assoc]

theorem cube (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ a ∈ desiredList (hcode := hcode) (hseed := hseed) c take,
      Tile.Construction.Progress.FiniteEnvelope.InCube code c.receiver a.1 := by
  rw [desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact Tile.Construction.Intake.ReceiverCube.receiverCube c r
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hn := chosen_roles_native c take hrole r hr
    have hc := Tile.Construction.Select.Cube.selectCube r ⟨c, hn⟩
    have hs : r.word.sender = c.receiver := by rw [hn.1]; rfl
    simpa only [Tile.Construction.Progress.FiniteEnvelope.InCube, hs] using hc

end

end Tile.Construction.Intake.DesiredTakeContinuation



end

-- source: Tile.Construction.Intake.ProspectiveReceiverAmbient
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiverAmbient

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- No actual registered source in the certificate is owned by an
undecoded block. This covers all five source families and both histories. -/
theorem owner_ne_undecoded (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (o : cert.history.NonseedOccurrence) :
    (cert.ancestry.registration o).source.owner≠y := by
  intro howner
  obtain ⟨t,ht⟩ := cert.owner_decoded o
  rw [howner,hy] at ht
  cases ht

/-- Every actual nonseed atom inside an undecoded block is a foreign
outgoing atom, with depth at most 122 from one crossed face. -/
theorem nonseed_in_undecoded (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (o : cert.history.NonseedOccurrence)
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (cert.history.placement o).position=
      Tile.Construction.Encoding.GridLayout.slice.embed y) :
    ∃ x : Occurrence, (cert.ancestry.registration o).source=.outgoing x ∧ x.owner≠y ∧
      ∃ f : Fin 4, Tile.Construction.Native.RetentionNotch.depthOf
          (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
        (Tile.Construction.Model.ServiceModel.centred code.tiles.length
            (Tile.Construction.Encoding.GridLayout.slice.embed y)
          (cert.history.placement o).position)≤122 := by
  have hne := owner_ne_undecoded cert y hy o
  have he := Tile.Construction.Tower.Sites.registrationEnvelope code hcode hseed G cert.history
    cert.raw cert.ancestry cert.materials o
  rcases he with hin | ⟨hout,f,hblock,hdepth⟩
  · rw [hc] at hin
    exact False.elim (hne (embed_injective hin.symm))
  · rw [hc] at hdepth
    cases hs : (cert.ancestry.registration o).source with
    | outgoing x =>
      refine ⟨x,rfl,?_,f,hdepth⟩
      simpa only [hs,AuthSource.owner] using hne
    | receiver c r => simp only [hs,IsOutgoingSource] at hout
    | selectStation r choice => simp only [hs,IsOutgoingSource] at hout
    | selectReturn r choice => simp only [hs,IsOutgoingSource] at hout
    | dispatch d => simp only [hs,IsOutgoingSource] at hout

/-- Exact occupied-site census in an undecoded block: literal seed, or a
registered foreign outgoing source. No future HEAD or receiver is introduced. -/
theorem occupied_census (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (p : Position 3) (t : TileType 3 (GluePort String))
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        p=Tile.Construction.Encoding.GridLayout.slice.embed y)
    (hp : G.1 p=some t) :
    (simulator code hcode hseed).seed p=some t ∨
    ∃ (o : cert.history.NonseedOccurrence) (x : Occurrence),
      (cert.ancestry.registration o).source=.outgoing x ∧
      (cert.history.placement o).position=p ∧ (cert.history.placement o).tile=t ∧ x.owner≠y ∧
      ∃ f : Fin 4, Tile.Construction.Native.RetentionNotch.depthOf
          (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
        (Tile.Construction.Model.ServiceModel.centred code.tiles.length
            (Tile.Construction.Encoding.GridLayout.slice.embed y) p)≤122 := by
  rcases final_seed_or_occurrence cert.history hp with hs | ⟨o,hpos,htile⟩
  · exact Or.inl hs
  · obtain ⟨x,hx,hne,f,hd⟩ := nonseed_in_undecoded cert y hy o (by rw [hpos]; exact hc)
    rw [hpos] at hd
    exact Or.inr ⟨o,x,hx,hpos,htile,hne,f,hd⟩

/-- The initialized seed centre cannot be a registered claim in this
actual certificate history, whether finite or omega. -/
theorem claim_receiver_ne_seed (cert : LineageCertificate code hcode hseed G alpha)
    (o : cert.history.NonseedOccurrence) (c : ReceiverContext code)
    (hreg : (cert.ancestry.registration o).source=.receiver c .claim) :
    c.receiver≠(nativeSeedInput code hseed).origin := by
  intro heq
  obtain ⟨tile,hseedTile,-⟩ := Tile.Construction.Transport.SenderPrime.seed_centre (code := code)
      (hcode := hcode) (hseed := hseed)
  have hcenter : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center=
      Tile.Construction.Model.Repr.centerOff code.tiles.length := by
          rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hsite : Tile.Construction.Transport.WitnessTransport.cellPos
      (nativeSeedInput code hseed).origin
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center=c.centre hcode
          hseed := by
    rw [hcenter,Tile.Construction.Intake.ReceiverCube.context_centre,heq]
  have hn := (cert.ancestry.registration o).node_eq
  rw [hreg] at hn
  have hp : (cert.history.placement o).position=c.centre hcode hseed := (congrArg Prod.fst hn).symm
  have hnone := Tile.Construction.Tower.Sites.history_nonseed cert.history o
  rw [hp,← hsite,hseedTile] at hnone
  cases hnone

/-- An actual source selection is rooted outside the initialized seed
owner, without assuming its future dispatch root is already registered. -/
theorem selection_sender_ne_seed (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    sel.root.word.sender≠(nativeSeedInput code hseed).origin := by
  have hs : sel.role.word.sender=sel.root.word.sender := by
    rw [sel.word_eq]
    change sel.context.receiver=sel.root.word.sender
    exact sel.receiver_eq.trans sel.root_sender.symm
  have hsel : Tile.Construction.Progress.FiniteEnvelope.SelectPresent cert.ancestry
      sel.root.word.sender :=
    ⟨sel.take,Or.inl ⟨sel.role,sel.choice,sel.take_reg,hs⟩⟩
  obtain ⟨claim,c,hclaim,hreceiver⟩ :=
      Tile.Construction.Progress.OwnerDescent.selectPresent_claimPresent hsel
  intro hroot
  exact claim_receiver_ne_seed cert claim c hclaim (hreceiver.trans hroot)

/-- Seed clearance of the actual-selection prospective receiver, with
arbitrary future references and version. -/
theorem prospective_seed_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take,
      (simulator code hcode hseed).seed a.1=none := by
  apply desired_seed_vacant cert _ (by change alpha.1
                                          (Tile.Construction.Model.ServiceInstallLayout.destination
                                          _)=none; rw [hface]; exact hy)
    (take := take) (htake := htake)
  change (Tile.Construction.Model.ServiceInstallLayout.incoming
      (Tile.Construction.Model.ServiceInstallLayout.destination _)
    (Tile.Construction.Model.ServiceInstallLayout.receivingSide _)).1≠_
  rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination]
  exact selection_sender_ne_seed cert sel

/-- The entire prospective continuation is vacant in the original ambient
assembly. Actual foreign roots are compared to the actual source TAKE;
no registration of a future receiver or future dispatch is used. -/
theorem prospective_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take,
      G.1 a.1=none := by
  let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
      futureVersion
  have hrecv : c.receiver=y := hface
  have hyc : alpha.1 c.receiver=none := by rw [hrecv]; exact hy
  have hseedV := prospective_seed_vacant cert y hy e sel bay hface
    futureGate futureHead futureVersion take htake
  intro a ha
  cases hp : G.1 a.1 with
  | none => rfl
  | some tile =>
    obtain ⟨column,index,haq⟩ := desired_occupied_q6 cert c hyc take htake a ha tile hp
    have hc := Tile.Construction.Intake.DesiredTakeContinuation.cube c take htake a ha
    rcases occupied_census cert c.receiver hyc a.1 tile hc hp with hs | ⟨o,x,hx,hpos,htile,hne,f,hd⟩
    · rw [hseedV a ha] at hs
      cases hs
    · obtain ⟨src,d,bayD,hreg,hanc,hlt,hO⟩ :=
        Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o
            x hx
      have hpoint : (cert.history.placement o).position=
          (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
              (.q6 column index)).1 := by
        rw [hpos,haq]
      have hedge := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge cert.ancestry
          cert.materials o x hx c
        (.q6 column index) hne (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _
            trivial) hpoint hO
      have hcEdge : Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
          c.side=Tile.Construction.Intake.ProspectiveReceiver.edge sel bay := by
        exact Tile.Construction.Model.ServiceInstallLayout.incoming_destination _
      have hw := Tile.Construction.Intake.ProspectiveWordCoupling.registered_prospective_edge_wFin
          cert sel src d hreg
        bayD bay (hedge.trans hcEdge)
      have hkind := Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_q6_final cert.ancestry
          cert.materials
        o x hx c column index hne hpoint hO
      have hcword : c.original.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root
          bay :=
        Tile.Construction.Intake.ProspectiveReceiver.context_original_bits sel bay futureGate
            futureHead futureVersion
      have hword := (Tile.Construction.Labels.ForeignIntakePrefix.tdn_word hO 11 false hkind).trans
          (hw.trans hcword.symm)
      have hframe := Tile.Construction.Labels.ForeignIntakePrefix.tdn_final_frame c hO hkind hedge
      have hn := (cert.ancestry.registration o).node_eq
      rw [hx] at hn
      have hxpos : x.position=(cert.history.placement o).position := congrArg Prod.fst hn
      exact False.elim (Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss c x column
          index hkind hword hframe
        (hxpos.trans hpoint))

/-- Ambient compatibility of the exact desired TAKE continuation for a
prospective receiver, in finite or omega lineage certificates. -/
theorem compatible_proof (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    Tile.Construction.Progress.FirstMissing.Compatible G.1
        (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
      (hseed := hseed) (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate
          futureHead futureVersion) take) := by
  intro a ha
  exact Or.inl (prospective_vacant cert y hy e sel bay hface futureGate futureHead futureVersion
      take htake a ha)

end

end Tile.Construction.Intake.ProspectiveReceiverAmbient

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms occupied_census

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms selection_sender_ne_seed

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms prospective_seed_vacant

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms desired_occupied_q6



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.ProspectiveReceiverAmbient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Invariant.RootOwnership in
open Tile.Construction.Seed.Interior in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take),
    Tile.Construction.Progress.FirstMissing.Compatible G.1
        (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
      (hseed := hseed) (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate
          futureHead futureVersion) take) :=
  @Tile.Construction.Intake.ProspectiveReceiverAmbient.compatible_proof
end
