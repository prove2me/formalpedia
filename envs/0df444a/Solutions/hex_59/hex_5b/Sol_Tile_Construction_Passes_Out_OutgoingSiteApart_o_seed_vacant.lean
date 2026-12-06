-- Prove2me | solution 1 for Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:20:59.756831+00:00
-- url     : https://prove2.me/submissions/3d5b3b9d-a797-4683-86b0-161a633dea2e

import Definitions.hex_3b.hex_fb.Def_Tile_Construction_Take_LastNative
import Definitions.hex_cd.hex_ed.Def_Tile_Construction_Seed_StaticFacts
import Definitions.hex_c4.hex_09.Def_Tile_Construction_Native_KeysClaims
import Theorems.hex_b3.hex_9a.Thm_Tile_Construction_Labels_ForeignIntakeGeometry_o_cross_window
import Definitions.hex_45.hex_7e.Def_Tile_Construction_Take_AuthNative
import Theorems.hex_21.hex_3b.Thm_Tile_Construction_Seed_KeyClassification_side_source_roles_all
import Theorems.hex_83.hex_1f.Thm_Tile_Construction_Passes_Out_OutgoingSiteApart_o_home_far
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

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

/-- `at_ n q r` is the the source analysis placement `origin(c, q) + (c/2, c/2, c/2) + r`
(`Tile.Construction.Seed.MacroSeedDecode.placeR5` with `q = slice.embed p₀`). -/
theorem at_eq_origin_add (n : ℕ) (q : Position 3) (r : Pt) :
    at_ n q r = Position.translate (Blocks.origin (Tile.Construction.Model.Repr.blockScale n) q)
      (Position.translate (Tile.Construction.Model.Repr.frameShift n) (vec r)) := by
  funext k
  simp only [at_, Position.translate, Blocks.origin, Tile.Construction.Model.Repr.frameShift,
      Pi.add_apply]
  fin_cases k <;> simp [Tile.Construction.Race.Generated.pos, vec] <;> ring

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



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

end Tile.Construction.Family.F0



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

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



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

theorem resOK_all : ∀ b f l : Bool, (branchTemplates b f l).all (resOK b f l) = true := by
  decide +kernel

/-- **The residue cells of every branch template**, at depth `e.y + 97 ≥ 113`. -/
theorem branch_resCell (b f l : Bool) (e : Entry) (he : e ∈ branchTemplates b f l)
    (hy : 16 ≤ e.y) :
    (e.x, e.y + 97, e.z) ∈ resCol b f ∨
      (l = true ∧ (e.x - 32, e.y + 97, e.z) ∈ resEnd) ∨
      (l = false ∧ ∀ b' : Bool, (e.x - 32, e.y + 97, e.z) ∈ resCol b' false) := by
  have h := List.all_eq_true.mp (resOK_all b f l) e he
  have hy' : ¬ e.y < 16 := by omega
  simp only [resOK, decide_eq_false hy', Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  rcases h with (h | ⟨hl, h⟩) | ⟨⟨hl, h0⟩, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hl, h⟩)
  · refine Or.inr (Or.inr ⟨hl, fun b' => ?_⟩)
    cases b' <;> assumption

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

/-- The axis cells `(0, y, z)` with `0 ≤ y ≤ H`, `-32 ≤ z ≤ -14`. -/
theorem sideOK_axis (n : ℕ) (w : List Bool) {y z : ℤ} (hy0 : 0 ≤ y)
    (hy : y ≤ Tile.Construction.Model.Repr.halfScale n) (hz0 : -32 ≤ z) (hz : z ≤ -14) :
        SideOK n w 0 y z := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  refine ⟨by omega, le_rfl, hy0, by omega, hz0, by omega, fun _ => ⟨rfl, hz⟩, fun h => ?_⟩
  left; omega

/-- The lane cells. -/
theorem sideOK_lane (n : ℕ) (w : List Bool) {q : Position 3} (hq : q ∈ lanePath n) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hY := laneY_eq n
  have hX := laneX_eq n
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < laneY n := by
        have := List.mem_range.mp hj; omega
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, le_rfl, by omega, by omega, le_rfl, by omega,
        fun _ => ⟨rfl, by omega⟩, fun _ => Or.inl (by omega)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' : (j : ℤ) < -laneX n := by
        have := List.mem_range.mp hj; omega
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, by omega, by omega, by omega, le_rfl, by omega,
        fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj' := List.mem_range.mp hj
    simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => absurd h (by omega), fun _ => Or.inl (by omega)⟩

/-- The residue cells. -/
theorem sideOK_residue (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ (seedManifest branchTemplates (resOrigin n) w).map (·.position)) :
    SideOK n w (q 0) (q 1) (q 2) := by
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have hb := branchTemplates_bounds _ _ _ e he
  have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
  have hx : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 0 =
      -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  have hy : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 1 =
      Tile.Construction.Model.Repr.halfScale n + 97 + e.y := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  have hz : (Tile.Construction.Seed.Columns.colCell (resOrigin n) i e).position 2 = e.z := by
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]
  rw [hx, hy, hz]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    fun h => absurd h (by omega), fun _ => ?_⟩
  by_cases hd : e.y < 16
  · left; omega
  right
  have hdep : Tile.Construction.Model.Repr.halfScale n + 97 + e.y -
      Tile.Construction.Model.Repr.halfScale n = e.y + 97 := by ring
  have hu : -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) + 32 * Lz n + 17 = 32 * (i : ℤ) + e.x := by
    ring
  rw [hdep, hu]
  have hget : w.getD i false = w[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have he' : e ∈ branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
    have : Tile.Construction.Seed.Columns.colTemplate branchTemplates w i =
        branchTemplates w[i] (decide (i = 0)) (i + 1 == w.length) := by
      unfold Tile.Construction.Seed.Columns.colTemplate
      rw [hget]
      congr 1
    rw [← this]; exact he
  rcases branch_resCell _ _ _ e he' (by omega) with h | ⟨hl, h⟩ | ⟨hl, h⟩
  · left
    refine ⟨i, hi, ?_⟩
    have : 32 * (i : ℤ) + e.x - 32 * (i : ℤ) = e.x := by ring
    rw [this]; exact h
  · right
    have hil : i + 1 = w.length := by simpa using hl
    have : 32 * (i : ℤ) + e.x - 32 * (w.length : ℤ) = e.x - 32 := by
      rw [← hil]; push_cast; ring
    rw [this]; exact h
  · left
    have hil : i + 1 < w.length := by
      have : i + 1 ≠ w.length := by simpa using hl
      omega
    refine ⟨i + 1, hil, ?_⟩
    have h1 : decide (i + 1 = 0) = false := by simp
    have : 32 * (i : ℤ) + e.x - 32 * ((i + 1 : ℕ) : ℤ) = e.x - 32 := by push_cast; ring
    rw [this, h1]; exact h _

variable {SL : Type} [DecidableEq SL]

/-- The placement difference: a cell placed in the neighbour block `p₀ + d` at `w` is
the cell placed in `p₀` at `w + c·d`. -/
theorem at_neighbour_eq {n : ℕ} {p₀ q : Position 3} {w r : Pt}
    (h : at_ n q w = at_ n p₀ r) (i : Fin 3) :
    vec r i = vec w i + 2 * Tile.Construction.Model.Repr.halfScale n * (q i - p₀ i) := by
  have hi := congrFun h i
  have hc := Tile.Construction.Chain.RetentionCommit.scale_eq_two_half n
  have hs : scaleInt (Tile.Construction.Model.Repr.blockScale n) =
      (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  simp only [at_, hs, hc] at hi
  linear_combination -hi

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

/-- `placeR5` in `at_` form. -/
theorem placeR5_eq_at (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    Tile.Construction.Seed.MacroSeedDecode.placeR5 n y₀ r =
        at_ n (slice.embed y₀) (r 0, r 1, r 2) := by
  rw [Tile.Construction.Chain.RetentionSeedLayout.at_eq_origin_add]
  unfold Tile.Construction.Seed.MacroSeedDecode.placeR5
  congr 2
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

open Tile.Construction.Model.Witness in
/-- The per-code simulator starts from the decoded seed of its program. -/
theorem simulator_seedState (D : R5CodeData platform index code hcode) :
    D.simulator.seedState.1 = D.program.decodeSeed index := rfl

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

-- source: Tile.Construction.Take.AuthNative
section

set_option autoImplicit false

namespace Tile.Construction.Take.AuthNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Select.CarriedWordSelection (codeTab recTile segDir)

open Tile.Construction.Encoding.SideEncoder (Mark bindingSet)

section Native

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native program's seed list is the emitted R5 seed list of the singleton input. -/
theorem native_program_seed :
    (ND code hcode hseed scalePred decoder).program.seed =
      Tile.Construction.Seed.MacroSeedProgram.r5SeedList code.tiles.length
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
          Tile.Construction.Seed.MacroSeedProgram.centreRel)
        (Tile.Construction.Seed.MacroSeedValid.r5Tid
            Tile.Construction.Platform.TileNumbering.tileIndex
            Tile.Construction.Seed.Inventory.runtimeLabel
          code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
              hseed).entry.1.decode 2)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode)) :=
  rfl

end Native

end Tile.Construction.Take.AuthNative



end

-- source: Tile.Construction.Seed.StaticFacts
section

set_option autoImplicit false

namespace Tile.Construction.Seed.StaticFacts

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Seed.MacroSeedLane (SideOK sideOK_axis sideOK_lane sideOK_residue half_ge Lz_nonneg laneY_eq laneX_eq at_neighbour_eq)

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Native.KeysClaims (nD)

theorem seedQ_lane (n : ℕ) (w : List Bool) {q : Position 3} (hq : q ∈ lanePath n) :
    SeedQ n w q := by
  refine ⟨sideOK_lane n w hq, fun hy => ?_⟩
  have hw := half_ge n
  have hL := Lz_nonneg n
  have hY := laneY_eq n
  have hX := laneX_eq n
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
      omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
    omega

theorem seedQ_residue (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3}
    (hq : q ∈ (Tile.Construction.Seed.Columns.seedManifest
        Tile.Construction.Seed.MacroSeedBranch.branchTemplates
      (Tile.Construction.Seed.MacroSeedLane.resOrigin n) w).map (·.position)) :
    SeedQ n w q := by
  refine ⟨sideOK_residue n hlen hq, fun hy => ?_⟩
  exfalso
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, -, e, he, rfl⟩ := Tile.Construction.Seed.Columns.mem_seedManifest.mp hc
  have hb := Tile.Construction.Seed.MacroSeedBranch.branchTemplates_bounds _ _ _ e he
  have hy' : (Tile.Construction.Seed.Columns.colCell
      (Tile.Construction.Seed.MacroSeedLane.resOrigin n) i e).position 1 =
      Tile.Construction.Model.Repr.halfScale n + 97 + e.y := by
    simp [Tile.Construction.Seed.Columns.colCell, Tile.Construction.Seed.Columns.cellPos,
        Tile.Construction.Seed.MacroSeedLane.resOrigin, Tile.Construction.Seed.Columns.pos,
      Tile.Construction.Seed.MacroSeedCensus.pos]
  rw [hy'] at hy
  omega

theorem seedQ_axis (n : ℕ) (w : List Bool) {q : Position 3} (h0 : q 0 = 0) (h1 : q 1 = 0)
    (hz0 : -32 ≤ q 2) (hz : q 2 ≤ -14) : SeedQ n w q := by
  have hw := half_ge n
  refine ⟨?_, fun _ => ⟨h0, Or.inr ⟨h1, hz0, hz⟩⟩⟩
  have hL := Lz_nonneg n
  rw [h0, h1]
  exact sideOK_axis n w le_rfl (by omega) hz0 hz

theorem centreRel_coords : Tile.Construction.Seed.MacroSeedProgram.centreRel 0 = 0 ∧
    Tile.Construction.Seed.MacroSeedProgram.centreRel 1 = 0 ∧
        Tile.Construction.Seed.MacroSeedProgram.centreRel 2 = -14 :=
  ⟨rfl, rfl, rfl⟩

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- **Every native seed cell**, with its branch: `p = at_ n Y₀ (ρ_k q)` with `q` of seed shape,
and a cell outside the seed block (`y > H`) belongs to an emitted branch. -/
theorem seed_cell_cases {p : Cell}
    (hp : (nD code hcode hseed scalePred decoder).simulator.seedState.1 p ≠ none) :
    ∃ (k : Fin 4) (q : Position 3),
      p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed
          (Y₀ code hseed))
        (rho k q 0, rho k q 1, rho k q 2) ∧
      SeedQ code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).words hcode k) q ∧
      (Tile.Construction.Model.Repr.halfScale code.tiles.length < q 1 →
        (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k =
            true) := by
  have hrho0 : ∀ q : Position 3, rho 0 q = q := by
    intro q; funext i; fin_cases i <;> rfl
  have hlen := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words_length
      hcode
  rw [Tile.Construction.Seed.MacroSeedLane.simulator_seedState
      (nD code hcode hseed scalePred decoder)] at hp
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨entry, hmem, hpos, -⟩ := ProgramData.decodeSeed_eq_some hτ
  rw [Tile.Construction.Take.AuthNative.native_program_seed code hcode hseed scalePred decoder,
    Tile.Construction.Seed.MacroSeedProgram.r5SeedList, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · refine ⟨0, Tile.Construction.Seed.MacroSeedProgram.centreRel, ?_, ?_, fun h => absurd h ?_⟩
    · rw [← hpos, Tile.Construction.Seed.MacroSeedProgram.position_posCode,
        Tile.Construction.Seed.MacroSeedLane.placeR5_eq_at, hrho0]
      rfl
    · exact seedQ_axis _ _ centreRel_coords.1 centreRel_coords.2.1
        (by rw [centreRel_coords.2.2]; omega) (by rw [centreRel_coords.2.2])
    · have := half_ge code.tiles.length
      have := Lz_nonneg code.tiles.length
      have h1 := centreRel_coords.2.1
      omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hp' : p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed
        (Y₀ code hseed))
        (r 0, r 1, r 2) := by
      rw [← hpos, Tile.Construction.Seed.MacroSeedProgram.position_posCode,
          Tile.Construction.Seed.MacroSeedLane.placeR5_eq_at]
      rfl
    unfold Tile.Construction.Seed.MacroSeedProgram.seedRelM at hr
    rcases List.mem_append.mp hr with ht | hr
    · unfold trunk at ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hj' := List.mem_range.mp hj
      refine ⟨0, _, by rw [hp', hrho0], seedQ_axis _ _ rfl rfl
        (by simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_two,
            Matrix.tail_cons,
          Matrix.head_cons]; omega)
        (by simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_two,
            Matrix.tail_cons,
          Matrix.head_cons]; omega), fun h => ?_⟩
      exfalso
      have := half_ge code.tiles.length
      simp only [Tile.Construction.Seed.MacroSeedCensus.pos, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at h
      have := Lz_nonneg code.tiles.length
      omega
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
      by_cases hm : (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode
          k = true
      · rw [if_pos hm] at hk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        refine ⟨k, q, hp', ?_, fun _ => hm⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact seedQ_lane _ _ hq
        · exact seedQ_residue _ (hlen k) hq
      · rw [if_neg hm] at hk
        simp at hk

/-- A block offset is `-1`, `0` or `1` when both sides of `a = b + 2H d` are small. -/
theorem d_cases {H d a b : ℤ} (hH : 671 ≤ H) (h : a = b + 2 * H * d) (ha0 : -(H + 200) ≤ a)
    (ha1 : a ≤ H + 200) (hb0 : -H ≤ b) (hb1 : b ≤ H) : d = -1 ∨ d = 0 ∨ d = 1 := by
  have h1 : d ≤ 1 := by
    by_contra hd
    push_neg at hd
    nlinarith
  have h2 : -1 ≤ d := by
    by_contra hd
    push_neg at hd
    nlinarith
  omega

/-- **A seed cell at offset `w` of block `b`**: it is a seed-frame cell `ρ_k q` of seed shape
whose coordinates differ from `w` by `2H·(b - Y₀)` in the plane, with `b - Y₀ ∈ {-1,0,1}²`. -/
theorem seed_hit {p : Cell}
    (hp : (nD code hcode hseed scalePred decoder).simulator.seedState.1 p ≠ none)
    (b : Macro) (w : Tile.Construction.Model.Scale.Pt)
        (hw : InCube (Tile.Construction.Model.Repr.halfScale code.tiles.length) w)
    (hpw : p = at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed b)
        w) :
    ∃ (k : Fin 4) (q : Position 3) (d0 d1 : ℤ),
      SeedQ code.tiles.length ((Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).words hcode k) q ∧
      (Tile.Construction.Model.Repr.halfScale code.tiles.length < q 1 →
        (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true) ∧
      d0 = b 0 - Y₀ code hseed 0 ∧ d1 = b 1 - Y₀ code hseed 1 ∧
      (d0 = -1 ∨ d0 = 0 ∨ d0 = 1) ∧ (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) ∧
      rho k q 0 = w.1 + 2 * Tile.Construction.Model.Repr.halfScale code.tiles.length * d0 ∧
      rho k q 1 = w.2.1 + 2 * Tile.Construction.Model.Repr.halfScale code.tiles.length * d1 ∧
      rho k q 2 = w.2.2 := by
  obtain ⟨k, q, hpq, hQ, hm⟩ := seed_cell_cases code hcode hseed scalePred decoder hp
  rw [hpw] at hpq
  have e0 := at_neighbour_eq hpq 0
  have e1 := at_neighbour_eq hpq 1
  have e2 := at_neighbour_eq hpq 2
  simp only [vec, Tile.Construction.Model.ServiceInstallLayout.slice,
      Tile.Construction.Encoding.GridLayout.slice,
    SliceEmbedding.plane2In3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e0 e1 e2
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  have hQ' := hQ
  obtain ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1, -, -⟩, -⟩ := hQ
  obtain ⟨w0, w1, w2⟩ := w
  simp only [InCube] at hw
  simp only at e0 e1 e2 ⊢
  have hr : ∀ i : Fin 3, -(Tile.Construction.Model.Repr.halfScale code.tiles.length + 200) ≤
      rho k q i ∧
      rho k q i ≤ Tile.Construction.Model.Repr.halfScale code.tiles.length + 200 := by
    clear e0 e1 e2 hpq hpw
    intro i
    fin_cases
        k <;> fin_cases
                i <;> simp [rho,
                        Tile.Construction.Seed.MacroSeedCensus.pos] <;> constructor <;> omega
  refine ⟨k, q, _, _, hQ', hm, rfl, rfl, ?_, ?_, by linarith, by linarith, by linarith⟩
  · exact d_cases (by omega) e0 (hr 0).1 (hr 0).2 (by omega) (by omega)
  · exact d_cases (by omega) e1 (hr 1).1 (hr 1).2 (by omega) (by omega)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination sideStep opp rotSide gX gY)

end Tile.Construction.Seed.StaticFacts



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

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Seed.Interior
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Interior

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
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The scale is twice the half scale. -/
theorem scale_eq_two_half (n : ℕ) :
    Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hh := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  unfold Blocks.scaleInt Tile.Construction.Model.Repr.blockScale
  simp only [PNat.mk_coe]
  rw [hh,hc]
  unfold Tile.Construction.Chain.RetentionHome.hz
  push_cast
  ring

/-- A cell is the block embedding of its centred coordinates, which lie in the cube. -/
theorem at_centred_of_blockIndex (n : ℕ) {p q : Position 3}
    (hp : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q) :
    Tile.Construction.Chain.RetentionCommit.at_ n q (Tile.Construction.Model.ServiceModel.centred n
        q p) = p ∧
      Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
          (Tile.Construction.Model.ServiceModel.centred n q p) := by
  have hmem : p ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale n) q :=
      (Blocks.mem_cells_iff _ _ _).mpr hp
  obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hmem
  have hs := scale_eq_two_half n
  have hr : ∀ i, ((r i : ℕ) : ℤ) < Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale n) := by
    intro i
    unfold Blocks.scaleInt
    exact_mod_cast (r i).isLt
  refine ⟨?_,?_⟩
  · funext k
    fin_cases k <;>
      simp [Tile.Construction.Chain.RetentionCommit.at_,
          Tile.Construction.Model.ServiceModel.centred, Tile.Construction.Chain.RetentionHome.vec,
          Blocks.cellOf]
  · have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp only [Tile.Construction.Chain.RetentionCommit.InCube,
        Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end

end Tile.Construction.Seed.Interior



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

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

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

theorem chainOf_length (n : ℕ) (bay : Fin 3) : (chainOf n bay).length = len bay := by
  fin_cases bay <;> rfl

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- **CrossFace** (§2.3): if a crossing site's leg is a leg of the chain of bay `bay`, the site
crosses the face of that chain (`faceIdx (slotSite bay)`: `0, 1, 3`). -/
theorem crossFace (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) :
    Tile.Construction.Chain.RetentionCommit.faceIdx s' =
        Tile.Construction.Chain.RetentionCommit.faceIdx
        (Tile.Construction.Model.ServiceInstallLayout.slotSite bay) := by
  subst hs
  fin_cases bay <;> cases s' <;>
    simp [chainOf, chain0, chain1, chain3, Tile.Construction.Chain.CrossSplit.siteLeg]
        at hl ⊢ <;> rfl

/-- CrossFace in the form of `Tile.Construction.Chain.RetentionCommit.face`: the face of the
crossing is the exit side of the bay. -/
theorem crossFace_exit (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : Tile.Construction.Chain.CrossSplit.siteLeg n s' = l) (side : Fin 4) :
    Tile.Construction.Chain.RetentionCommit.face side s' =
        Tile.Construction.Model.ServiceInstallLayout.exitSide side bay := by
  simp only [Tile.Construction.Chain.RetentionCommit.face,
      Tile.Construction.Model.ServiceInstallLayout.exitSide, crossFace n bay hl hs]

theorem chainLegAt_mem_chainOf (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainOf n bay := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'

end Tile.Construction.Passes.Out.OutgoingLegs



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

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Labels.ForeignIntakeGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership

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

section Actual

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

end Actual

/-- The five-window witness locates the point in its actual crossed receiving strip. -/
theorem o_cross_strip {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) :
    ∃ v : Tile.Construction.Model.Scale.Pt,
      Tile.Construction.Chain.RetentionCommit.InStrip (Tile.Construction.Model.Repr.halfScale
          code.tiles.length)
        (Tile.Construction.Model.ServiceInstallLayout.exitSide
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) v ∧
      x.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed
            (Tile.Construction.Model.ServiceInstallLayout.destination
          (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay))) v := by
  obtain ⟨s,idx,i,site,hs,hAt,hsite,hlo,hhi,hbox,hpos⟩ := o_cross_window h hout
  let sd : Fin 4 := ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
  have hsd : sd = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    change s % 4 = _
    rw [← hs,ρ.frame_eq]
  have hface : Tile.Construction.Chain.RetentionCommit.face sd site =
      Tile.Construction.Model.ServiceInstallLayout.exitSide
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay := by
    rw [crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd,hsd]
  have hnot : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg
          code.tiles.length site).place (i : Int)
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) (s % 4)) := by
    intro hin
    apply hout
    rw [hpos,place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at _ _ hin
  have hstrip := Tile.Construction.Chain.RetentionCommit.strip_of_outside code.tiles.length sd site
      (i : Int)
    (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) hlo hhi hbox hnot
  change Tile.Construction.Chain.RetentionCommit.InStrip _
      (Tile.Construction.Chain.RetentionCommit.face sd site) _ at hstrip
  have hpoint := hpos
  rw [place_mod,Tile.Construction.Chain.RetentionCommit.place_eq_at,
    Tile.Construction.Chain.RetentionCommit.at_recv code.tiles.length _
        (Tile.Construction.Chain.RetentionCommit.face sd site)] at hpoint
  rw [hface] at hpoint hstrip
  rw [← Tile.Construction.Model.ServiceInstallLayout.embed_destination
    (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)] at hpoint
  exact ⟨_,hstrip,hpoint⟩

section ActualEdge

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

end ActualEdge

end

end Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms o_cross_window



end

-- source: Tile.Construction.Passes.Out.OutgoingSiteApart
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSiteApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Chain.RetentionCommit (InStrip)

open Tile.Construction.Passes.Out.RimBlank (InStripW)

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

/-- A receiving strip meets the widened strip of no other face. -/
theorem strip_face_eq {H : ℤ} (hH : 125 ≤ H) {f g : Fin 4} {w : Tile.Construction.Model.Scale.Pt}
    (hf : InStrip H f w) (hg : InStripW H g w) : f = g := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> fin_cases g <;> simp only [InStrip, InStripW] at hf hg <;>
    first | rfl | (exfalso; omega)

/-- An outgoing occurrence is in its sender cube, or in its exit face's receiving strip
of the destination block. -/
theorem o_home_or_cross {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x) :
    blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
        Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender ∨
      ∃ v : Tile.Construction.Model.Scale.Pt,
        InStrip (Tile.Construction.Model.Repr.halfScale code.tiles.length)
          (Tile.Construction.Model.ServiceInstallLayout.exitSide
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) v ∧
        x.position = Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed
              (Tile.Construction.Model.ServiceInstallLayout.destination
            (ρ.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
                (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay))) v := by
  by_cases hh : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender
  · exact Or.inl hh
  · exact Or.inr (Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_strip h hh)

theorem destination_left_cancel {a b : Position 2} {f : Fin 4}
    (h : Tile.Construction.Model.ServiceInstallLayout.destination (a, f) =
        Tile.Construction.Model.ServiceInstallLayout.destination (b, f)) :
    a = b := by
  have h' : Tile.Construction.Model.ServiceInstallLayout.sideStep f + a =
      Tile.Construction.Model.ServiceInstallLayout.sideStep f + b := h
  exact add_left_cancel h'

theorem half_ge (n : ℕ) : 125 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := Tile.Construction.Chain.RetentionCommit.half_ge n; omega

/-- **Every native seed cell of a nonseed block lies in the widened receiving strip of the
face towards the seed block.** -/
theorem seed_strip {b : Position 2} (hb : b ≠ (nativeSeedInput code hseed).origin)
    {w : Tile.Construction.Model.Scale.Pt} (hw : Tile.Construction.Chain.RetentionCommit.InCube
        (Tile.Construction.Model.Repr.halfScale code.tiles.length) w)
    (hs : (simulator code hcode hseed).seed
      (Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed b) w) ≠ none) :
    ∃ g : Fin 4, Tile.Construction.Model.ServiceInstallLayout.destination
        ((nativeSeedInput code hseed).origin, g) = b ∧
      InStripW (Tile.Construction.Model.Repr.halfScale code.tiles.length) g w := by
  rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native] at hs
  obtain ⟨k, q, d0, d1, hQ, -, hd0, hd1, hd0c, hd1c, e0, e1, -⟩ :=
    Tile.Construction.Seed.StaticFacts.seed_hit code hcode hseed 0 [] hs b w hw rfl
  obtain ⟨⟨hx0, hx1, hy0, hy1, -, -, -, -⟩, -⟩ := hQ
  have hH := Tile.Construction.Seed.MacroSeedLane.half_ge code.tiles.length
  have hL := Tile.Construction.Seed.MacroSeedLane.Lz_nonneg code.tiles.length
  have hqpos : q = Tile.Construction.Seed.MacroSeedCensus.pos (q 0) (q 1) (q 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hqpos] at e0 e1
  obtain ⟨w0, w1, w2⟩ := w
  simp only [Tile.Construction.Chain.RetentionCommit.InCube] at hw
  obtain ⟨hw0, hw1, hw2, hw3, -, -⟩ := hw
  have hdest : ∀ g : Fin 4, b 0 = (nativeSeedInput code hseed).origin 0 +
      Tile.Construction.Model.ServiceInstallLayout.sideStep g 0 → b 1 =
          (nativeSeedInput code hseed).origin 1 +
      Tile.Construction.Model.ServiceInstallLayout.sideStep g 1 →
      Tile.Construction.Model.ServiceInstallLayout.destination
          ((nativeSeedInput code hseed).origin, g) = b := by
    intro g h0 h1
    funext i
    fin_cases i
    · show Tile.Construction.Model.ServiceInstallLayout.sideStep g 0 +
        (nativeSeedInput code hseed).origin 0 = b 0
      rw [h0]; ring
    · show Tile.Construction.Model.ServiceInstallLayout.sideStep g 1 +
        (nativeSeedInput code hseed).origin 1 = b 1
      rw [h1]; ring
  have hne : ¬ (d0 = 0 ∧ d1 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hb
    funext i
    fin_cases i
    · show b 0 = (nativeSeedInput code hseed).origin 0
      have : (0 : ℤ) = b 0 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 0 := hd0
      change b 0 = Tile.Construction.Seed.StaticFacts.Y₀ code hseed 0
      omega
    · show b 1 = (nativeSeedInput code hseed).origin 1
      have : (0 : ℤ) = b 1 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 1 := hd1
      change b 1 = Tile.Construction.Seed.StaticFacts.Y₀ code hseed 1
      omega
  change d0 = b 0 - (nativeSeedInput code hseed).origin 0 at hd0
  change d1 = b 1 - (nativeSeedInput code hseed).origin 1 at hd1
  fin_cases k <;> simp [Tile.Construction.Seed.MacroSeedCensus.rho,
                      Tile.Construction.Seed.MacroSeedCensus.pos] at e0 e1
  · -- branch 0 exits towards `+y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = 1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨0, hdest 0 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 1 exits towards `-x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = -1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨3, hdest 3 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 2 exits towards `-y`
    have h0 : d0 = 0 := by rcases hd0c with rfl | rfl | rfl <;> first | rfl | omega
    have h1 : d1 = -1 := by
      rcases hd1c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨h0, rfl⟩).elim)
    subst h0 h1
    refine ⟨2, hdest 2 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega
  · -- branch 3 exits towards `+x`
    have h1 : d1 = 0 := by rcases hd1c with rfl | rfl | rfl <;> first | rfl | omega
    have h0 : d0 = 1 := by
      rcases hd0c with rfl | rfl | rfl <;> first | rfl | (exfalso; omega) | (exact (hne
          ⟨rfl, h1⟩).elim)
    subst h0 h1
    refine ⟨1, hdest 1 (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
                            Tile.Construction.Chain.RetentionCommit.dirOf]; omega)
      (by simp [Tile.Construction.Model.ServiceInstallLayout.sideStep,
              Tile.Construction.Chain.RetentionCommit.dirOf]; omega), ?_⟩
    simp only [InStripW]
    omega

/-- **The native seed is vacant at every outgoing occurrence of a nonseed sender outside
the seed block.** -/
theorem o_seed_vacant_proof {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hsend : ρ.word.sender ≠ (nativeSeedInput code hseed).origin)
    (hS : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed x.position = none := by
  by_contra hne
  rcases o_home_or_cross h with hx | ⟨v, hv, hxv⟩
  · obtain ⟨hat, hcube⟩ := Tile.Construction.Seed.Interior.at_centred_of_blockIndex
      code.tiles.length hx
    obtain ⟨g, -, hg⟩ := seed_strip hsend hcube (by rw [hat]; exact hne)
    exact o_home_far h hx g hg
  · have hcube := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (by have := half_ge code.tiles.length; omega) hv
    have hD : Tile.Construction.Model.ServiceInstallLayout.destination
        (ρ.word.sender, Tile.Construction.Model.ServiceInstallLayout.exitSide
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) ≠
          (nativeSeedInput code hseed).origin := by
      intro he
      apply hS
      rw [hxv, Tile.Construction.Chain.RetentionCommit.blockIndex_at code.tiles.length _ hcube, he]
    obtain ⟨g, hgd, hg⟩ := seed_strip hD hcube (by rw [← hxv]; exact hne)
    have hf := strip_face_eq (half_ge code.tiles.length) hv hg
    rw [hf] at hgd
    exact hsend (destination_left_cancel hgd).symm

end

end Tile.Construction.Passes.Out.OutgoingSiteApart

open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms o_home_far

open Tile.Construction.Passes.Out.OutgoingSiteApart in
#print axioms seed_strip



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.OutgoingSiteApart in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Chain.RetentionCommit (InStrip) in
open Tile.Construction.Passes.Out.RimBlank (InStripW) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hsend : ρ.word.sender ≠ (nativeSeedInput code hseed).origin)
    (hS : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed (nativeSeedInput code hseed).origin),
    (simulator code hcode hseed).seed x.position = none :=
  @Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant_proof
end
