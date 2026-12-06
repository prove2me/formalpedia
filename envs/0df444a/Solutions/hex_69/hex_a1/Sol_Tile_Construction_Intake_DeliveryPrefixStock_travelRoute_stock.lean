-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixStock.travelRoute_stock
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:20:36.481445+00:00
-- url     : https://prove2.me/submissions/066a5e07-6dff-4523-b7bc-7cdffedaf583

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

end Tile.Construction.Labels.SourceLabelGrammar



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

theorem trv_stock :
    trvFamily.stock =
      Tile.Construction.Travel.TrvStation.stationFamily.stock ∪
        Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  exact Tile.Construction.Family.Family.stock_union _ _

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

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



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

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

theorem guideHead_prefix : ∀ p : Bool, (guideHead p).toList <+: (guideLabel p).toList := by
  decide +kernel

theorem GStem.lit {l : String} (h : GSep l) : GStem l := ⟨l, "", h, by simp⟩

theorem GStem.append {l : String} (h : GStem l) (x : String) : GStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

theorem guideHead_false_toList : (guideHead false).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'e', ',', 'P'] := by decide +kernel

theorem guideHead_true_toList : (guideHead true).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'o', ',', 'P'] := by decide +kernel

theorem gsepB_spec (l : String) (h : gsepB l = true) : GSep l := by
  unfold gsepB at h
  split at h
  · rename_i cs hcs
    rw [← asciiDecode_toList l cs hcs] at h
    simp only [incomparable, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isPrefixOf_iff_prefix, Bool.eq_false_iff, ne_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [guideHead_false_toList]; exact fun hp => h.1.2 (by simpa using hp)
    · rw [guideHead_false_toList]; exact fun hp => h.1.1 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.2 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.1 (by simpa using hp)
  · cases h

theorem GStem.litB {l : String} (h : gsepB l = true) : GStem l := GStem.lit (gsepB_spec l h)

/-- **Stemmed labels are guide-free**, in every pair of frames. -/
theorem GStem.guideFree {l : String} (hl : GStem l) : GuideFree l := by
  obtain ⟨h, rest, hsep, rfl⟩ := hl
  intro s j p heq
  have hlist := congrArg String.toList heq
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.append_assoc]
      at hlist
  have hh : h.toList <+: (guideLabel p).toList ++ (Tile.Construction.Frames.Frozen.suffix
      j).toList :=
    ⟨_, hlist⟩
  have hg : (guideHead p).toList <+: (guideLabel p).toList ++
      (Tile.Construction.Frames.Frozen.suffix j).toList :=
    (guideHead_prefix p).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hh hg with h' | h'
  · cases p
    · exact hsep.1.1 h'
    · exact hsep.2.1 h'
  · cases p
    · exact hsep.1.2 h'
    · exact hsep.2.2 h'

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab

/-- The guide-fork argument of a TRV guide port begins with `TRV.`. -/
theorem trv_stateName_head (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header m => cases m
                · exact ⟨"HD", by decide⟩
                · exact ⟨"HT", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Travel.TrvControl.renderFinalKey k) (by decide)⟩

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
theorem trv_northPort_stem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;> unfold northPortSpell <;> dsimp only <;> ((try simp only [← String.append_assoc]) <;>
      ((repeat (first | unfold northBase | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- Every TRAVEL guide port begins with a literal guide/edge head. The guide-fork head runs
through the parity and the `TRV.` state-name head, so it differs from the RACE55 guide argument
`PROBE6…` at its first character. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : GStem (guidePortSpell p next g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := trv_stateName_head next
    unfold guidePortSpell
    dsimp only
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    GStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold resetStartSpell | (fail "p5gf_unfold: nothing to unfold")))) <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (resetStart p k) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold resetStart | (fail "p5gf_unfold: nothing to unfold")))) <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : GSep ("c43-r1-" ++ family)) :
    GStem (routeLabel k family fields) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold"))))) <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc]))
  repeat (first | exact GStem.lit h | apply GStem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (b : Bool) :
    GStem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    GStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "p5gf_unfold: nothing to unfold")))))) <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (nextLaunch p k) := by
  cases k <;>
    ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold nextLaunch | (first | unfold trvLaunch | (first | unfold delayLaunch | (first | unfold tdmLaunch | (first | unfold tdnLaunch | (first | unfold northPortSpell | (first | unfold northBase | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.spell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.portSpell | (first | unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase | (first | unfold Tile.Construction.Passes.Tdm.North.lo | (first | unfold Tile.Construction.Passes.Tdm.North.localLab | (first | unfold Tile.Construction.Passes.Tdm.North.baseLab | (first | unfold Tile.Construction.Passes.Tdm.North.rawLab | (first | unfold Tile.Construction.Passes.Tdm.Core.modeSpell | (fail "p5gf_unfold: nothing to unfold")))))))))))))))))) <;> (try dsimp only) <;>
        (try simp only [← String.append_assoc])) <;> ((repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append)))

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : GStem g₁) (h₂ : GStem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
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
    (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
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
    (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : GStem a) (hb : GStem b) :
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

theorem trv_threeTile_stem (a b c : String) (ha : GStem a) (hb : GStem b) (hc : GStem c) :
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

/-- **TRAVEL face labels are stemmed.** Every stock tile of the frame-zero TRAVEL family
(stations and the eleven keyed return routes) has only guide-separated stems. -/
theorem trv_stem :
    ∀ t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock, TileStem t := by
  intro t ht
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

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

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

/-- **TRAVEL.** No catalog frame image of a TRAVEL stock tile is a deleted terminal-fork key. -/
theorem trv_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) : ¬ Delete6 (frameTile s t) :=
  frameTile_not_delete6 s t (fun e l h => (FLCTrv.trv_stem t ht e l h).guideFree)

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

theorem isRole_iff {t : RT} (h : isRole t = true) : ∃ r, t = .role r := by
  cases t with
  | role r => exact ⟨r, rfl⟩
  | lu => simp [isRole] at h
  | stand => simp [isRole] at h

theorem pieces_role : (tailPiece.all fun x => isRole x.2) = true ∧
    ((segPiece .first).all fun x => isRole x.2) = true ∧
    ((segPiece .middle).all fun x => isRole x.2) = true ∧
    (headPiece.all fun x => isRole x.2) = true := by
  decide

theorem role_of_piece {l : List (Pt × RT)} (h : (l.all fun x => isRole x.2) = true) (s : Pt) :
    ∀ mv ∈ l.map (toMove s), ∃ r, mv.2 = sourceFaces r := by
  intro mv hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := isRole_iff (List.all_eq_true.mp h x hx)
  exact ⟨r, by simp [toMove, hr, tileOf]⟩

theorem segsM_role : ∀ k, ∀ mv ∈ segsM k, ∃ r, mv.2 = sourceFaces r
  | 0, mv, h => by simp [segsM] at h
  | k + 1, mv, h => by
    rw [segsM, List.mem_append] at h
    rcases h with h | h
    · exact role_of_piece pieces_role.2.2.1 _ mv h
    · exact segsM_role k mv h

theorem bodyM_role (m : ℕ) : ∀ mv ∈ bodyM m, ∃ r, mv.2 = sourceFaces r := by
  intro mv h
  simp only [bodyM, List.mem_append] at h
  rcases h with h | h | h | h
  · exact role_of_piece pieces_role.1 _ mv h
  · exact role_of_piece pieces_role.2.1 _ mv h
  · exact segsM_role m mv h
  · exact role_of_piece pieces_role.2.2.2 _ mv h

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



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

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

theorem serialPiece_relabel (g : RL → String) (xs : List Pt) (producer : Pt) (incoming : RL)
    (edge : ℕ → RL) (finalPort : Option (Direction 3 × RL)) :
    Tile.Construction.Travel.TrvRoute.serialPiece xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) =
      (serialPieceRL xs producer incoming edge finalPort).map (relabelMove g) := by
  simp only [Tile.Construction.Travel.TrvRoute.serialPiece, serialPieceRL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Travel.TrvRoute.serialTile, serialTileRL, relabel]
  split_ifs with h1 h2 h3 <;> try rfl
  all_goals (cases finalPort <;> simp_all <;> split_ifs <;> rfl)

/-- **The source route is the spelled mirror.** -/
theorem routePiece_eqRL (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 =
      (routePieceRL n0).map (relabelMove (spellRL p k)) := by
  have hs : ∀ (xs : List Pt) (pr : Pt) (inc : RL) (ed : ℕ → RL) (d : Direction 3) (l : RL),
      Tile.Construction.Travel.TrvRoute.serialPiece xs pr (spellRL p k inc)
        (spellRL p k ∘ ed) (some (d, spellRL p k l)) =
      (serialPieceRL xs pr inc ed (some (d, l))).map (relabelMove (spellRL p k)) :=
    fun xs pr inc ed d l => serialPiece_relabel (spellRL p k) xs pr inc ed (some (d, l))
  have hw : ∀ x, Tile.Construction.Travel.TrvRoute.westPiece p k x =
      (westPieceRL x).map (relabelMove (spellRL p k)) := by
    intro x
    simp only [Tile.Construction.Travel.TrvRoute.westPiece, westPieceRL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.westTile, westTileRL, relabel]
    split_ifs <;> rfl
  have hseg : ∀ f j, Tile.Construction.Travel.TrvRoute.segmentPiece p k f j =
      (segmentPieceRL f j).map (relabelMove (spellRL p k)) := by
    intro f j
    simp only [Tile.Construction.Travel.TrvRoute.segmentPiece, segmentPieceRL,
      Tile.Construction.Travel.TrvRoute.lowerPiece, lowerPieceRL, List.map_append, hw]
    rw [← hs]
    congr 2
    simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.middleForkTile, middleForkTileRL, relabel]
    split_ifs <;> rfl
  have hfork : Tile.Construction.Travel.TrvRoute.tailForkTile p k =
      relabel (spellRL p k) tailForkTileRL := by
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.tailForkTile, tailForkTileRL, relabel]
    split_ifs <;> rfl
  simp only [Tile.Construction.Travel.TrvRoute.routePiece, routePieceRL, List.map_append,
    List.map_flatMap, hseg, Tile.Construction.Travel.TrvRoute.tailPiece, tailPieceRL,
    Tile.Construction.Travel.TrvRoute.headPiece, headPieceRL, hfork, List.map_cons,
    List.map_nil, relabelMove]
  rw [← hs, ← hs]
  rfl

theorem moveEqB_sound {a b : Position 3 × PhysicalTile 3 RL} (h : moveEqB a b = true) :
    a = b := by
  simp only [moveEqB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · funext e
    simpa using h3 e (mem_dirs e)

theorem movesEqB_sound : ∀ {A B : List (Position 3 × PhysicalTile 3 RL)},
    movesEqB A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [movesEqB, Bool.and_eq_true] at h
    rw [moveEqB_sound h.1, movesEqB_sound h.2]
  | [], _ :: _, h => by simp [movesEqB] at h
  | _ :: _, [], h => by simp [movesEqB] at h

theorem routeRL_0 : movesEqB (routePieceRL 0) (outRouteRL 0) = true := by decide +kernel

theorem routeRL_1 : movesEqB (routePieceRL 1) (outRouteRL 1) = true := by decide +kernel

theorem routeRL_2 : movesEqB (routePieceRL 2) (outRouteRL 2) = true := by decide +kernel

theorem routeRL_3 : movesEqB (routePieceRL 3) (outRouteRL 3) = true := by decide +kernel

theorem routeRL_4 : movesEqB (routePieceRL 4) (outRouteRL 4) = true := by decide +kernel

/-- **The source route mirror is the keyed return** for all five source
lengths. -/
theorem routeRL_eq_out (n0 : Fin 5) : routePieceRL n0 = outRouteRL n0.val := by
  apply movesEqB_sound
  fin_cases n0
  · exact routeRL_0
  · exact routeRL_1
  · exact routeRL_2
  · exact routeRL_3
  · exact routeRL_4

/-- **Every source route is `trvRoute`**: `Tile.Construction.Travel.TrvRoute.routePiece p k n0`
is the keyed return over `n0 + 1` stations, spelled. -/
theorem routePiece_eq_trvRoute (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 = trvRoute p k n0.val := by
  rw [routePiece_eqRL, routeRL_eq_out]
  rfl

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

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem query_namespace (q : Query) :
    (querySpell q).toList[7]? = some 'r' ∨
      (querySpell q).toList[7]? = some 'e' := by
  cases q with
  | reset μ p t =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    repeat (apply char_append)
    decide
  | tail μ p k =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide
  | excursion μ p ph b f z n =>
    apply Or.inr
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem movesIn_append (P : Direction 3 → String → Prop)
    (xs ys : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    MovesIn P (xs ++ ys) ↔ MovesIn P xs ∧ MovesIn P ys := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (List.mem_append_left _ hm),
      fun m hm => h m (List.mem_append_right _ hm)⟩
  · rintro ⟨hx,hy⟩ m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hx m hm
    · exact hy m hm

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Travel.TrvRoute

theorem head_free (s : String) (hs : Head s) : QueryFree s := (head_separated s hs).1

theorem closed_free (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) :
    QueryFree s := by
  intro q r j
  obtain ⟨stem,μ,h⟩ := query_mode q
  unfold framedQuery
  rw [h]
  exact mode_ne_closed stem μ s hs r j

theorem north_free (s : String) (hn : s.toList[7]? = some 'n') : QueryFree s := by
  intro q r j h
  rw [framedQuery,render_eq_frame] at h
  have hs := frame_char s j 7 'n' hn
  rcases query_namespace q with hq | hq
  all_goals
    have hquery := frame_char (querySpell q) r 7 _ hq
    rw [h,hs] at hquery
    contradiction

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

theorem reset_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (resetStart p key) := closed_free _ (append_closed _)

theorem tailFork_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (tailFork p key) := by
  obtain ⟨tail,ht⟩ := key_prefix key
  apply head_free
  cases p <;> dsimp only [tailFork,routeLabel,keyed,
      Tile.Construction.Travel.TrvSpelling.paritySpell]
  all_goals simp only [String.intercalate_singleton,ht]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem nextLaunch_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (nextLaunch p key) := by
  apply north_free
  cases key <;> dsimp only [nextLaunch,trvLaunch,delayLaunch,tdmLaunch,tdnLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,Tile.Construction.Passes.Tdm.North.lo,
        Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem queryPiece_append (xs ys : List (Position 3 × PhysicalTile 3 String)) :
    QueryPiece (xs ++ ys) ↔ QueryPiece xs ∧ QueryPiece ys :=
  movesIn_append (fun _ => QueryFree) xs ys

theorem serial_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryTile (serialTile xs producer incoming edge (some (d,g)) i) := by
  intro e l h
  simp only [serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨_,rfl⟩ := h; exact hedge _)

theorem serialPiece_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryPiece (serialPiece xs producer incoming edge (some (d,g))) := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact serial_free xs producer incoming edge d g i hin hedge hg

theorem tail_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (tailPiece p key x) := by
  dsimp only [tailPiece]
  apply serialPiece_free
  · exact reset_free p key
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · exact tailFork_free p key

theorem lower_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (first : Bool) (x : Int) : QueryPiece (lowerPiece p key first x) := by
  dsimp only [lowerPiece]
  apply serialPiece_free
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem head_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryPiece (headPiece p key) := by
  dsimp only [headPiece]
  apply serialPiece_free
  · ((
        (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
            upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
            String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append))))))))))
  · intro n; ((
                 (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                     upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                     String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))))))))
  · exact nextLaunch_free p key

theorem fork_tiles_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryTile (tailForkTile p key) ∧ QueryTile (middleForkTile p key) := by
  constructor
  all_goals intro e s h
  · simp only [tailForkTile] at h
    split_ifs at h
    · cases h; exact tailFork_free p key
    · cases h; ((
                   (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                       upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                       String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                   ← String.append_assoc, String.reduceAppend]
                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                         (by decide +kernel))) | apply PrefixHead.append))))))))))
    · cases h; ((
                   (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                       upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                       String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                   ← String.append_assoc, String.reduceAppend]
                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                         (by decide +kernel))) | apply PrefixHead.append))))))))))
  · simp only [middleForkTile] at h
    split_ifs at h <;> cases h <;> ((
                                       (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                                           upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                                           String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                    (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                       ← String.append_assoc, String.reduceAppend]
                                                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                         exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                             (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem west_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (westPiece p key x) := by
  intro m hm e s h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  dsimp only [westTile] at h
  split_ifs at h <;> cases h <;> ((
                                     (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
                                         upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
                                         String.intercalate_singleton]; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                     ← String.append_assoc, String.reduceAppend]
                                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                           (by decide +kernel))) | apply PrefixHead.append))))))))))

theorem route_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5) :
    QueryPiece (routePiece p key n) := by
  unfold routePiece
  simp only [queryPiece_append]
  refine ⟨⟨⟨tail_piece_free p key _,?_⟩,?_⟩,head_piece_free p key⟩
  · intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact (fork_tiles_free p key).1
  · intro m hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    have hs : QueryPiece (segmentPiece p key (decide (i+1=n.val+1)) (i+1)) := by
      unfold segmentPiece
      simp only [queryPiece_append]
      refine ⟨⟨lower_piece_free p key _ _,west_piece_free p key _⟩,?_⟩
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      exact (fork_tiles_free p key).2
    exact hs m hm

theorem source_free (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    QueryTile t := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hs
  · obtain ⟨p,s,b,q,hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    intro e l hf
    obtain ⟨a,rfl⟩ := Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q
        t hm e l hf
    exact closed_free _ (append_closed _)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact route_piece_free i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

/-- Complete query exclusion for the actual framed TRAVEL component. -/
theorem trv_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
        (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact source_free u hu _ a ha q r j (by simpa only [frozen_eq_frame] using he.symm)

end Tile.Construction.Passes.Delay.DepositTravelQueries



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`Tile.Construction.Family.ApexSeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock)
    (hnd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Native.KeyParams.frameTile s t)) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  have hb : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : Tile.Construction.Native.KeyParams.frameTile s t ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s,
        hf⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm hnd

theorem frame_trv_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  refine frame_of_plain_tagged_mem s t ?_
      (Tile.Construction.Family.ApexSeamF0GuideFree.trv_frameTile_not_delete6 s t ht)
  rw [Tile.Construction.Family.F0.tagged_stock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
  exact Or.inl
    ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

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

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem trv_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent turn)
  · exact Tile.Construction.Family.InstalledTdn.frame_trv_mem turn t ht
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent turn) i
  · exact fun q j e => Tile.Construction.Passes.Delay.DepositTravelQueries.trv_query_empty turn j q
      e

theorem zip_role {α β : Type} (xs : List α) {n : Nat} (f : Fin n → β)
    (hn : n ≤ xs.length) (i : Fin n) :
    ∃ a ∈ xs.zip (List.ofFn f), a.2 = f i := by
  have hi : i.val < (xs.zip (List.ofFn f)).length := by
      simp only [List.length_zip, List.length_ofFn]; omega
  refine ⟨(xs.zip (List.ofFn f))[i.val],List.getElem_mem hi,?_⟩
  simp only [List.getElem_zip,List.getElem_ofFn]

/-- Two source segments already contain every structural keyed-return role. -/
theorem bodyM_one_covers (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    ∃ m ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1, m.2 =
        Tile.Construction.Family.SelectKeyedRoute.sourceFaces r := by
  have pack (xs : List (Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
      Tile.Construction.Passes.Out.BtermLiftJ.RT)) (off :
      Tile.Construction.Passes.Out.BtermLiftJ.Pt)
      (hi : ∀ a ∈ xs, Tile.Construction.Passes.Out.BtermLiftJ.toMove off a ∈
          Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1)
      (hr : ∃ a ∈ xs, a.2 = Tile.Construction.Passes.Out.BtermLiftJ.RT.role r) :
      ∃ m ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1, m.2 =
          Tile.Construction.Family.SelectKeyedRoute.sourceFaces r := by
    obtain ⟨a,ha,he⟩ := hr
    exact ⟨_,hi a ha,by change Tile.Construction.Passes.Out.BtermLiftJ.tileOf a.2 = _; rw [he]; rfl⟩
  have tail_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.tailPiece,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 2)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_left _ (List.mem_map_of_mem ha)
  have seg_first_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 2)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  have seg_middle_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .middle,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 1)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem ha))))
  have head_in : ∀ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.headPiece,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
          a ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM 1 := by
    intro a ha
    exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem ha)))
  cases r with
  | tailRest i =>
    apply pack _ _ tail_in
    obtain ⟨a,ha,he⟩ := zip_role
      ((Tile.Construction.Passes.Out.BtermLiftJ.walk (0,2,0)
          (List.ofFn Tile.Construction.Family.SelectKeyedRoute.tailStep)).drop 1)
      (fun i : Fin 12 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.tailRest i)) (by decide)
          i
    exact ⟨a,List.mem_append_left _ ha,he⟩
  | tailFork =>
    exact pack _ _ tail_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | lower ph i =>
    have hcover : ∃ a ∈ Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece ph, a.2 =
        Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.lower ph i) :=
      zip_role (Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,4)
          (List.ofFn (Tile.Construction.Family.SelectKeyedRoute.lowerStep ph)))
        (fun i : Fin 47 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.lower ph i))
            (by cases ph <;> decide) i
    obtain ⟨a,ha,he⟩ := hcover
    cases ph with
    | first => exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),he⟩
    | middle => exact pack _ _ seg_middle_in ⟨a,List.mem_append_left _ (List.mem_append_left _ ha),
        he⟩
  | west i =>
    obtain ⟨a,ha,he⟩ := zip_role
      (Tile.Construction.Passes.Out.BtermLiftJ.walk (-2,8,5)
          (List.replicate 29 Tile.Construction.Family.SelectKeyedRoute.xm))
      (fun i : Fin 30 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.west i)) (by decide) i
    exact pack _ _ seg_first_in ⟨a,List.mem_append_left _ (List.mem_append_right _ ha),he⟩
  | middleFork =>
    exact pack _ _ seg_first_in ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  | head i =>
    apply pack _ _ head_in
    exact zip_role (Tile.Construction.Passes.Out.BtermLiftJ.walk (0,8,6)
        (List.ofFn Tile.Construction.Family.SelectKeyedRoute.headStep))
      (fun i : Fin 51 => Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head i)) (by decide) i

theorem trv_role_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.portSpell p key)
        (Tile.Construction.Family.SelectKeyedRoute.sourceFaces r) ∈
      Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  obtain ⟨a,ha,he⟩ := bodyM_one_covers r
  let b := Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Travel.J.spellRL p key) (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      Tile.Construction.Travel.J.portRL a)
  have hb : b ∈ Tile.Construction.Travel.TrvRoute.routePiece p key 1 := by
    rw [Tile.Construction.Travel.J.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p,key,1),i⟩,?_⟩
  have htile := congrArg Prod.snd hi
  change _ = b.2 at htile
  change ((Tile.Construction.Travel.TrvRoute.routePiece p key 1).get i).2 = _
  rw [htile]
  simp only [b,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,Tile.Construction.Travel.J.portSpell,he]

theorem trv_tail_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p key)
        Tile.Construction.Travel.J.tail0RL ∈
      Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  have hh : Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Travel.J.spellRL p key)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          0),Tile.Construction.Travel.J.tail0RL) ∈
      Tile.Construction.Travel.TrvRoute.routePiece p key 0 := by
    rw [Tile.Construction.Travel.J.routePiece_eq_trvRoute]
    exact List.mem_map_of_mem List.mem_cons_self
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p,key,0),i⟩,?_⟩
  change ((Tile.Construction.Travel.TrvRoute.routePiece p key 0).get i).2 = _
  exact congrArg Prod.snd hi

theorem travelRoute_stock_proof (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelRoute w p mode key
        live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply trv_mem_star
  rw [Tile.Construction.Travel.TrvFamily.trv_stock]
  apply Finset.mem_union_right
  rcases List.mem_cons.mp hb with hb | hb
  · subst b
    exact trv_tail_mem p key
  · obtain ⟨c,hc,heq⟩ := List.mem_map.mp hb
    subst b
    obtain ⟨r,hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role _ c hc
    change Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Travel.J.spellRL p key)
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Travel.J.portRL c.2) ∈ _
    rw [Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,hr]
    exact trv_role_mem p key r

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

end

end Tile.Construction.Intake.DeliveryPrefixStock



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId) in
open Tile.Construction.Intake.DeliveryLinks (Move) in
theorem solution :
    ∀ (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4),
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelRoute w p mode key
        live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.DeliveryPrefixStock.travelRoute_stock_proof
end
