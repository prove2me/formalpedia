-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:56:37.350839+00:00
-- url     : https://prove2.me/submissions/a8b0ca35-b804-46b7-be86-d555ab5e3c78

import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_5c.hex_e1.Thm_Tile_Construction_Passes_Delay_StationRegistration_removed_no_station
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_e6.hex_4f.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdn_no_tilde
import Theorems.hex_ae.hex_de.Thm_Tile_Construction_Passes_Delay_FieldGrammar_internal_eq_dly_lo3
import Theorems.hex_98.hex_6c.Thm_Tile_Construction_Passes_Delay_FieldGrammar_internal_ne_tdm_lo
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_67.hex_3c.Thm_Tile_Construction_Passes_Delay_StructuralNorthSpellingInj_north_preimage
import Theorems.hex_b3.hex_bc.Thm_Tile_Construction_Passes_Delay_GuideSpelling_guide_preimage
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Theorems.hex_50.hex_47.Thm_Tile_Construction_Passes_Delay_FieldGrammar_trv_internal_receiver_source
import Theorems.hex_82.hex_99.Thm_Tile_Construction_Travel_TrvComponentOrient_trv_oriented
import Theorems.hex_3f.hex_31.Thm_Tile_Construction_Travel_TrvComponentOrient_oriented_fs
import Theorems.hex_12.hex_63.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented
import Theorems.hex_91.hex_54.Thm_Tile_Construction_Passes_Tdm_CrossOrient_LftClean_receiving
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_a2.hex_d5.Thm_Tile_Construction_Passes_Tdm_StationRegistration_DelayFields_boundary_ne
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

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

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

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

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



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

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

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

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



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

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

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

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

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

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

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

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- **A surviving v7g family tile is installed in the same family.** -/
theorem mem_installed_family_of_old {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {y : PhysicalTile 3 String}
    (hy : y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock)
    (hd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y) :
    y ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock :=
  (mem_installed_family_iff k y).2
    ⟨y, hy, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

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

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem lft_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock =
      Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock.image
          (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0Four.lftTagged, Tile.Construction.Family.F0TaggedCore.plainTagged,
        Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

theorem sourceStateName_eq (p : Parity) (s : DState) :
    sourceStateName p s = paritySpell p ++ ":k" ++ stateName s := by
  cases p <;> rfl

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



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

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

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

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem tdn_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock =
      Tile.Construction.Family.F0Tdn.componentFamily.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent, Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0.tdnTagged, Tile.Construction.Family.F0TaggedCore.plainTagged, Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end Tile.Construction.Passes.Tdn.ComponentOrient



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

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem delay_name_head (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle q =>
      refine ⟨"I" ++ toString q.val, ?_⟩
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName]
      rw [show "DLY.I" = "DLY." ++ "I" by decide] <;>
        exact String.append_assoc
  | output q f b c =>
      refine ⟨"O" ++ toString q.val ++ (if f then "F" else "") ++
        "p" ++ Tile.Construction.Passes.Delay.Control.bitName b ++
        "s" ++ Tile.Construction.Passes.Delay.Control.bitName c, ?_⟩
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName]
      rw [show "DLY.O" = "DLY." ++ "O" by decide] <;>
        simp only [String.append_assoc]

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem route_fs (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : Shallow l) :
    FrameSafe (spellTM jr ν p l) := by
  cases l with
  | missing => exact (hl : False).elim
  | shear a k =>
      left
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch jr ν p)
        dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
        rw [dif_pos hj]
        exact modeSpell_fs ν _
      · rw [final_launch jr ν p hj]
        exact mode_suffix_fs ν _
  | _ => exact modeSpell_fs ν _

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) :
    (∃ m, l = Tile.Construction.Prefix.WorkingReset.namespaceReset m) ∨
      l = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ l =
          Tile.Construction.Prefix.WorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases Tile.Construction.Prefix.WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases Tile.Construction.Prefix.WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Passes.Delay.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem close_mode (s t : String) : s++"]~"++t=(s++"]")++"~"++t :=
  congrArg (fun a=>a++t) (show s++"]"++"~"=s++("]"++"~") from String.append_assoc).symm

theorem mode_parts (g : Label) (wire : StationWire g) :
    ∃stem mu,Tile.Construction.Passes.Delay.Spelling.spell
        g=stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | north mu port => exact ⟨_,mu,rfl⟩
  | guide mu p state port =>
    cases port with
    | entrance => exact ⟨_,mu,close_mode
        ("c43-r1-guide-in["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
    | edge i => exact ⟨_,mu,close_mode
        ("c43-r1-edge[guide,"++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state++","++toString i.val) _⟩
    | fork => exact ⟨_,mu,close_mode
        ("c43-r1-guide-fork["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
  | _ => cases wire

theorem closed_apart (s : String) (closed :
    Tile.Construction.Labels.SourceLabelGrammar.Closed s) : Away s := by
  intro g wire launch r j
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [query_frame g wire r,eq,
      ←Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mu s closed r j

theorem side_apart (s : String) (side : Fin 4) :
    Away (Tile.Construction.Labels.SourceSpell.side s side) := by
  intro g wire launch r j
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [query_frame g wire r,eq,
      ←Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_side stem mu s r j side

theorem source_query (g : Label) (wire : StationWire g) (e : Direction 3) :
    Tile.Construction.Passes.Delay.FrameExclusion.InternalReceiverQuery e g := by
  cases g with
  | north mu port => exact .north e mu port
  | guide mu p state port => exact .guide e mu p state port
  | _ => cases wire

theorem dly_preimage (a g : Label) (wire : StationWire g) (j r : Fin 4)
    (equal : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a
        j=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) :
    a=g ∧ j=r := by
  have rendered : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j)=
    Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) := equal
  obtain ⟨base,frame⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
        (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g) rendered
  have right : (Tile.Construction.Family.F0DelayTagged.taggedSpell
      g).1=Tile.Construction.Passes.Delay.Spelling.spell g := by
    cases g <;> try cases wire
    all_goals rfl
  rw [right] at base
  have notGate : ∀mu p,a≠.gate mu p := by
    intro mu p eq
    subst a
    have closed : Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Family.F0DelayTagged.gateBase mu p) := by
      unfold Tile.Construction.Family.F0DelayTagged.gateBase
      rw [show (",3]]]" : String)=",3]]"++"]" from rfl,←String.append_assoc]
      exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _
    obtain ⟨stem,nu,eq⟩:=mode_parts g wire
    simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.fst] at base
    rw [eq] at base
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem nu _ closed 0
        0
      (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] using
        congrArg (fun s=>Tile.Construction.Labels.SourceSpell.frame s 0) base.symm)
  have left : (Tile.Construction.Family.F0DelayTagged.taggedSpell
      a).1=Tile.Construction.Passes.Delay.Spelling.spell a := by
    cases a <;> try rfl
    exact False.elim (notGate _ _ rfl)
  rw [left] at base
  have typed : a=g := by
    cases g with
    | north mu port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage a mu port
            base
    | guide mu p state port => exact Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage a
                                mu p state port base
    | _ => cases wire
  subst a
  refine ⟨rfl,?_⟩
  cases g <;> try cases wire
  all_goals simpa only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.snd,zero_add] using
              frame

theorem dly_fibre (g : Label) (wire : StationWire g) (j r : Fin 4)
    (e : Direction 3) (t : PhysicalTile 3 String) :
    t∈(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    j=r ∧ ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    obtain ⟨u,owned,rfl⟩:=(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
        stock
    rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
    obtain ⟨a,native,equal⟩:=Option.map_eq_some_iff.mp face
    obtain ⟨rfl,rfl⟩:=dly_preimage a g wire j r equal
    simp only [Equiv.symm_apply_apply] at native
    exact ⟨rfl,u,Tile.Construction.Family.Family.mem_fibre.mpr ⟨owned,native⟩,rfl⟩
  · rintro ⟨rfl,u,owned,rfl⟩
    obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp owned
    refine Tile.Construction.Family.Family.mem_fibre.mpr
        ⟨(Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j _).mpr ⟨u,stock,rfl⟩,
        ?_⟩
    simp only [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply,face,Option.map_some]

theorem has_tilde (g : Label) (wire : StationWire g) :
    '~'∈(Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [eq]
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem state_has_Y (s : DState) : 'Y'∈(Tile.Construction.Passes.Delay.Control.stateName
    s).toList := by
  obtain ⟨tail,eq⟩:=Tile.Construction.Passes.Tdm.ComponentOrient.delay_name_head s
  rw [eq,String.toList_append]
  exact List.mem_append_left _ (by decide)

theorem source_state_has_Y (p : Parity) (s : DState) :
    'Y'∈(Tile.Construction.Passes.Delay.Control.sourceStateName p s).toList := by
  rw [Tile.Construction.Passes.Delay.FieldGrammar.sourceStateName_eq]
  simp only [String.toList_append,List.mem_append]
  exact Or.inr (state_has_Y s)

theorem transition_has_Y (tr : Transition) :
    'Y'∈(Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr).toList := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
  simp only [String.toList_append,List.mem_append]
  aesop (add safe source_state_has_Y)

theorem has_Y (g : Label) (wire : StationWire g) :
    'Y'∈(Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    all_goals simp only [String.toList_append,List.mem_append]
    all_goals aesop (add safe [source_state_has_Y,transition_has_Y])
  | guide mu p state port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals simp only [String.toList_append,List.mem_append]
    all_goals aesop (add safe state_has_Y)
  | _ => cases wire

theorem noY_nat (n : Nat) : 'Y'∉(toString n).toList := by
  intro h
  have d:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'Y' (by simpa using h)
  contradiction

theorem noTilde_nat (n : Nat) : '~'∉(toString n).toList := by
  intro h
  have d:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '~' (by simpa using h)
  exact (by decide : ('~' : Char).isDigit≠true) d

theorem noY_frame (s : String) (hs : 'Y'∉s.toList) (j : Fin 4) :
    'Y'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noY_nat j.val⟩⟩

theorem noTilde_frame (s : String) (hs : '~'∉s.toList) (j : Fin 4) :
    '~'∉(Tile.Construction.Frames.Frozen.label j s).toList := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noTilde_nat j.val⟩⟩

theorem noY_apart (s : String) (hs : 'Y'∉s.toList) : Away s := by
  intro g wire launch r j equal
  have query : 'Y'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r).toList := by
    rw [query_frame g wire r,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (has_Y g wire)
  apply noY_frame s hs j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,←equal]
  exact query

theorem noTilde_apart (s : String) (hs : '~'∉s.toList) : Away s := by
  intro g wire launch r j equal
  have query : '~'∈(Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r).toList := by
    rw [query_frame g wire r,Tile.Construction.Labels.SourceSpell.frame,
        Tile.Construction.Labels.SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (has_tilde g wire)
  apply noTilde_frame s hs j
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,←equal]
  exact query

theorem lft_source_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : TileAway t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t owned
  have receiving : ∃d,Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft l d := by
    by_cases same : e=d
    · subst e;exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hr⟩:=receiving
  exact noY_apart l (Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y' (Or.inr rfl)
      hr)

theorem tdn_source_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Family.F0Tdn.componentFamily.stock) : TileAway t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t owned
  have receiving : ∃d,Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn l d := by
    by_cases same : e=d
    · subst e;exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hr⟩:=receiving
  exact noTilde_apart l (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde hr)

theorem lft_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Lift.Lft1ComponentOrient.lft_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  exact lft_source_apart u hu _ l hl g wire launch r j
    (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
            equal.symm)

theorem tdn_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Tdn.ComponentOrient.tdn_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  exact tdn_source_apart u hu _ l hl g wire launch r j
    (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
            equal.symm)

theorem head_start (h : String) (member : h∈heads) :
    Tile.Construction.Family.OwnedCore.HeadIn heads h :=
  ⟨h,member,List.prefix_refl _⟩

attribute [local irreducible] Tile.Construction.Family.OwnedCore.HeadIn

theorem north_base_head (tag tail : String)
    (member : "c43-r1-north[north17[base,"++tag∈heads) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.northBase (tag++tail)) := by
  have h : Tile.Construction.Family.OwnedCore.HeadIn heads
      (("c43-r1-north[north17[base,"++tag)++tail++"]]") :=
    ((head_start ("c43-r1-north[north17[base,"++tag) member).append tail).append "]]"
  change Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++(tag++tail)++"]]")
  simpa only [String.append_assoc] using h

theorem named_head (lead : String) (s : DState) (member : lead++"DLY."∈heads) :
    Tile.Construction.Family.OwnedCore.HeadIn heads (lead++stateName s) := by
  obtain ⟨tail,eq⟩:=Tile.Construction.Passes.Tdm.ComponentOrient.delay_name_head s
  have h := (head_start (lead++"DLY.") member).append tail
  rw [eq]
  simpa only [String.append_assoc] using h

theorem north_lo_head (p : Parity) (s : DState) (n : Nat) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p s n)) := by
  cases p with
  | even =>
    have h := ((((named_head "c43-r1-north[north17[base,lo[e,e:k" s
        (by change "c43-r1-north[north17[base,lo[e,e:kDLY."∈heads; exact List.mem_cons_self)).append
        ",").append (toString n)).append "]").append "]]"
    change Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("lo["++"e"++","++("e"++":k"++stateName s)++","++toString
          n++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"lo["++"e"++","++"e"++":k"=
      "c43-r1-north[north17[base,lo[e,e:k" from by decide +kernel]
    exact h
  | odd =>
    have h := ((((named_head "c43-r1-north[north17[base,lo[o,o:k" s
        (by change "c43-r1-north[north17[base,lo[o,o:kDLY."∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_self))).append ",").append (toString n)).append "]").append "]]"
    change Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("lo["++"o"++","++("o"++":k"++stateName s)++","++toString
          n++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"lo["++"o"++","++"o"++":k"=
      "c43-r1-north[north17[base,lo[o,o:k" from by decide +kernel]
    exact h

theorem north_ln_head (p : Parity) (s : DState) (n : Fin 2) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.ln p s n)) := by
  cases p with
  | even =>
    have h := ((((named_head "c43-r1-north[north17[base,ln[e,e:k" s
        (by change "c43-r1-north[north17[base,ln[e,e:kDLY."∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self)))).append ",").append
        (toString n.val)).append "]").append "]]"
    change Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("ln["++"e"++","++("e"++":k"++stateName s)++","++toString
          n.val++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"ln["++"e"++","++"e"++":k"=
      "c43-r1-north[north17[base,ln[e,e:k" from by decide +kernel]
    exact h
  | odd =>
    have h := ((((named_head "c43-r1-north[north17[base,ln[o,o:k" s
        (by change "c43-r1-north[north17[base,ln[o,o:kDLY."∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))).append
        ",").append (toString n.val)).append "]").append "]]"
    change Tile.Construction.Family.OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("ln["++"o"++","++("o"++":k"++stateName s)++","++toString
          n.val++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"ln["++"o"++","++"o"++":k"=
      "c43-r1-north[north17[base,ln[o,o:k" from by decide +kernel]
    exact h

theorem north_flat4 (tag a b c d : String)
    (h : Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.northBase (tag++(a++b++c++d)))) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.northBase (tag++a++b++c++d)) := by
  have eq : tag++(a++b++c++d)=tag++a++b++c++d := by simp only [String.append_assoc]
  exact (congrArg (fun x=>Tile.Construction.Family.OwnedCore.HeadIn heads
      (Tile.Construction.Passes.Delay.NorthSpelling.northBase x)) eq).mp h

theorem north_flat6 (tag a b c d e f : String)
    (h : Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.northBase (tag++(a++b++c++d++e++f)))) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.northBase (tag++a++b++c++d++e++f)) := by
  have eq : tag++(a++b++c++d++e++f)=tag++a++b++c++d++e++f := by simp only [String.append_assoc]
  exact (congrArg (fun x=>Tile.Construction.Family.OwnedCore.HeadIn heads
      (Tile.Construction.Passes.Delay.NorthSpelling.northBase x)) eq).mp h

theorem head_tail2 (a b c : String)
    (h : Tile.Construction.Family.OwnedCore.HeadIn heads (a++(b++c))) :
        Tile.Construction.Family.OwnedCore.HeadIn heads (a++b++c) :=
  (congrArg (Tile.Construction.Family.OwnedCore.HeadIn heads)
      (show a++b++c=a++(b++c) from String.append_assoc)).mpr h

theorem head_tail4 (a b c d e : String)
    (h : Tile.Construction.Family.OwnedCore.HeadIn heads (a++(b++c++d++e))) :
    Tile.Construction.Family.OwnedCore.HeadIn heads (a++b++c++d++e) := by
  have eq : a++(b++c++d++e)=a++b++c++d++e := by simp only [String.append_assoc]
  exact (congrArg (Tile.Construction.Family.OwnedCore.HeadIn heads) eq).mp h

theorem north_head (mu : Mode) (port : NorthPort) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.spell mu port) := by
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  cases port with
  | lo p s n => exact north_lo_head p s n
  | ln p s n => exact north_ln_head p s n
  | bi p s =>
    have h := north_base_head "bi[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++"]") (by change "c43-r1-north[north17[base,bi["∈heads; exact
                                                List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    exact north_flat4 _ _ _ _ _ h
  | cp p s =>
    have h := north_base_head "cp[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++"]") (by change "c43-r1-north[north17[base,cp["∈heads; exact
                                                List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self))))))
    exact north_flat4 _ _ _ _ _ h
  | branch p s b =>
    have h := north_base_head "branch[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++","++Tile.Construction.Passes.Delay.WestSpelling.bitSpell
        b++"]") (by change "c43-r1-north[north17[base,branch["∈heads; exact List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | q p s b =>
    have h := north_base_head "q[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++","++Tile.Construction.Passes.Delay.WestSpelling.bitSpell
        b++"]") (by change "c43-r1-north[north17[base,q["∈heads; exact List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | d p s b =>
    have h := north_base_head "d[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++","++Tile.Construction.Passes.Delay.WestSpelling.bitSpell
        b++"]") (by change "c43-r1-north[north17[base,d["∈heads; exact List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | sa p s b =>
    have h := north_base_head "sa[" (Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        p++","++sourceStateName p s++","++Tile.Construction.Passes.Delay.WestSpelling.bitSpell
        b++"]") (by change "c43-r1-north[north17[base,sa["∈heads; exact List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | store tr e =>
    have h := north_base_head "store[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell e++"]")
        (by change "c43-r1-north[north17[base,store["∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self)))))))))))
    exact north_flat4 _ _ _ _ _ h
  | northPath tr n =>
    have h := north_base_head "np[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++toString n++"]") (by change "c43-r1-north[north17[base,np["∈heads; exact
                                        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | evenJog tr n =>
    have h :=
        north_base_head "even-jog[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++toString n.val++"]") (by change "c43-r1-north[north17[base,even-jog["∈heads; exact
                                            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | evenDrop tr n =>
    have h :=
        north_base_head "even-drop[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++toString n.val++"]") (by change "c43-r1-north[north17[base,even-drop["∈heads; exact
                                            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | oddRepair tr n =>
    have h :=
        north_base_head "odd-repair[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++toString n++"]") (by change "c43-r1-north[north17[base,odd-repair["∈heads; exact
                                        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self)))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | returnPath tr n =>
    have h :=
        north_base_head "return[" (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
        tr++","++toString n++"]") (by change "c43-r1-north[north17[base,return["∈heads; exact
                                        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | bridge tr n out =>
    have member : "c43-r1-north[north17[bridge,"∈heads:=by decide
    have
        h:=((((((head_start _ member).append
        (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr)).append ",").append
      (toString n.val)).append ",").append (if out then "out" else "in")).append "]]"
    exact h

theorem guide_head_common (lead : String) (s : DState) (rest : String)
    (member : lead++"DLY."∈heads) :
    Tile.Construction.Family.OwnedCore.HeadIn heads ((lead++stateName s)++rest) := by
  obtain ⟨tail,eq⟩:=Tile.Construction.Passes.Tdm.ComponentOrient.delay_name_head s
  rw [eq]
  have h : Tile.Construction.Family.OwnedCore.HeadIn heads (((lead++"DLY.")++tail)++rest) :=
    ((head_start (lead++"DLY.") member).append tail).append rest
  simpa only [String.append_assoc] using h

theorem guide_member (p : Parity) (lead even odd : String)
    (he : lead++Tile.Construction.Passes.Delay.WestSpelling.paritySpell .even++","++"DLY."=even)
    (ho : lead++Tile.Construction.Passes.Delay.WestSpelling.paritySpell .odd++","++"DLY."=odd)
    (hme : even∈heads) (hmo : odd∈heads) :
    lead++Tile.Construction.Passes.Delay.WestSpelling.paritySpell p++","++"DLY."∈heads := by
  cases p with
  | even => rw [he]; exact hme
  | odd => rw [ho]; exact hmo

theorem guide_entrance_head (mu : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s .entrance) := by
  have member := guide_member p "c43-r1-guide-in[" "c43-r1-guide-in[e,DLY." "c43-r1-guide-in[o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-guide-in[e,DLY."∈heads; exact
                                                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self)))))))))))))))))) (by change "c43-r1-guide-in[o,DLY."∈heads; exact
                                                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))
  have h :=
      guide_head_common ("c43-r1-guide-in["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
      p++",") s
    ("]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) member
  exact head_tail2 _ _ _ h

theorem guide_edge_head (mu : Mode) (p : Parity) (s : DState) (i : Fin 62) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s (.edge i)) := by
  have member := guide_member p "c43-r1-edge[guide," "c43-r1-edge[guide,e,DLY."
      "c43-r1-edge[guide,o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-edge[guide,e,DLY."∈heads; exact
                                                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))
        (by change "c43-r1-edge[guide,o,DLY."∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))
  have h :=
      guide_head_common
      ("c43-r1-edge[guide,"++Tile.Construction.Passes.Delay.WestSpelling.paritySpell p++",") s
    (","++toString i.val++"]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) member
  exact head_tail4 _ _ _ _ _ h

theorem guide_fork_head (mu : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s .fork) := by
  have member := guide_member p "c43-r1-guide-fork[" "c43-r1-guide-fork[e,DLY."
      "c43-r1-guide-fork[o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-guide-fork[e,DLY."∈heads; exact
                                                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))
        (by change "c43-r1-guide-fork[o,DLY."∈heads; exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self)))))))))))))))))))))))
  have h :=
      guide_head_common
      ("c43-r1-guide-fork["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell p++",") s
    ("]~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) member
  exact head_tail2 _ _ _ h

theorem guide_head (mu : Mode) (p : Parity) (s : DState) (port : GuidePort) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s port) := by
  cases port with
  | entrance => exact guide_entrance_head mu p s
  | edge i => exact guide_edge_head mu p s i
  | fork => exact guide_fork_head mu p s

theorem query_head (g : Label) (wire : StationWire g) (r : Fin 4) :
    Tile.Construction.Family.OwnedCore.HeadIn heads
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by
  rw [query_frame g wire r]
  apply Tile.Construction.Family.OwnedCore.HeadIn.append
  cases g with
  | north mu port => exact north_head mu port
  | guide mu p s port => exact guide_head mu p s port
  | _ => cases wire

theorem seam_sep : ∀p∈Tile.Construction.Family.OwnedFamHeads.seamStems,
    Tile.Construction.Family.OwnedCore.Sep p heads := by decide

theorem grammar_empty {P : List String} {k : Tile.Construction.Labels.Inventory.Fam}
    (grammar : Tile.Construction.Family.OwnedCore.StemGrammar P
        (Tile.Construction.Family.OwnedCore.Inv.family k))
    (sep : ∀p∈P,Tile.Construction.Family.OwnedCore.Sep p heads)
    (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  exact Tile.Construction.Family.OwnedFamHeads.free_installed_of_grammar grammar sep seam_sep t
      stock e _ face
    (query_head g wire r)

theorem catalog_empty_bgate (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.bgate j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j)
                    (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                (by decide +kernel)))) g wire r e

theorem catalog_empty_bgateSide (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ s j, (Tile.Construction.Family.OwnedCore.InstInv.family (.bgateSide s j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro s j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar
                        s j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                         (by decide +kernel)))) g wire r e

theorem catalog_empty_cbp (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ s, (Tile.Construction.Family.OwnedCore.InstInv.family (.cbp s)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro s
  exact grammar_empty (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                                                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                       (by decide +kernel))))
                g wire r e

theorem catalog_empty_cdprime (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.cdprime j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j)
                    (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                (by decide +kernel)))) g wire r e

theorem catalog_empty_drp (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.drp j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
                (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                            (by decide +kernel)))) g wire r e

theorem catalog_empty_fan (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ s, (Tile.Construction.Family.OwnedCore.InstInv.family (.fan s)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro s
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s)
                (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                            (by decide +kernel)))) g wire r e

theorem catalog_empty_fup (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ s, (Tile.Construction.Family.OwnedCore.InstInv.family (.fup s)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro s
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s)
                (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                            (by decide +kernel)))) g wire r e

theorem catalog_empty_leg (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.leg j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j)
                (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                            (by decide +kernel)))) g wire r e

theorem catalog_empty_originGate (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.originGate j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar
                        j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                       (by decide +kernel)))) g wire r e

theorem catalog_empty_originProbeRace (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.originProbeRace j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
      (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                  (by decide +kernel)))) g wire r e

theorem catalog_empty_originRetCd (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.originRetCd j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
      (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
              exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                  (by decide +kernel)))) g wire r e

theorem catalog_empty_originSeal (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.originSeal j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar
                        j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                       (by decide +kernel)))) g wire r e

theorem catalog_empty_q6d (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.q6d j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j)
                (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                        exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                            (by decide +kernel)))) g wire r e

theorem catalog_empty_q6eStitch (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.q6eStitch j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j)
                        (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                    (by decide +kernel)))) g wire r e

theorem catalog_empty_race55 (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.race55 j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j)
                    (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                            exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                (by decide +kernel)))) g wire r e

theorem catalog_empty_ret (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ j, (Tile.Construction.Family.OwnedCore.InstInv.family (.ret j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro j
  exact grammar_empty (Tile.Construction.Family.OwnedFamRet.ret_grammar j) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                                                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                       (by decide +kernel))))
                g wire r e

theorem catalog_empty_retSide (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : ∀ s j, (Tile.Construction.Family.OwnedCore.InstInv.family (.retSide s j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  intro s j
  exact grammar_empty (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j)
                        (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                    (by decide +kernel)))) g wire r e

theorem catalog_empty_seed (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) : (Tile.Construction.Family.OwnedCore.InstInv.family (.seed)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) = ∅ := by
  exact grammar_empty (Tile.Construction.Family.OwnedFamGroupB.seed_grammar) (by (open Tile.Construction.Passes.Delay.StemClash Tile.Construction.Family.OwnedCore in (
                                                                                     exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                                                         (by decide +kernel))))
                g wire r e

theorem catalog_empty (k : Tile.Construction.Labels.Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.OwnedCore.InstInv.family k).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  cases k with
  | bgate j => exact catalog_empty_bgate g wire r e j
  | bgateSide s j => exact catalog_empty_bgateSide g wire r e s j
  | cbp s => exact catalog_empty_cbp g wire r e s
  | cdprime j => exact catalog_empty_cdprime g wire r e j
  | drp j => exact catalog_empty_drp g wire r e j
  | fan s => exact catalog_empty_fan g wire r e s
  | fup s => exact catalog_empty_fup g wire r e s
  | leg j => exact catalog_empty_leg g wire r e j
  | originGate j => exact catalog_empty_originGate g wire r e j
  | originProbeRace j => exact catalog_empty_originProbeRace g wire r e j
  | originRetCd j => exact catalog_empty_originRetCd g wire r e j
  | originSeal j => exact catalog_empty_originSeal g wire r e j
  | q6d j => exact catalog_empty_q6d g wire r e j
  | q6eStitch j => exact catalog_empty_q6eStitch g wire r e j
  | race55 j => exact catalog_empty_race55 g wire r e j
  | ret j => exact catalog_empty_ret g wire r e j
  | retSide s j => exact catalog_empty_retSide g wire r e s j
  | seed => exact catalog_empty_seed g wire r e
  | f j | q6e j | z10b j => cases hk

theorem query_first (g : Label) (wire : StationWire g) :
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[0]?=some 'c' := by
  cases g with
  | north mu port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | guide mu p s port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | _ => cases wire

theorem nonC_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Away s := by
  apply apart_of_char s 0 c _ hs
  exact fun g wire=>⟨'c',Ne.symm hc,query_first g wire⟩

theorem apart_union {F G : Tile.Construction.Family.Family String}
    (hF : F.FaceLabelsIn (fun _ l=>Away l))
    (hG : G.FaceLabelsIn (fun _ l=>Away l)) :
    (F.union G).FaceLabelsIn (fun _ l=>Away l) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem apart_of_stock {F : Tile.Construction.Family.Family String}
    (hF : ∀t∈F.stock,TileAway t) : F.FaceLabelsIn (fun _ l=>Away l) :=
  fun i e l h=>hF _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l h

open Tile.Construction.Prefix.EvenSourceLabels in
theorem q6_closed (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                         exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                             (by decide +kernel))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                              (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))))

theorem z10_seed_apart : Tile.Construction.FrameZero.Seed.family.FaceLabelsIn
    (fun _ l=>Away l) := by
  have leg (l : Tile.Construction.Labels.LegSource.Label) :
      Away (Tile.Construction.Labels.LegSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply apart_namespace _ 'd' (by decide) (by decide) (by decide) <;>
      simp [Tile.Construction.Labels.LegSource.spell,String.toList_append]
  have root : Away Tile.Construction.FrameZero.Seed.privateRootGlue := by
    apply nonC_apart _ 'D' (by decide)
    dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
    apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  apply apart_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e=some l) : Away l := by
    obtain ⟨m,rfl⟩:=Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

theorem z10_drop_apart : Tile.Construction.FrameZero.Drop.family.FaceLabelsIn
    (fun _ l=>Away l) := by
  have prefixed (g : String) : Away (Tile.Construction.Prefix.DropSource.prefixLabel "DRP7" g) := by
    unfold Tile.Construction.Prefix.DropSource.prefixLabel
    split_ifs
    · apply apart_namespace _ 'D' (by decide) (by decide) (by decide)
      simp [String.toList_append]
    · apply nonC_apart _ 'D' (by decide)
      simp [String.toList_append]
  have bridge (g : String) (k : Nat) : Away (Tile.Construction.Prefix.DropSource.bridgeLabel g
      k) := by
    apply nonC_apart _ 'D' (by decide)
    simp [Tile.Construction.Prefix.DropSource.bridgeLabel,String.toList_append]
  have launch : Away (Tile.Construction.Labels.DRPString.oldLaunch false) :=
    closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; simp only
                        [Tile.Construction.Labels.DRPString.oldLaunch,Bool.false_eq_true,
                        ite_false]; (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                        exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                            (by decide +kernel))))
  have port : Away Tile.Construction.Labels.DRPString.portLabel :=
    closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                        [Tile.Construction.Labels.DRPString.portLabel]; (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                (by decide +kernel))))
  have privateLabel (g : String) : Away ("DRP7_Q6SER_PRIVATE:"++g) := by
    apply nonC_apart _ 'D' (by decide)
    simp [String.toList_append]
  apply apart_union
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
      (fun g hg=>hn (hg ▸ prefixed g))
      (fun g k hg=>hn (hg ▸ bridge g k))
      (fun hg=>hn (hg ▸ launch))] at hm
    exact Finset.notMem_empty _ hm
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
      (fun hg=>hn (hg ▸ port))
      (fun g hg=>hn (hg ▸ privateLabel g))] at hm
    exact Finset.notMem_empty _ hm

theorem z10_working_apart (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String) (hl : Tile.Construction.Prefix.WorkingReset.faces r e=some l) :
        Away l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m,rfl⟩ | rfl | rfl
  · exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
      (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                  (by decide +kernel)))))
  · exact closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                              [Tile.Construction.Prefix.WorkingReset.resetEntry]; (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))))
  · exact closed_apart _ (by change Tile.Construction.Prefix.EvenSourceLabels.Closed _; dsimp only
                              [Tile.Construction.Prefix.WorkingReset.returnEntry]; (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                                                       exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))))

theorem z10_return_apart (p : Tile.Construction.Prefix.Return.Port) :
    Away (Tile.Construction.Prefix.Return.spell p) := by
  apply closed_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,Tile.Construction.Prefix.Return.lab]
  all_goals first | (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                        exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                            (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                                      (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                  (by decide +kernel))))

theorem z10_seal_apart (p : Tile.Construction.Prefix.SealLN.Port) :
    Away (Tile.Construction.Prefix.SealLN.spell p) := by
  apply closed_apart
  change Tile.Construction.Prefix.EvenSourceLabels.Closed _
  cases p with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                    (by decide +kernel))) | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                                              (by (open Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels in (
                                                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))))

theorem z10_core_apart : Tile.Construction.FrameZero.Core.coreFamily.FaceLabelsIn
    (fun _ l=>Away l) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (q6_closed m)
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e=some l at h
    rw [←hr] at h
    exact z10_working_apart r e l h
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_return_apart m
  · obtain ⟨r,hr⟩:=Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_seal_apart m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e=some l at h
    have base : ∀f m,(Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f=some m→Away m := by
      intro f m hm
      obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
      exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped a).2
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m,hm,rfl⟩:=Option.map_eq_some_iff.mp h
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
        exact side_apart _ 0
      · exact base e l h
    · exact base e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped m).2

theorem q6e_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp stock
  obtain ⟨u,hu,d,a,ha,equal⟩:=Tile.Construction.Prefix.EvenSourceLabels.family_face j i e _ face
  have rendered : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r=Tile.Construction.Labels.SourceSpell.frame a j := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed u hu d a ha with closed | ⟨b,rfl⟩
  · exact closed_apart a closed g wire launch r j rendered
  · have side : b++"#side0"=Tile.Construction.Labels.SourceSpell.side b (0 : Fin 4) := by
      simp
          [Tile.Construction.Labels.SourceSpell.side,
          Tile.Construction.Labels.SourceSpell.suffix];rfl
    rw [side] at rendered
    exact side_apart b 0 g wire launch r j rendered

theorem z10b_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp hs
  obtain ⟨a,ha,he⟩:=Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e _ hf
  have hAway : Away a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact z10_seed_apart i _ a hi
    · exact z10_drop_apart i _ a hi
    · exact z10_core_apart i _ a hi
  apply hAway g wire launch r j
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he.symm

theorem query_fs (g : Label) (wire : StationWire g) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
        (Tile.Construction.Passes.Delay.Spelling.spell g) := by
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [eq,String.append_assoc]
  apply Tile.Construction.Travel.TrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

theorem trv_empty (j r : Fin 4) (g : Label) (wire : StationWire g)
    (launch : NotLaunch g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,equal⟩:=Option.map_eq_some_iff.mp face
  obtain ⟨i,hi,_⟩:=Tile.Construction.Travel.TrvComponentOrient.trv_oriented u hu
  have equality : Tile.Construction.Frames.Frozen.label j a=Tile.Construction.Frames.Frozen.label r
      (Tile.Construction.Passes.Delay.Spelling.spell g) := by
    rw [query_frame g wire r] at equal
    exact equal
  obtain ⟨_,base⟩:=Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Travel.TrvComponentOrient.oriented_fs hi _ a ha) (query_fs g wire) equality
  rw [base] at ha
  obtain ⟨_,mu,p,s,eq⟩:=Tile.Construction.Passes.Delay.FieldGrammar.trv_internal_receiver_source
    (source_query g wire _) u (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,ha⟩)
  exact launch mu p s eq

theorem away_of_safe (a : String)
    (safe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe a)
    (native : ∀g,StationWire g→NotLaunch g→Tile.Construction.Passes.Delay.Spelling.spell g≠a) :
        Away a := by
  intro g wire launch r j equal
  have eq : Tile.Construction.Frames.Frozen.label r (Tile.Construction.Passes.Delay.Spelling.spell
      g)=Tile.Construction.Frames.Frozen.label j a := by
    rw [query_frame g wire r] at equal
    exact equal
  obtain ⟨_,base⟩:=Tile.Construction.Travel.TrvComponentOrient.frame_eq (query_fs g wire) safe eq
  exact native g wire launch base

theorem tdm_route_label_apart (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (lab : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow lab) :
    Away (Tile.Construction.Passes.Tdm.RouteRef.spellTM j mu p lab) := by
  cases lab with
  | missing => exact False.elim shallow
  | shear base n =>
    apply apart_namespace _ 's' (by decide) (by decide) (by decide)
    dsimp only [Tile.Construction.Passes.Tdm.RouteRef.spellTM,
        Tile.Construction.Family.F0Tdm.shearSpelling]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | launch =>
    apply away_of_safe _ (Tile.Construction.Passes.Tdm.ComponentOrient.route_fs j mu p .launch
        (by trivial))
    intro g wire launch equal
    change Tile.Construction.Passes.Delay.Spelling.spell
        g=Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p at equal
    unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch at equal
    split at equal
    · exact Tile.Construction.Passes.Delay.FieldGrammar.internal_ne_tdm_lo (source_query g wire zm)
        _ _ _ _ equal
    · obtain ⟨nu,q,state,eq⟩:=Tile.Construction.Passes.Delay.FieldGrammar.internal_eq_dly_lo3
        (source_query g wire zm) _ _ _ equal
      exact launch nu q state eq
  | tailEdge i =>
    apply edge_namespace_apart _ 'a' (by decide) (by decide) (by decide) (by decide)
    dsimp only [Tile.Construction.Passes.Tdm.RouteRef.spellTM,
        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
          Tile.Construction.Passes.Tdm.RouteFamily.keyed,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
    rw [String.intercalate_cons_cons]
    try simp only [←String.append_assoc]
    rw [show "c43-r1-"++"edge"++"["++"tail"="c43-r1-edge[tail" from by decide +kernel]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | lowerEdge first i =>
    apply edge_namespace_apart _ 'o' (by decide) (by decide) (by decide) (by decide)
    dsimp only [Tile.Construction.Passes.Tdm.RouteRef.spellTM,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
          Tile.Construction.Passes.Tdm.RouteFamily.keyed,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
    rw [String.intercalate_cons_cons]
    try simp only [←String.append_assoc]
    rw [show "c43-r1-"++"edge"++"["++"lower"="c43-r1-edge[lower" from by decide +kernel]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  | westEdge i | headEdge i =>
    apply edge_namespace_apart _ 'e' (by decide) (by decide) (by decide) (by decide)
    dsimp only [Tile.Construction.Passes.Tdm.RouteRef.spellTM,
        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
      Tile.Construction.Passes.Tdm.RouteFamily.keyed,Tile.Construction.Passes.Tdm.Core.modeSpell]
    all_goals rw [String.intercalate_cons_cons]
    all_goals try simp only [←String.append_assoc]
    all_goals first
      | rw [show "c43-r1-"++"edge"++"["++"west"="c43-r1-edge[west" from by decide +kernel]
      | rw [show "c43-r1-"++"edge"++"["++"head"="c43-r1-edge[head" from by decide +kernel]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | resetStart | tailFork | lowerStart first | westIn | westArrive | upperStart =>
    apply apart_namespace _ 'r' (by decide) (by decide) (by decide)
    dsimp only [Tile.Construction.Passes.Tdm.RouteRef.spellTM,
        Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
      Tile.Construction.Passes.Tdm.RouteFamily.westIn,
          Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
      Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
          Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
      Tile.Construction.Passes.Tdm.RouteFamily.keyed,Tile.Construction.Passes.Tdm.Core.modeSpell]
    all_goals try simp only [←String.append_assoc]
    all_goals first
      | rw [show "c43-r1-"++"reset-tail-fork"="c43-r1-reset-tail-fork" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-lower"="c43-r1-reset-lower" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-west-in"="c43-r1-reset-west-in" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-arrive"="c43-r1-reset-arrive" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-upper"="c43-r1-reset-upper" from by decide +kernel]
      | skip
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide

theorem tdm_source_apart (t : PhysicalTile 3 String)
    (owned : t∈Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) : TileAway t := by
  obtain ⟨input,orient,_⟩:=Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t owned
  intro e l face
  have receiver : ∃d,Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm l d := by
    by_cases h : e=input
    · subst e; exact ⟨input,orient.1 l face⟩
    · exact ⟨e.opposite,orient.2 e l face h⟩
  obtain ⟨d,station | route⟩:=receiver
  · obtain ⟨jm,mu,gamma,canonical,rfl,_⟩:=station
    intro g wire launch r j
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.boundary_ne g jm mu gamma
          canonical r j
  · obtain ⟨jm,mu,p,en,hen,rfl,_⟩:=route
    exact tdm_route_label_apart jm mu p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)
      (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen)

theorem tdm_empty (j r : Fin 4) (g : Label) (wire : StationWire g)
    (launch : NotLaunch g) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  have hfaces : (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun _ s=>∃a,Away a ∧ Tile.Construction.Labels.SourceSpell.frame a j=s) := by
    intro i e s h
    change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
          (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e=some s at h
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
        Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp h
    have hn:=tdm_source_apart (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i)
      (Tile.Construction.Family.Family.gen_mem_stock
          Tile.Construction.Passes.Tdm.PassFamily.componentFamily i)
    refine ⟨a,hn _ a ha,?_⟩
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using he
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hfaces e _
  rintro ⟨a,ha,he⟩
  exact ha g wire launch r j he.symm

theorem fresh_ne_station (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j r : Fin 4)
    (g : Label) (wire : StationWire g) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f
        j≠Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r := by
  have hb : (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f).toList[0]?=some
      '!' := by
    have hbang : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]?=some '!' := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
          List.replicate_succ]
      rfl
    exact Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ 0 '!'
      (Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append _ _ 0 '!' hbang)
  have apart:=nonC_apart (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f) '!'
      (by decide) hb
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  -- No launch restriction is used by this character argument.
  intro eq
  have native : Tile.Construction.Labels.SourceSpell.frame
      (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f) j=
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r := by
    simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using eq
  have qchar:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ r 0 'c'
      (query_first g wire)
  have fchar:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j 0 '!' hb
  rw [←query_frame g wire r,←native,fchar] at qchar
  cases qchar

theorem new_station_empty (g : Label) (wire : StationWire g)
    (r : Fin 4) (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairInternal.newFibre e
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩:=(Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp hs
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hfinal,_,hspell⟩
  · have he:=(dly_preimage _ g wire j r hspell.symm).1
    have hg' : StationWire (.resetStart a.1 a.2.1 (.live
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))) :=
      he.symm ▸ wire
    exact hg'
  · exact fresh_ne_station _ j r g wire hfresh.symm
  · have he:=(dly_preimage l g wire j r hspell.symm).1
    have hl : ¬StationWire l := by
      obtain
          ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
      rw [hkey] at hfinal
      cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
          Option.some.injEq,
        Prod.mk.injEq] at hfinal
      all_goals obtain ⟨_,rfl⟩:=hfinal
      all_goals exact fun h=>h
    exact hl (he.symm ▸ wire)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

theorem station_ne_oldFork (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r j : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p e≠some
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by
  intro h
  rcases Tile.Construction.Passes.Delay.DepositProbeTailBoundary.oldFork_faces j p e _ h with
      h | h | h
  · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.guide_closed p) g
      hg hl r j h
  · exact side_apart _ 0 g hg hl r j h
  · exact closed_apart _ (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.launch_closed p) g
      hg hl r j h

theorem U5_station_eq (g : Label) (hg : StationWire g) (hl : NotLaunch g) (r : Fin 4)
    (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j p _
    exact station_ne_oldFork g hg hl r j p e
  · intro j p _
    unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
    split_ifs
    · intro h
      exact side_apart _ (j+2) g hg hl r 2
        (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.seamLabel_eq] using
                (Option.some.inj h).symm)
    · exact station_ne_oldFork g hg hl r j p e

theorem F_station_fibre (j r : Fin 4) (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e (some
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=
      (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) := by
  unfold Tile.Construction.Family.Family.fibre
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ∪
    (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))) ∪
    (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))) ∪
    (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ∪
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).fibre e
    (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r))=_
  rw [trv_empty j r g hg hl e,lft_empty j r g hg hl e,
    tdm_empty j r g hg hl e,tdn_empty j r g hg hl e]
  simp
  rfl

theorem old_station_fibre (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Labels.Inventory.r5Inventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp ht
    obtain ⟨k,hk⟩:=(Tile.Construction.Family.Inventory.mem_stock
        (I:=Tile.Construction.Labels.Inventory.r5Inventory) (t:=t)).mp hs
    have member : t∈(Tile.Construction.Labels.Inventory.r5Inventory.family k).fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) :=
            Tile.Construction.Family.Family.mem_fibre.mpr ⟨hk,hf⟩
    have notDeleted : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
      intro hd
      obtain ⟨j,p,_,rfl⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp hd
      exact station_ne_oldFork g hg hl r j p _ hf
    have installed := Tile.Construction.Family.ExemptWorld.mem_installed_family_of_old hk notDeleted
    cases k with
    | f j =>
      change t ∈ (Tile.Construction.Family.F0.family j).fibre _ _ at member
      rw [F_station_fibre j r g hg hl] at member
      obtain ⟨rfl,u,hu,he⟩:=(dly_fibre g hg j r e t).mp member
      exact ⟨u,hu,he⟩
    | q6e j =>
      change t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).fibre _ _ at member
      rw [q6e_empty j r g hg hl] at member
      exact False.elim (Finset.notMem_empty t member)
    | z10b j =>
      rw [z10b_empty j r g hg hl] at member
      exact False.elim (Finset.notMem_empty t member)
    | _ =>
      have hm:=Tile.Construction.Family.Family.mem_fibre.mpr ⟨installed,hf⟩
      rw [catalog_empty _ trivial g hg r] at hm
      exact False.elim (Finset.notMem_empty t hm)
  · rintro ⟨u,hu,rfl⟩
    have member := (dly_fibre g hg r r e _).mpr ⟨rfl,u,hu,rfl⟩
    rw [← F_station_fibre r r g hg hl] at member
    obtain ⟨hs,hf⟩:=Tile.Construction.Family.Family.mem_fibre.mp member
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f
        r,hs⟩,hf⟩

/-- Exact whole-U* receiver projection for original nonlaunch station wires.
The physical frame, full native tile, and the actual receiving face survive
the catalogue, fork replacement, old-prefix deletion and repaired-N folds. -/
theorem star_station_fibre_proof (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory) (t:=t)).mp ht
    rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp hs with ⟨hs,_⟩ | hn
    · have old : t∈Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) :=
              Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hs,hf⟩
      rw [U5_station_eq g hg hl r] at old
      exact (old_station_fibre g hg hl r e t).mp old
    · have hn' := (Tile.Construction.Passes.Delay.DepositRepairInternal.mem_newFibre _ _ t).mpr
        ⟨hn,hf⟩
      rw [new_station_empty g hg r] at hn'
      exact False.elim (Finset.notMem_empty t hn')
  · intro native
    have old := (old_station_fibre g hg hl r e t).mpr native
    rw [← U5_station_eq g hg hl r] at old
    obtain ⟨hs,hf⟩:=(Tile.Construction.Family.Inventory.mem_fibre
        (I:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam) (t:=t)).mp old
    have notE : t∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
      intro hE
      exact removed_no_station t hE g hg r _ hf
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨(Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mpr (Or.inl ⟨hs,notE⟩),
        hf⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

open Tile.Construction.Passes.Out.OutgoingPassWriters

end

end Tile.Construction.Passes.Delay.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Tower.History in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String),
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t :=
  @Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre_proof
end
