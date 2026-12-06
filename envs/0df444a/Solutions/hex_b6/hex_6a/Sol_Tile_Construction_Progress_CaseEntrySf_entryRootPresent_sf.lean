-- Prove2me | solution 1 for Tile.Construction.Progress.CaseEntrySf.entryRootPresent_sf
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:14:18.718039+00:00
-- url     : https://prove2.me/submissions/b079f2e6-c8cb-4069-ac10-16d2bcc3f541

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_99.hex_d4.Thm_Tile_Construction_Return_Take_noPostSelectBeforeDecode_of_encoded
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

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
  {history : SourceHistory code hcode hseed finish}

/-- **The chosen raw parent is present in the finite past of the child.** -/
theorem past_parent_present (raw : RawSkeleton history) (child : history.NonseedOccurrence)
    (past : history.FinitePast child) :
    past.state.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hbound := (raw.parent child).atom.bound
  have hearlier := (raw.parent child).atom.earlier
  generalize (raw.parent child).atom.ref = ref at hbound hearlier
  generalize (raw.parent child).atom.position = position at hbound ⊢
  generalize (raw.parent child).atom.tile = tile at hbound ⊢
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank child at hearlier
    cases history with
    | finite placements run =>
      change Fin placements.length at child
      change placements[n]?.map (fun pl => (pl.position, pl.tile)) = some (position, tile)
        at hbound
      change n < child.val at hearlier
      obtain ⟨pl, hpl, hpt⟩ := Option.map_eq_some_iff.mp hbound
      have h' : (placements.take child.val)[n]? = some pl := by
        rw [List.getElem?_take_of_lt hearlier]; exact hpl
      have hmem : pl ∈ placements.take child.val := List.mem_of_getElem? h'
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      simp only [Prod.mk.injEq] at hpt
      rw [← hpt.1, ← hpt.2]
      exact this
    | omega source trace finish_eq =>
      change Nat at child
      change some ((trace.placement n).position, (trace.placement n).tile) = some (position, tile)
        at hbound
      change n < child at hearlier
      simp only [Option.some.injEq, Prod.mk.injEq] at hbound
      have hmem : trace.placement n ∈ trace.prefixPlacements child := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨n, hearlier⟩, rfl⟩
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      rw [← hbound.1, ← hbound.2]
      exact this

variable (htemp : code.temperature = 1)

include htemp

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

end Tile.Construction.Passes.Cbp.StationLinks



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

/-- **Every earlier slot of the same column is an ancestor station.** -/
theorem station_slot_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases hstep with ⟨hslot, hcol⟩ | ⟨hslot, -, -⟩
        · obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          exact ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf⟩
        · omega

/-- **Every earlier column has an ancestor station at its last slot.** -/
theorem station_column_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0⟩ :=
    station_slot_ancestor ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases hstep with ⟨hslot, -⟩ | ⟨-, hcol, hlast⟩
        · omega
        · by_cases hcb : c = before.column.val
          · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
              hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0⟩
          · rw [← hn] at ih
            obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf'⟩ :=
              ih _ (by omega) parent rfl before oldChoice hps c (by omega)
            exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
              hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
              hf'.trans (hf.trans hf0)⟩

end

end Tile.Construction.Invariant.SourceAncestry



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

theorem ownRetCd_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : OwnRetCd c s) : OwnClaim c s := by
  obtain ⟨r,hr,rfl⟩ := hP
  cases r with
  | claim => rfl
  | q6 => exact (hr.elim id id).elim
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem ownRetCd_edge (c : ReceiverContext code) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : OwnRetCd c t) : OwnClaim c t ∨ OwnRetCd c s := by
  obtain ⟨r,hr,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    cases edge with
    | claim i tip => exact Or.inl rfl
    | claimRet i first => exact Or.inr ⟨.claim,Or.inr trivial,rfl⟩
    | ret i j next => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | retCd i j last first => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | cd i j next => exact Or.inr ⟨.cd i,Or.inl trivial,rfl⟩
    | q6 => exact (hr.elim id id).elim
    | q6Column => exact (hr.elim id id).elim
    | q6Chain => exact (hr.elim id id).elim
    | chain => exact (hr.elim id id).elim
    | chainProbe => exact (hr.elim id id).elim
    | probe => exact (hr.elim id id).elim
    | probeReset => exact (hr.elim id id).elim
    | reset => exact (hr.elim id id).elim
    | resetProbe => exact (hr.elim id id).elim
    | probeApex => exact (hr.elim id id).elim
    | apex => exact (hr.elim id id).elim
  | outgoingReceiver before context column index =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    exact (hr.elim id id).elim
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

/-- RET/CD/claim material of a context has an actual claim of that same context. -/
theorem retCd_own_claim {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : IsRetCd r ∨ IsClaim r) :
    ∃ q : history.NonseedOccurrence, (ancestry.registration q).source = .receiver c .claim := by
  obtain ⟨q,-,hq⟩ := exists_ancestor (ownRetCd_init c) (ownRetCd_edge c) ancestry o ⟨r,hr,hreg⟩
  exact ⟨q,hq⟩

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

/-- **One claim per receiver** in a finite actual history. -/
theorem claim_context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {q₁ q₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source = .receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source = .receiver c₂ .claim)
    (hr : c₁.receiver = c₂.receiver) : c₁ = c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁ = q₂ := finite_occurrence_eq_of_position
    (p₁.symm.trans ((centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  simp only [AuthSource.receiver.injEq] at h₂
  exact h₂.1

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Progress.PreEntryDeep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.PreEntryDeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Seed.Interior

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- Slot 0 of every even select shape is the launch site `(-1,1,1)`. -/
theorem even_slot_zero (d : Fin 4) (b bp : Bool)
    (h : 0 < ((Tile.Construction.Family.Select.evenData d).slots b bp).length) :
    (((Tile.Construction.Family.Select.evenData d).slots b bp)[0]'h).1 =
        Tile.Checker.TreeStock.pos (-1) 1 1 := by
  fin_cases d <;> cases b <;> cases bp <;> rfl

/-- The LU station (even, column 0, slot 0) sits at local `(-1,1,1)`. -/
theorem lu_localPosition (lu : SelectStationRole) (hodd : lu.odd = false)
    (hcol : lu.column.val = 0) (hslot : lu.slot.val = 0) :
    lu.localPosition = Tile.Checker.TreeStock.pos (-1) 1 1 := by
  obtain ⟨word, side, odd, column, trace, ⟨sv, hsv⟩, frame, frame_eq⟩ := lu
  simp only at hodd hcol hslot
  subst hodd hslot
  unfold SelectStationRole.localPosition SelectStationRole.station
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  simp only [hcol, Nat.sub_zero]
  have hcbp : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := by
    simp [Tile.Construction.Passes.Out.OutgoingSource.cbpData]
  have key : ∀ (D : Tile.Construction.Select.Select.Data), D =
      Tile.Construction.Family.Select.evenData side →
      ∀ (h : 0 < (D.slots trace.row.b trace.row.bp).length),
        ((D.slots trace.row.b trace.row.bp)[0]'h).1 = Tile.Checker.TreeStock.pos (-1) 1 1 := by
    rintro D rfl h
    exact even_slot_zero side _ _ h
  rw [key _ hcbp hsv]
  simp [Position.translate]

/-- The frame turn `2 + s` agrees with the RET frame rotation on `(-1,1,1)`. -/
theorem turn_rotP (s : Fin 4) :
    QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + s).val)
        (Tile.Checker.TreeStock.pos (-1) 1 1) =
      rotP 2 s (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  fin_cases s <;> funext i <;> fin_cases i <;> rfl

/-- The LU site is the C′/D′ frame point `(-1,1,1)`. -/
theorem lu_position (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  obtain ⟨-, -, hodd, hframe, hcol, hslot⟩ := h
  unfold SelectStationRole.position
  rw [hframe, lu_localPosition lu hodd hcol hslot]
  unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
    ReceiverContext.cdPlace
  simp only
  rw [turn_rotP]
  unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
  simp only [Position.translate, add_zero, rotP_add]
  abel

end Ret

end

end Tile.Construction.Progress.PreEntryDeep



end

-- source: Tile.Construction.Progress.CaseEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

open Tile.Construction.Progress.CaseClaimNoEntry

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

/-- **An actual SELECT station of `y` is a SELECT role of the claimed context
of `y`.** It descends from a CD occurrence of a context whose own claim is, by
one claim per receiver, the claim of `c`. -/
theorem station_anchored {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {child o : (SourceHistory.finite placements run).NonseedOccurrence} {c : ReceiverContext code}
    (hreg : (ancestry.registration child).source = .receiver c .claim)
    {sr : SelectStationRole} {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hs : (ancestry.registration o).source = .selectStation sr choice)
    (ho : sr.word.sender = c.receiver) : ScriptRole hcode hseed c sr := by
  obtain ⟨src,context,index,-,hsrc,hw,hside,hodd,hframe⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor ancestry o sr choice hs
  obtain ⟨q,hq⟩ := retCd_own_claim ancestry hsrc (Or.inl trivial)
  have hrecv : context.receiver = c.receiver := by
    rw [← ho,hw]
    rfl
  have hcc := claim_context_unique ancestry hq hreg hrecv
  subst hcc
  exact ⟨hw,hside,hodd,hframe⟩

end

end Tile.Construction.Progress.CaseEntry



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

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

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

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`CdInputEncoded`** (consumer 2). -/
theorem cdInputEncoded (F : ChainFacts code hcode hseed) :
    Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed := by
  intro st placements run raw ancestry _materials src context index hsrc
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, -, p, s, -, hEnc, -⟩ := hinv
  exact ⟨p, s, hEnc⟩

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Select.EntryRoot
section

set_option autoImplicit false

namespace Tile.Construction.Select.EntryRoot

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseClaimNoEntry

open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The empty input prefix fixes SELECT's source control to its start state. -/
theorem entry_source (role : SelectStationRole) (hcol : role.column.val = 0) :
    role.trace.row.s = 3 := by
  have hp : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd)
      3 [] role.trace.writtenPrefix role.trace.state := by
    simpa only [hcol, List.take_zero] using role.trace.path
  have key : ∀ {D : Tile.Construction.Select.Select.Data} {s t : Nat} {out : List Bool},
      Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t → t = s := by
    intro D s t out hp
    cases hp
    rfl
  have hs : role.trace.state = 3 := key hp
  exact role.trace.source_eq.trans hs

/-- Every even column-zero, slot-zero station has the same side's `LU(3)` tile. -/
theorem entry_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hcol : role.column.val = 0) (hslot : role.slot.val = 0) :
    role.tile =
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        role.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
          (false,l))
        ((Tile.Construction.Family.Select.evenData role.side).luTile 3)) := by
  let D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd
  have hD : D = Tile.Construction.Family.Select.evenData role.side := by
    dsimp only [D]; rw [hodd]; rfl
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf _
  have hz : 0 < (D.slots role.trace.row.b role.trace.row.bp).length := by
    have := role.slot.isLt
    simpa only [hslot] using this
  have hhead := hW.head role.trace.row.b role.trace.row.bp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz] at hhead
  have hsource : role.station.sourceSlot =
      (Tile.Construction.Select.Select.pos (-1) 1 1, D.luKind,
          Tile.Construction.Select.Select.Mode.plain) := by
    simpa only
        [SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
      hslot] using Option.some.inj hhead
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
  change Tile.Construction.Frames.Frozen.tile _ (GlueLift.liftTile _
      (D.tile role.station.sourceSlot.2.1
    role.trace.row)) = _
  rw [hsource, hW.tile_lu, entry_source role hcol, hD]
  simp only [SelectStationRole.station, hodd]

/-- All anchored entry roles agree on both position and full tile. -/
theorem entry_move_eq (context : ReceiverContext code) (a b : SelectStationRole)
    (ha : IsEntryRole hcode hseed context a) (hb : IsEntryRole hcode hseed context b) :
    a.position = b.position ∧ a.tile = b.tile := by
  refine ⟨?_, ?_⟩
  · rw [Tile.Construction.Progress.PreEntryDeep.lu_position context a ha,
      Tile.Construction.Progress.PreEntryDeep.lu_position context b hb]
  · rw [entry_tile a ha.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2,
      entry_tile b hb.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2, ha.2.1, hb.2.1]

/-- Actual SELECT material supplies an actual native entry station. -/
theorem entry_actual : Setting4 code hcode hseed fun _ placements run raw ancestry c =>
    ∃ (o : (SourceHistory.finite placements run).NonseedOccurrence)
      (role : SelectStationRole)
          (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation role choice ∧
        IsEntryRole hcode hseed c role := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
  obtain ⟨o, hos | hor⟩ := hsel
  · obtain ⟨role, choice, hreg, howner⟩ := hos
    have hs := station_anchored ancestry hclaim hreg howner
    obtain ⟨a, r, ch, hreg', hcol, hrole⟩ :
        ∃ (a : (SourceHistory.finite placements run).NonseedOccurrence)
          (r : SelectStationRole)
              (ch : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
          (ancestry.registration a).source = .selectStation r ch ∧
            r.column.val = 0 ∧ ScriptRole hcode hseed c r := by
      by_cases hc : role.column.val = 0
      · exact ⟨o, role, choice, hreg, hc, hs⟩
      · obtain ⟨a,r,ch,-,hr,hcol,-,hw,hside,hodd,hframe⟩ :=
          Tile.Construction.Invariant.SourceAncestry.station_column_ancestor ancestry o role choice
              hreg 0 (by omega)
        exact ⟨a,r,ch,hr,hcol,hw.trans hs.1,hside.trans hs.2.1,
          hodd.trans hs.2.2.1,hframe.trans hs.2.2.2⟩
    obtain ⟨a0,r0,ch0,-,hr0,hcol0,hslot0,hw0,hs0,ho0,hf0⟩ :=
      Tile.Construction.Invariant.SourceAncestry.station_slot_ancestor ancestry a r ch hreg' 0
          (Nat.zero_le _)
    exact ⟨a0,r0,ch0,hr0,hw0.trans hrole.1,hs0.trans hrole.2.1,
      ho0.trans hrole.2.2.1,hf0.trans hrole.2.2.2,hcol0.trans hcol,hslot0⟩
  · obtain ⟨role,choice,hreg,howner⟩ := hor
    have hdec := Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
      st placements run raw ancestry materials o role choice hreg
    rw [howner] at hdec
    exact (hdec hund).elim

/-- The raw positive parent of an actual entry remains present in the final state. -/
theorem entry_parent_present : Setting4 code hcode hseed fun st _ _ _ _ c =>
    ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu →
      ∃ (e : Direction 3) (nb : TileType 3 (GluePort String)),
        (simulator code hcode hseed).temperature ≤
          bondStrength (simulator code hcode hseed).glue.interactionLaw lu.tile nb e ∧
        st.1 (Position.translate e.step lu.position) = some nb := by
  intro st placements run raw ancestry materials child c hclaim hsel hund lu hlu
  obtain ⟨o,role,choice,hreg,hrole⟩ :=
    entry_actual st placements run raw ancestry materials child c hclaim hsel hund
  have hm := entry_move_eq c lu role hlu hrole
  have heq := (ancestry.registration o).node_eq
  rw [hreg] at heq
  change (role.position, role.tile) = (_, _) at heq
  have hp : lu.position = ((SourceHistory.finite placements run).placement o).position :=
    hm.1.trans (congrArg Prod.fst heq)
  have ht : lu.tile = ((SourceHistory.finite placements run).placement o).tile :=
    hm.2.trans (congrArg Prod.snd heq)
  obtain ⟨past⟩ := (SourceHistory.finite placements run).finitePast_nonempty o
  refine ⟨(raw.parent o).direction, (raw.parent o).atom.tile, ?_, ?_⟩
  · rw [Tile.Construction.Platform.Construction.simulator_temperature, ht]
    exact (raw.parent o).positive
  · rw [hp, (raw.parent o).adjacent]
    exact past_sub o past _ _ (past_parent_present raw o past)

/-- A script whose first role is a native entry has its root parent in the actual state. -/
theorem entryRootPresent (S : ReceiverContext code → List SelectStationRole)
    (hfirst : ∀ c (i : Fin (S c).length), i.val = 0 →
      IsEntryRole hcode hseed c ((S c).get i)) :
    EntryRootPresent code hcode hseed S := by
  intro st placements run raw ancestry materials child c hclaim hsel hund i hi
  have hlen : (entryScript (S c)).length = (S c).length := by simp [entryScript]
  let j : Fin (S c).length := ⟨i.val, by rw [← hlen]; exact i.isLt⟩
  have hget : (entryScript (S c)).get i =
      (((S c).get j).position, ((S c).get j).tile) := by
    change ((S c).map (fun r => (r.position,r.tile)))[i.val] = _
    rw [List.getElem_map]
    rfl
  obtain ⟨e,nb,hbond,hpres⟩ :=
    entry_parent_present st placements run raw ancestry materials child c hclaim hsel hund
      ((S c).get j) (hfirst c j hi)
  refine ⟨e,nb,?_,Or.inr ?_⟩
  · simpa only [hget] using hbond
  · simpa only [hget] using hpres

end

end Tile.Construction.Select.EntryRoot



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem rolesThroughTake_scriptRole {c : ReceiverContext code}
    (P : SfPlan (hcode := hcode) (hseed := hseed) c) :
    ∀ r ∈ rolesThroughTake P.take, ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, prefixStation] using P.take_role
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, currentStation] using P.take_role

/-- Every station selected by `S_f` belongs to the context's native even SELECT. -/
theorem S_f_scriptRole (c : ReceiverContext code) (r : SelectStationRole)
    (hr : r ∈ S_f (hcode := hcode) (hseed := hseed) c) :
    ScriptRole hcode hseed c r := by
  classical
  by_cases hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c)
  · simp only [S_f, dif_pos hp] at hr
    exact rolesThroughTake_scriptRole (Classical.choice hp) r hr
  · simp only [S_f, dif_neg hp, List.not_mem_nil] at hr

/-- A positive finite range starts at zero. -/
theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (j : Fin n) (rest : List (Fin n)), List.finRange n = j :: rest ∧ j.val = 0 := by
  cases n with
  | zero => omega
  | succ n => exact ⟨0, (List.finRange n).map Fin.succ, List.finRange_succ, rfl⟩

/-- The prospective role list begins with column zero, slot zero. -/
theorem rolesThroughTake_first (take : SelectStationRole) (hcol : 0 < take.column.val) :
    ∃ (r : SelectStationRole) (rest : List SelectStationRole),
      rolesThroughTake take = r :: rest ∧ r.column.val = 0 ∧ r.slot.val = 0 := by
  obtain ⟨j,js,hjs,hj⟩ := finRange_first hcol
  let tr := prefixColumn take j.val j.isLt
  have hn : 0 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length := by
    obtain ⟨y,hy,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good take.side take.odd).head
      tr.row.b tr.row.bp
    by_contra h
    have he : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
        tr.row.b tr.row.bp = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he] at hy
    simp only [List.head?_nil, reduceCtorEq] at hy
  obtain ⟨i,is,his,hi⟩ := finRange_first hn
  refine ⟨prefixStation take j.val j.isLt i,
    is.map (prefixStation take j.val j.isLt) ++
      (js.flatMap (priorColumnRoles take) ++ currentColumnRoles take), ?_, hj, hi⟩
  simp only [rolesThroughTake, hjs, List.flatMap_cons, priorColumnRoles, tr, his,
    List.map_cons, List.cons_append, List.append_assoc]

/-- The first entry of `S_f` is the native SELECT launch role. -/
theorem S_f_firstRole (c : ReceiverContext code)
    (i : Fin (S_f (hcode := hcode) (hseed := hseed) c).length) (hi : i.val = 0) :
    Tile.Construction.Progress.CaseClaimNoEntry.IsEntryRole hcode hseed c
      ((S_f (hcode := hcode) (hseed := hseed) c).get i) := by
  classical
  by_cases hp : Nonempty (SfPlan (hcode := hcode) (hseed := hseed) c)
  · let P := Classical.choice hp
    have hc : 0 < P.take.column.val := by
      rw [P.take_column]
      unfold Tile.Construction.Select.Sites.siteBit
      omega
    obtain ⟨r,rest,hrs,hrcol,hrslot⟩ := rolesThroughTake_first P.take hc
    have hlist : S_f (hcode := hcode) (hseed := hseed) c = r :: rest := by
      simpa only [S_f, dif_pos hp] using hrs
    have he : (S_f (hcode := hcode) (hseed := hseed) c).get i = r := by
      simp only [List.get_eq_getElem, hi, hlist, List.getElem_cons_zero]
    have hr := S_f_scriptRole c r (by rw [hlist]; exact List.mem_cons_self)
    rw [he]
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,hrcol,hrslot⟩
  · have hz : (S_f (hcode := hcode) (hseed := hseed) c).length = 0 := by
      simp only [S_f, dif_neg hp, List.length_nil]
    have := i.isLt
    omega

/-- The actual entry ancestor supplies the first prescribed station's parent. -/
theorem entryRootPresent_sf_proof : EntryRootPresent code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) :=
  Tile.Construction.Select.EntryRoot.entryRootPresent _ S_f_firstRole

end

end Tile.Construction.Progress.CaseEntrySf



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Progress in
open Tile.Construction.Progress.CaseEntrySf in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Encoding.SideEncoder in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Progress.CaseEntry in
open Tile.Construction.Progress.CaseHeadNoClaim in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1},
    EntryRootPresent code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) :=
  @Tile.Construction.Progress.CaseEntrySf.entryRootPresent_sf_proof
end
