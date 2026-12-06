-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:51:47.504494+00:00
-- url     : https://prove2.me/submissions/2982c6fe-4856-4403-b516-fdfe74f176e7

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Tdn.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

theorem guideFamily_stock :
    guideFamily.stock = Finset.univ.biUnion fun q : Params =>
      Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.stock.image
        (GlueLift.liftTile (guideRelabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)
    Tile.Construction.Passes.Tdm.GuideFamily.baseFamily

end Tile.Construction.Passes.Tdn.GuideFork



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

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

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

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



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

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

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

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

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

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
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
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem spellG_comp_tag (j : Pass) (p b : Bool) : spellG ∘ tag j p b = spellN j p b :=
  funext (spellG_tag j p b)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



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

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys mem_stockG_ctx)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

theorem entsN_okN : ∀ p b : Bool,
    ((entsN p b).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okN l | none => true)) = true := by
  intro p b
  cases p <;> cases b <;> decide +kernel

theorem tagN_canon (j : Pass) (p b : Bool) (l : LL) (hl : okN l = true) :
    CanonN (tag j p b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, CanonN, okN, isCur, privBase]

theorem stockN_canon {t : PhysicalTile 3 GLab} (ht : t ∈ stockG) {d : Direction 3} {a : GLab}
    (ha : t d = some a) : CanonN a = true := by
  unfold stockG at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp h
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    simp only [relabel] at ha
    cases hl : en.t d with
    | none => rw [hl] at ha; cases ha
    | some l =>
        rw [hl] at ha
        cases ha
        have h1 := List.all_eq_true.mp (entsN_okN p b) en hen
        have h2 := List.all_eq_true.mp h1 d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        rw [hl] at h2
        exact tagN_canon j p b l h2
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp h
    simp only [t0Tile] at ha
    split_ifs at ha
    · cases ha; rfl

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN dirG_tag_nonpriv mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map spellG_comp_tag)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem strTile_eq (j : Pass) (p b : Bool) (en : Ent) :
    strTile j p b en = relabel spellG (relabel (tag j p b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesN p b).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in j p b (allShapesN p b) n hn).2]
        exact he'
      · rw [dirG_tag_nonpriv _ _ _ _ hp]
        exact he'

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

/-- **Every TDN station entry tile is oriented on its receiving face.** -/
theorem station_oriented (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    OrientedBy RecvN (strTile j p b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesN p b).ent en hen).1
    have hγ' : γ = tag j p b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact ⟨_, face_canon j p b en hen en.ind _ (by simp only [relabel, hin, Option.map_some]),
      rfl, (recv_in j p b (allShapesN p b) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out j p b en hen e γ hγ he
    refine ⟨γ, face_canon j p b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem stationN_ent (j : Pass) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellN j p b) m.2 = strTile j p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

theorem ordered_sub (p b : Bool) (m : MoveL) (hm : m ∈ orderedStationN p b) : m ∈ stationN p b := by
  unfold stationN
  exact List.mem_append_left _ (List.mem_append_left _ hm)

theorem moved_mem (p b : Bool) (m : MoveL) (hm : m ∈ nativeStationN p b) :
    outerBaseMoveN p b m ∈ orderedStationN p b := by
  unfold orderedStationN
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  split_ifs <;> simp

theorem north_at (p b : Bool) : ∃ m ∈ nativeStationN p b, m.1 = northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem return_at (p b : Bool) :
    ∃ m ∈ nativeStationN p b, m.1 = returnAfter p ∧ m.1 ≠ northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem bridge_mem (p b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    ∃ m ∈ stationN p b, m.2 = bridgeTileN p b c k := by
  cases c with
  | north =>
    obtain ⟨m, hm, hpos⟩ := north_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
        bridgeTileN p b .north k),
      ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | returning =>
    obtain ⟨m, hm, hpos, hne⟩ := return_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
      bridgeTileN p b .returning k), ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_neg hne, if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

theorem base_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.stationBaseFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨⟨⟨j, p⟩, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm := List.getElem_mem i.isLt
  change _ ∈ (Tile.Construction.Passes.Tdn.Station.nativeStation j p b).map
    (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b) at hm
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Tdn.StructJ.nativeStation_eq] at hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
  rw [Tile.Construction.Passes.Tdn.StructJ.outerBaseMove_relabel] at he
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p b _ (ordered_sub p b _ (moved_mem p b m0 hm0))
  refine ⟨j, p, b, en, hen, ?_⟩
  change ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b)[i.val]'i.isLt).2 = _
  rw [← hen', ← he]
  rfl

theorem bridge_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨⟨⟨j, p⟩, b⟩, c, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨m, hm, hmt⟩ := bridge_mem p b c k
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p b m hm
  refine ⟨j, p, b, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdn.Station.bridgeTile j p b c k = _
  rw [← hen', hmt, Tile.Construction.Passes.Tdn.StructJ.bridgeTile_relabel]

theorem guide_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  rw [Tile.Construction.Passes.Tdn.GuideFork.guideFamily_stock] at ht
  obtain ⟨⟨j, p⟩, -, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  have hg : (Tile.Construction.Passes.Tdm.North.point
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
      GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (j, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i)) ∈
            Tile.Construction.Passes.Tdn.StructJ.srcGuide j p :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  rw [Tile.Construction.Passes.Tdn.StructJ.guide_eq j p false] at hg
  obtain ⟨m0, hm0, he⟩ := List.mem_map.mp hg
  have hm0' : m0 ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_left _ (List.mem_append_right _ hm0)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p false m0 hm0'
  refine ⟨j, p, false, en, hen, ?_⟩
  rw [← hen']
  exact (congrArg Prod.snd he).symm

theorem fork_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  obtain ⟨⟨j, p⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm : ((pos 31 1 0 : Position 3), forkTileL) ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j p false _ hm
  refine ⟨j, p, false, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = _
  rw [← hen', Tile.Construction.Passes.Tdn.StructJ.fork_eq j p false]

/-- **Every TDN station, guide and fork tile is a station entry tile.** -/
theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    ∃ j p b en, en ∈ entsN p b ∧ t = strTile j p b en := by
  rcases ht with ht | ht | ht
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact base_cases t ht
    · exact bridge_cases t ht
  · exact guide_cases t ht
  · exact fork_cases t ht

end Tile.Construction.Passes.Tdn.StationOrient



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

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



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

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem spellN_endsBr (j : Pass) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    EndsBr (spellN j p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | guide g =>
    cases g <;>
    · dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      apply endsBr_append; exact endsBr_br
  | reset =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | bridge k o =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.bridgeLab]
    apply endsBr_append; exact endsBr_brbr
  | _ =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab]
    apply endsBr_append; exact endsBr_brbr

theorem station_endsBr (γ : GLab) (hγ : CanonN γ = true) : EndsBr (spellG γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p false l hm
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p b l hm

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem noHash_append {s t : String} (hs : NoHash s) (ht : NoHash t) : NoHash (s++t) := by
  simpa only [NoHash,String.toList_append,List.mem_append,not_or] using And.intro hs ht

theorem noHash_digits (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
  intro h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '#' h
  contradiction

theorem noHash_nat (n : Nat) : NoHash (toString n) := by
  simpa [NoHash] using noHash_digits n

/-- Both real port-prefix grammars contain only original literal chunks,
parity/first flags and decimal indices, never the key delimiter. -/
theorem noHash_parity (p : Parity) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by cases p <;> decide

theorem noHash_route (p : Parity) (port : RoutePort) :
    NoHash (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | tailEdge n | headEdge n | excursionEdge n =>
    have hn:=noHash_nat n
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | tailFork | upperStart =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerStart first =>
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerEdge first n =>
    have hn:=noHash_nat n
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

theorem noHash_west (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | entrance | arrive =>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | edge n =>
    have hn:=noHash_nat n.val
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

theorem query_parts (g : Label) (hg : RouteQuery g) :
    ∃ a k tail, NoHash a ∧ Tile.Construction.Passes.Delay.Spelling.spell g=
      a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell k++tail := by
  cases g with
  | route mu p k port =>
    exact ⟨_,k,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,noHash_route p port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,String.append_assoc]⟩
  | west w =>
    exact ⟨_,w.key,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell w.mode,
        noHash_west w.parity w.port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,String.append_assoc]⟩
  | _ => cases hg

theorem query_frame (g : Label) (hg : RouteQuery g) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          j := by
  cases g with
  | route mu p key port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | west w =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | _ => cases hg

theorem noHash_intercalate (xs : List String) (hx : ∀ s ∈ xs, NoHash s) :
    NoHash (String.intercalate "," xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simpa using hx a (by simp)
    | cons b xs =>
      rw [String.intercalate_cons_cons]
      exact noHash_append (noHash_append (hx a (by simp)) (by decide))
        (ih (fun s hs=>hx s (List.mem_cons_of_mem _ hs)))

theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

theorem query_avoid (g : Label) (hg : RouteQuery g) (n : Nat) (c : Char)
    (hr : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) n c)
    (hw : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) n c) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply avoid_append
    exact hr p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply avoid_append
    exact hw w.parity w.port
  | _ => cases hg

theorem query_avoid7 (g : Label) (hg : RouteQuery g) (c : Char)
    (hc : c='n' ∨ c='s') : AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 7 c := by
  apply query_avoid g hg
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

theorem query_avoid13 (g : Label) (hg : RouteQuery g) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 13 's' := by
  apply query_avoid g hg
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hquery : ∀ g, RouteQuery g → AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Apart s := by
  intro g hg j k he
  obtain ⟨d,hd,hgchar⟩:=hquery g hg
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j n d hgchar
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ k n c hs
  rw [query_frame g hg] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)

theorem serialTile_apart (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨-,rfl⟩:=h; exact hedge _)

theorem withFace_some_apart {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileApart t) (hg : Apart g) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f
        (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_apart {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileApart t) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_apart {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileApart a) (hb : TileApart b) : TileApart (if c then a else b) := by
  split <;> assumption

/-- The same first-delimiter argument applies to any actual foreign key
whose leading character differs from the DELAY key's `D`. -/
theorem other_key_apart (base : String) (hb : NoHash base)
    (c : Char) (hc : c ≠ 'D') (suffix : String) :
    Apart (base++"#"++String.singleton c++suffix) := by
  intro g hg j k he
  obtain ⟨a,key,tail,ha,hgspell⟩:=query_parts g hg
  obtain ⟨rest,hkey⟩:=Tile.Construction.Passes.Delay.FieldGrammar.key_head key
  rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
      Tile.Construction.Labels.SourceSpell.suffix,hgspell,hkey] at he
  have hh:=congrArg String.toList he
  simp only [Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
      String.toList_append,
    String.toList_singleton,List.append_assoc,List.singleton_append] at hh
  change a.toList ++ '#' :: 'D' :: (rest.toList ++ (tail.toList ++ _)) =
    base.toList ++ '#' :: c :: (suffix.toList ++ _) at hh
  have hsplit:=(Tile.Construction.Passes.Delay.SpellFaithful2.split_avoid (fun x : Char=>x='#')
    (x:=a.toList) (y:=base.toList)
    (fun x hx he=>ha (he ▸ hx)) (fun x hx he=>hb (he ▸ hx)) rfl rfl).mp hh
  have hd:=congrArg List.head? hsplit.2.2
  exact hc (by simpa only [List.head?_cons,Option.some.injEq] using hd.symm)

theorem tdn_keyed_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (base : String)
    (hb : NoHash base) : Apart (Tile.Construction.Passes.Tdn.Route.keyed j base) := by
  unfold Tile.Construction.Passes.Tdn.Route.keyed Tile.Construction.Passes.Tdn.Core.keyName
  split
  · simpa only [show "TDN"="T"++"DN" from rfl,
      show String.singleton 'T'="T" from by decide,String.append_assoc] using
      other_key_apart base hb 'T' (by decide) ("DN"++toString (j.val+1))
  · simpa only [show "Q6SER-land"="Q"++"6SER-land" from rfl,
      show String.singleton 'Q'="Q" from by decide,String.append_assoc] using
      other_key_apart base hb 'Q' (by decide) "6SER-land"

theorem tdn_routeLabel_apart (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  apply tdn_keyed_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)

theorem tdn_private_labels (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.tailEdge j p n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.tailFork j p) ∧
    (∀ first, Apart (Tile.Construction.Passes.Tdn.Route.lowerStart j p first)) ∧
    (∀ first n, Apart (Tile.Construction.Passes.Tdn.Route.lowerEdge j p first n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.westIn j p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.westEdge j p n)) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.westArrive j p) ∧
    Apart (Tile.Construction.Passes.Tdn.Route.upperStart j p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdn.Route.headEdge j p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply tdn_routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hp : '#' ∉ (Tile.Construction.Passes.Tdn.Core.parityName p).toList := by cases p <;> decide
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]

theorem tdn_reset_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Apart (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  apply apart_of_char _ 13 's' query_avoid13
  dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem tdn_shear_apart (crossed : String) (k : Nat) :
    Apart (Tile.Construction.Passes.Tdn.Core.shearSpelling crossed k) := by
  apply apart_of_char _ 7 's' (fun g hg=>query_avoid7 g hg _ (Or.inr rfl))
  dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem tdn_launch_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    Apart (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  apply apart_of_char _ 7 'n' (fun g hg=>query_avoid7 g hg _ (Or.inl rfl))
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split <;> dsimp only [Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.q6serLaunch,
    Tile.Construction.Passes.Tdn.Core.northBase]
  all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  all_goals decide

theorem tdn_role_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.Role) :
    TileApart (Tile.Construction.Passes.Tdn.Route.roleTile j p r) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdn_private_labels j p
  have hR:=tdn_reset_apart j p
  have hN:=tdn_launch_apart j p
  cases r with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.tailTile]
    apply serialTile_apart <;> assumption
  | tailFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.tailForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.lowerTile]
    apply serialTile_apart
    · exact hLS true
    · exact hLE true
    · exact hWI
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.lowerTile]
    apply serialTile_apart
    · exact hLS false
    · exact hLE false
    · exact hWI
  | west i =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.westTile] at h
    split_ifs at h <;> cases h <;>
      first | assumption | exact hWE _
  | middleFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.middleForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdn.Route.roleTile,
        Tile.Construction.Passes.Tdn.Route.headTile]
    apply serialTile_apart <;> assumption

theorem tdn_shearBridge_apart (crossed : String) (k : Nat) (i o : Direction 3) :
    TileApart (Tile.Construction.Passes.Tdn.Station.shearBridgeTile crossed k i o) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> exact tdn_shear_apart _ _

theorem tdn_routeBase_apart (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (r : Tile.Construction.Passes.Tdn.Route.Role) : TileApart
        (Tile.Construction.Passes.Tdn.Route.baseTile j p r) := by
  have hr:=tdn_role_apart j p
  have hLF : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.lowerTile j p true i) :=
    fun i=>hr (.lowerFirst i)
  have hLM : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.lowerTile j p false i) :=
    fun i=>hr (.lowerMiddle i)
  have hH : ∀ i, TileApart (Tile.Construction.Passes.Tdn.Route.headTile j p i) :=
      fun i=>hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdn.Route.baseTile,
      Tile.Construction.Passes.Tdn.Route.clearAndSet,
    Tile.Construction.Passes.Tdn.Route.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact tdn_shear_apart _ _
      | apply ite_apart | apply withFace_none_apart | apply withFace_some_apart)

/-- TDN uses `TDN...` keys and its actual final `Q6SER-land` key; both
are separated without treating the last pass as a TDN-spelled key. -/
theorem tdn_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdn.Route.shearedRouteFamily.stock) :
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change TileApart (Tile.Construction.Passes.Tdn.Route.shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact tdn_routeBase_apart _ _ r
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdn.Route.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdn.Route.bridgeTile
    split <;> exact ite_apart (tdn_shearBridge_apart _ _ _ _) (tdn_shearBridge_apart _ _ _ _)

theorem route_mode (g : Label) (hg : RouteQuery g) :
    ∃ stem mu, Tile.Construction.Passes.Delay.Spelling.spell g=
      stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | route mu p key port => exact ⟨_,mu,rfl⟩
  | west w => exact ⟨_,w.mode,rfl⟩
  | _ => cases hg

theorem closed_apart (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed
    s) : Apart s := by
  intro g hg j k he
  obtain ⟨stem,mu,hmode⟩:=route_mode g hg
  rw [query_frame g hg,
      hmode,← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] at he
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mu s hs j k he

/-- Every TDN station/bridge/guide/fork spelling is closed by the checked
source theorem; only the separately handled original route uses a key suffix. -/
theorem tdn_source_apart_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) : TileApart t := by
  have hStation (hs : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) : TileApart t := by
    obtain ⟨jn,p,b,en,hen,rfl⟩:=Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t hs
    have ho:=Tile.Construction.Passes.Tdn.StationOrient.station_oriented jn p b en hen
    intro e l hf
    have hr : ∃ d, Tile.Construction.Passes.Tdn.StationOrient.RecvN l d := by
      by_cases he : e=en.ind
      · subst e; exact ⟨_,ho.1 l hf⟩
      · exact ⟨_,ho.2 e l hf he⟩
    obtain ⟨d,gamma,canonical,rfl,_⟩:=hr
    exact closed_apart _ (Tile.Construction.Passes.Tdn.ComponentOrient.station_endsBr gamma
        canonical)
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · exact hStation (Or.inl hs)
  · exact hStation (Or.inr (Or.inl hg))
  · exact hStation (Or.inr (Or.inr hf))
  · exact tdn_route_apart t hr

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock),
    TileApart t :=
  @Tile.Construction.Passes.Delay.TailRegistration.tdn_source_apart_proof
end
