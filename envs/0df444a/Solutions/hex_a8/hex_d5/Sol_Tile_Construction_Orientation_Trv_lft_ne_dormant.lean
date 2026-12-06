-- Prove2me | solution 1 for Tile.Construction.Orientation.Trv.lft_ne_dormant
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:48:17.999169+00:00
-- url     : https://prove2.me/submissions/250a7bea-6705-464d-abca-e9aa19b2075e

import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Definitions.hex_72.hex_cf.Def_Tile_Construction_Orientation_Trv
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_46.hex_80.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_shearedRoute_eq
import Theorems.hex_6e.hex_71.Thm_Tile_Construction_Passes_Delay_SpellFaithful2_spellG_inj
import Theorems.hex_ca.hex_f0.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_stationTile_cases

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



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

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tag_canon (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook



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

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.stock) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧ t = strTile p s b en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact stationTile_cases i

end Tile.Construction.Passes.Lift.Lft1StationOrient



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

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR inLabR spellR routeR txR TR LoR WR HR shearedRoute_eq luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- The translation of a move keeps its tile. -/
theorem txR_snd (d : ℤ) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) : (txR d m).2 = m.2 :=
    rfl

theorem annotateR_tiles : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ m ∈ L, ∃ en ∈ annotateR pr L, en.t = m.2
  | _, [], m, hm => by simp at hm
  | pr, a :: rest, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ rest m hm
      exact ⟨en, List.mem_cons_of_mem _ hen, he⟩

/-- Every move of the local route is a block entry tile. -/
theorem routeR_tiles (n : ℕ) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ routeR n) :
    ∃ en ∈ allE, en.t = m.2 := by
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := Tile.Construction.Passes.Lift.Lift1RouteJ.sub_allE
  simp only [routeR, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m0 hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

theorem routeTile_cases (i : Tile.Construction.Passes.Lift.Lft1Shear.RouteIndex) :
    ∃ p k en, en ∈ allE ∧ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.gen i =
        rTile p k en := by
  obtain ⟨x, j⟩ := i
  have key : ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2, ∃ en,
      en ∈ allE ∧ m.2 = rTile x.1 x.2.1 en := by
    intro m hm
    have h1 : Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2 =
        (routeR (x.2.2.val + 1)).map (relabelMove (spellR x.1 x.2.1)) :=
      shearedRoute_eq x.1 x.2.1 (x.2.2.val + 1) (by omega)
    rw [h1] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨en, hen, he⟩ := routeR_tiles _ m0 hm0
    exact ⟨en, hen, by simp only [relabelMove, rTile, he]⟩
  obtain ⟨en, hen, he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨_, _, en, hen, he⟩

/-- **Every LIFT_1 route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.stock) :
    ∃ p k en, en ∈ allE ∧ t = rTile p k en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact routeTile_cases i

end Tile.Construction.Passes.Lift.Lft1RouteOrient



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

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr)

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guide_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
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
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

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

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_digits_noL (n : Nat) : 'L' ∉ Nat.toDigits 10 n := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' h
  simp at hd

theorem trv_parity_noL (p : Tile.Construction.Passes.Delay.Control.Parity) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_key_noL (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  cases k <;> decide

theorem trv_name_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases Tile.Construction.Travel.TrvControl.stateName s with n | μ | k
  · simp [Tile.Construction.Travel.TrvControl.renderStateName, String.toList_append,
      trv_nat_noL, trv_digits_noL]
  · have header : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
      (.header μ)).toList := by
      cases μ <;> decide
    exact header
  · cases k with
    | live k =>
      simp [Tile.Construction.Travel.TrvControl.renderStateName,
          Tile.Construction.Travel.TrvControl.renderFinalKey,
        String.toList_append, trv_key_noL]
    | dormantBad =>
      have bad : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
          (.final .dormantBad)).toList := by
        decide
      exact bad

theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h

theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem noL_parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoL (Tile.Construction.Travel.TrvSpelling.paritySpell p) := trv_parity_noL p

attribute [local irreducible] NoL

theorem trv_resetToken_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s).toList := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases h : Tile.Construction.Travel.TrvControl.finalKey s with
  | none => simp [String.toList_append, trv_name_noL]
  | some k =>
    cases k with
    | live k => exact trv_key_noL k
    | dormantBad => change 'L' ∉ ("dormant-bad" : String).toList; decide

theorem trv_reset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList := by
  have hs : NoL (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
    unfold NoL
    exact trv_resetToken_noL s
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                     | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                           first
                                               | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                               | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                               | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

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

-- source: Tile.Construction.Passes.Lift.LftTravelReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelReceiver

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG ShapeFacts)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inOK inLab)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq recvDir_fs fs_append)

open Tile.Construction.Travel.TrvLabelDir (RecvDir char7_eq station_class)

open Tile.Construction.Passes.Tdm.CrossOrient (trv_station_avoids)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft RecvLift RecvCopy lftFamily_oriented recvLft_safe StationFace RouteFace)

open Tile.Construction.Family.FOrientCore (OrientedBy oriented_fs Functional Safe)

open Tile.Construction.Passes.Lift.CopyFamily (lftFamily copyFamily nextLaunch setLastLaunch orderedPass shearedPass copySpell copyTile copyStationPiece modeSpell sourceBits WordIndex Pass Mode)

open Tile.Construction.Passes.Lift.Lft1Shear (lift1Family setFace)

open Tile.Construction.Passes.Lift.Lft1Route (routePieceN)

theorem FaceGood.mono {Orig Orig' : PhysicalTile 3 String → Prop}
    (h : ∀ T, Orig T → Orig' T) {T} (hT : FaceGood Orig T) : FaceGood Orig' T := by
  intro e l hl
  rcases hT e l hl with hs | ⟨T₀, hO, hface⟩
  · exact Or.inl hs
  · exact Or.inr ⟨T₀, h T₀ hO, hface⟩

/-- Frames are not involved here; the tile component survives `shifted`. -/
theorem shifted_tile (m : Position 3 × PhysicalTile 3 String) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).2 = m.2 := rfl

theorem FaceGood.of_orig {Orig : PhysicalTile 3 String → Prop} {T : PhysicalTile 3 String}
    (h : Orig T) : FaceGood Orig T :=
  fun e l hl => Or.inr ⟨T, h, hl⟩

/-- `beforeBridge` overwrites exactly one face with `shearLabel crossed 0`, keeps the rest. -/
theorem beforeBridge_faceGood {Orig} {a : Position 3 × PhysicalTile 3 String}
    (ha : FaceGood Orig a.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 := by
  intro e l hl
  by_cases he : e = if up then yp else ym
  · -- overwritten face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e
        = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 0) := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_true]
    rw [ht] at hl
    exact Or.inl ⟨crossed, 0, (Option.some.inj hl).symm⟩
  · -- retained face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e = a.2 e := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_false]
    rw [ht] at hl
    exact ha e l hl

/-- `afterBridge` clears one face and overwrites another with `shearLabel crossed 7`. -/
theorem afterBridge_faceGood {Orig} {b : Position 3 × PhysicalTile 3 String}
    (hb : FaceGood Orig b.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 := by
  intro e l hl
  by_cases hcl : e = if up then ym else yp
  · -- cleared face: `none = some l`
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = none := by
      have hcross : (if up then ym else yp) ≠ (if up then zm else zp) := by
        cases up <;> decide
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hcross,
          if_false, if_true]
    rw [ht] at hl
    exact absurd hl (by simp)
  · by_cases hov : e = if up then zm else zp
    · -- overwritten face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e
          = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 7) := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false,
            if_true]
      rw [ht] at hl
      exact Or.inl ⟨crossed, 7, (Option.some.inj hl).symm⟩
    · -- retained face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = b.2 e := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false]
      rw [ht] at hl
      exact hb e l hl

/-- Every face of a `bridgeTile` carries a `shearLabel`; the witness index is `k.val` on the
incoming face and `k.val+1` on the outgoing one. -/
theorem bridgeTile_faceGood (crossed : String) (up : Bool) (k : Fin 7) :
    FaceGood (fun _ => False) (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile crossed up
        k) := by
  intro e l hl
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile] at hl
  split_ifs at hl
  all_goals
    first
      | exact Or.inl ⟨crossed, k.val, (Option.some.inj hl).symm⟩
      | exact Or.inl ⟨crossed, k.val + 1, (Option.some.inj hl).symm⟩
      | exact absurd hl (by simp)

theorem bridgeMoves_faceGood {Orig} (crossed : String) (up : Bool)
    (a b : Position 3 × PhysicalTile 3 String) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b crossed up,
        FaceGood Orig m.2 := by
  intro m hm
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, List.mem_map] at hm
  obtain ⟨k, -, rfl⟩ := hm
  exact (bridgeTile_faceGood crossed up k).mono (fun _ h => h.elim)

/-- **The shear invariant, with both induction hypotheses (Hprev) and (Hrem).** -/
theorem shearGo_faceGood (Orig : PhysicalTile 3 String → Prop) :
    ∀ (xs : List (Position 3 × PhysicalTile 3 String)), (∀ m ∈ xs, Orig m.2) →
      ∀ (oldPrev shiftedPrev : Position 3 × PhysicalTile 3 String),
        FaceGood Orig shiftedPrev.2 →
        ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs,
            FaceGood Orig m.2
  | [], _, _, _, hprev, m, hm => by
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo, List.mem_singleton] at hm
    subst hm
    exact hprev
  | cur :: rest, hrem, oldPrev, shiftedPrev, hprev, m, hm => by
    have hcur : Orig cur.2 := hrem cur List.mem_cons_self
    have hrest : ∀ x ∈ rest, Orig x.2 := fun x hx => hrem x (List.mem_cons_of_mem cur hx)
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo] at hm
    split_ifs at hm with hup hdown
    · -- crossing up: beforeBridge :: bridgeMoves ++ shearGo cur (afterBridge …) rest
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ true
      · exact bridgeMoves_faceGood _ true _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ true
    · -- crossing down
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ false
      · exact bridgeMoves_faceGood _ false _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ false
    · -- no crossing
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hprev
      · refine shearGo_faceGood Orig rest hrest cur (Tile.Construction.Passes.Lift.Lft1Shear.shifted
          cur) ?_ m hm
        rw [shifted_tile]
        exact FaceGood.of_orig hcur

/-- Instantiation at the whole pass: every occupied face of a `shearMoves` output is a
`shearLabel` or the same-face label of an original input tile. -/
theorem shearMoves_faceGood (xs : List (Position 3 × PhysicalTile 3 String)) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs,
      FaceGood (fun T => ∃ x ∈ xs, x.2 = T) m.2 := by
  intro m hm
  cases xs with
  | nil => simp [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] at hm
  | cons first rest =>
    refine shearGo_faceGood (fun T => ∃ x ∈ first :: rest, x.2 = T) rest ?_
      first (Tile.Construction.Passes.Lift.Lft1Shear.shifted first)
              (FaceGood.of_orig ⟨first, List.mem_cons_self, rfl⟩) m ?_
    · intro x hx
      exact ⟨x, List.mem_cons_of_mem first hx, rfl⟩
    · simpa only [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] using hm

theorem copySpell_has_tilde (j : Pass) (mu : Mode) (l : String) :
    '~' ∈ (copySpell j mu l).toList := by
  simp [copySpell, modeSpell]

theorem copyTile_paint {j : Pass} {mu : Mode} {t : PhysicalTile 3 String}
    {d : Direction 3} {l : String} (h : copyTile j mu t d = some l) :
    '~' ∈ l.toList := by
  obtain ⟨l₀, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_has_tilde j mu l₀

theorem setLastLaunch_mem : ∀ (xs : List (Position 3 × PhysicalTile 3 String))
    (launch : String) (q : Position 3) (T : PhysicalTile 3 String),
    (q, T) ∈ setLastLaunch xs launch →
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        ∀ e l, T e = some l → T₀ e = some l) ∨
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        T = setFace T₀ zp (some launch))
  | [], _, _, _, hm => by simp [setLastLaunch] at hm
  | [m], launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_singleton, Prod.mk.injEq] at hm
      exact Or.inr ⟨m.1, m.2, List.mem_singleton.mpr rfl, hm.2⟩
  | m :: n :: rest, launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_cons] at hm
      rcases hm with heq | hm
      · rw [Prod.mk.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        exact Or.inl ⟨m.1, m.2, List.mem_cons_self, fun e l hl => hl⟩
      · rcases setLastLaunch_mem (n :: rest) launch q T hm with
          ⟨q₀, T₀, hmem, hface⟩ | ⟨q₀, T₀, hmem, rfl⟩
        · exact Or.inl ⟨q₀, T₀, List.mem_cons_of_mem m hmem, hface⟩
        · exact Or.inr ⟨q₀, T₀, List.mem_cons_of_mem m hmem, rfl⟩

/-- The pre-shear pass: every label is painted, except the final `zp` launch. -/
theorem orderedPass_labels (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (q : Position 3) (T : PhysicalTile 3 String) (hmem : (q, T) ∈ orderedPass p j mu bits)
    (e : Direction 3) (l : String) (hface : T e = some l) :
    '~' ∈ l.toList ∨ (e = zp ∧ l = nextLaunch p j mu) := by
  simp only [orderedPass, List.mem_append] at hmem
  rcases hmem with hst | hrt
  · -- station cells: every tile is a `copyTile`
    simp only [List.mem_flatMap] at hst
    obtain ⟨⟨b, i⟩, -, hst'⟩ := hst
    -- unwrap the `stations` map, then the `copyStationPiece` map
    simp only [List.mem_map] at hst'
    obtain ⟨⟨q₁, T₁⟩, hpiece, hEq⟩ := hst'
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨-, rfl⟩ := hEq
    simp only [copyStationPiece, List.mem_map] at hpiece
    obtain ⟨⟨q₂, T₂⟩, -, hT₂⟩ := hpiece
    simp only [Prod.mk.injEq] at hT₂
    obtain ⟨-, rfl⟩ := hT₂
    exact Or.inl (copyTile_paint hface)
  · -- keyed-route cells, possibly with the final launch overwrite
    have hrt' : (q, T) ∈ setLastLaunch ((routePieceN p .D bits.length).map
        fun m => (m.1, copyTile j mu m.2)) (nextLaunch p j mu) := by
      simpa only [orderedPass] using hrt
    rcases setLastLaunch_mem _ _ q T hrt' with ⟨q₀, T₀, hmem₀, hkeep⟩ | ⟨q₀, T₀, hmem₀, rfl⟩
    · -- a non-final route tile: still a `copyTile`
      simp only [List.mem_map] at hmem₀
      obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
      simp only [Prod.mk.injEq] at hT₁
      obtain ⟨-, hT₁'⟩ := hT₁
      have hface0 := hkeep e l hface
      rw [← hT₁'] at hface0
      exact Or.inl (copyTile_paint hface0)
    · -- the final tile with the `zp` launch
      by_cases hz : e = zp
      · exact Or.inr ⟨hz, by
          rw [hz] at hface
          simp only [setFace, if_true, Option.some.injEq] at hface
          exact hface.symm⟩
      · -- first recover that the overwritten tile `T₀` is a `copyTile` of the route map
        simp only [List.mem_map] at hmem₀
        obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
        simp only [Prod.mk.injEq] at hT₁
        obtain ⟨-, rfl⟩ := hT₁
        exact Or.inl (copyTile_paint (by simpa only [setFace, hz, if_false] using hface))

/-- Generic prefix calculation: the suffixes stay variables during list normalization. -/
theorem shear_prefix_char7 (a b c d : String) :
    Tile.Construction.Travel.TrvLabelDir.Char7 's' ("c43-r1-shear[lft," ++ a ++ b ++ c ++ d) := by
  refine ⟨("hear[lft," ++ a ++ b ++ c ++ d).toList, ?_⟩
  simp only [String.toList_append, List.append_assoc] <;> rfl

/-- `shearLabel` has eighth character `s`, so it is never the incoming station label. -/
theorem shearLabel_char7 (c : String) (k : Nat) :
    Tile.Construction.Travel.TrvLabelDir.Char7 's'
        (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c k) := by
  exact shear_prefix_char7 c "," (toString k) "]"

end Tile.Construction.Passes.Lift.LftTravelReceiver



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

/-- The TRAVEL dormant reset label is a receiving label, at `ym`. -/
theorem recvDormant (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p q) ym :=
  Or.inl ⟨GLab.rdr p q .reset, rfl, rfl, rfl⟩

/-- A reset label carries no mode marker. -/
theorem noTildeD (p : Parity) (q : State) : '~' ∉ (resetStartSpell p q).toList :=
  Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids (GLab.rdr p q .reset) rfl

theorem lftResetOnlyYp_true (p : Parity) (b w : Bool) : lftResetOnlyYp p b w = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- A LIFT_1 station entry carries `.reset` only at `yp`. -/
theorem lft_reset_face (p : Parity) (b w : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w) (e : Direction 3)
    (h : en.t e = some Tile.Construction.Passes.Lift.Lift1J.LL.reset) : e = yp := by
  have h1 := List.all_eq_true.mp (lftResetOnlyYp_true p b w) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [h] at h2
  simpa using h2

/-- `tag` reaches the LIFT reset label only from the local `.reset` label. -/
theorem lift_tag_eq_reset {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {l : Tile.Construction.Passes.Lift.Lift1J.LL} {p0 : Parity}
        {x0 : Tile.Construction.Passes.Lift.Lft1Control.State}
    (h : Tile.Construction.Passes.Lift.Lift1J.tag p s b l =
        Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset) : l = .reset := by
  cases l <;> simp_all [Tile.Construction.Passes.Lift.Lift1J.tag,
      Tile.Construction.Passes.Lift.Lift1J.tag']

/-- **A LIFT_1 station face label spelled as a reset start is the local `.reset`.** -/
theorem lift_base_reset {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {en : Tile.Construction.Passes.Lift.Lift1J.Ent} (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    {e : Direction 3} {l : Tile.Construction.Passes.Lift.Lift1J.LL} (hl : en.t e = some l)
        {p' : Parity} {q : State}
    (h : Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
        l) = resetStartSpell p' q) :
    l = Tile.Construction.Passes.Lift.Lift1J.LL.reset := by
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b l) = true :=
    Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen e _
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hl, Option.map_some])
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b l) hcanon with
    ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨hd, p0, x0, hg⟩ | ⟨g, k, hg⟩
  · have hne : Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g = resetStartSpell p' q :=
      hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 g)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have hne : Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p0 x0 g =
      resetStartSpell p' q :=
      hg.symm.trans h
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p0 x0 g with hc | hc <;>
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
        (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have h1 : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset) =
        Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p0 x0 := rfl
    have hinj : Tile.Construction.Passes.Lift.Lift1J.tag p s b l =
        Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset :=
      Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
          Tile.Construction.Family.FStationCodebook.liftName
        Tile.Construction.Family.FStationCodebook.liftFinal _ _ hcanon rfl (hg.trans h1.symm)
    exact lift_tag_eq_reset hinj
  · have hne : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) k =
        resetStartSpell p' q := hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ k)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)

/-- The first character of a `Char7`-spelled string. -/
theorem head_of_char7 {c : Char} {L : String} (h : Tile.Construction.Travel.TrvLabelDir.Char7 c L) :
    L.toList[0]? = some 'c' := by
  obtain ⟨rest, hr⟩ := h
  rw [hr]
  rfl

/-- The unused missing-label spelling is never a reset start. -/
theorem missing_ne_reset (p' : Parity) (q : State) :
    ("<missing-crossing>" : String) ≠ resetStartSpell p' q := by
  intro h
  have h1 : ("<missing-crossing>" : String).toList[0]? = some 'c' := by
    rw [h]
    exact head_of_char7 (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)
  exact absurd h1 (by decide)

/-- A base LIFT_1 station label at `ym` is never the TRAVEL reset start. -/
theorem lift1_station_base_ne {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {en : Tile.Construction.Passes.Lift.Lift1J.Ent} (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    {l : Tile.Construction.Passes.Lift.Lift1J.LL} (hl : en.t ym = some l) {p' : Parity} {q : State}
    (hsl : Tile.Construction.Passes.Lift.Lift1J.spellC p s b l = resetStartSpell p' q) : False := by
  have hreset : l = Tile.Construction.Passes.Lift.Lift1J.LL.reset :=
    lift_base_reset hen hl (by rw [Tile.Construction.Passes.Lift.Lift1J.spellG_tag]; exact hsl)
  exact absurd (lft_reset_face p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) en hen ym
    (hl.trans (by rw [hreset]))) (by decide)

/-- **A LIFT_1 station label at `ym` is never the TRAVEL reset start.** -/
theorem lift1_station_ym_ne (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (p' : Parity) (q : State) :
    Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en ym ≠
        some (resetStartSpell p' q) := by
  intro h
  simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,
      Tile.Construction.Passes.Lift.Lift1J.relabel] at h
  obtain ⟨l, hl, hsl⟩ := Option.map_eq_some_iff.mp h
  cases l with
  | reset =>
      exact absurd (lft_reset_face p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) en
          hen ym hl)
        (by decide)
  | missing =>
      have hok := List.all_eq_true.mp
        (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
            (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en hen
      have h2 := List.all_eq_true.mp hok ym (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs ym)
      rw [hl] at h2
      exact absurd h2 (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL])
  | shear l0 k =>
      simp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
          Tile.Construction.Passes.Lift.Lift1J.spellW] at hsl
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
            (Tile.Construction.Passes.Lift.Lift1J.spellW (Tile.Construction.Passes.Lift.Lift1J.baseL
            p s b) l0) k)
        (hsl ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  | lo nxt n => exact lift1_station_base_ne hen hl hsl
  | ln e0 => exact lift1_station_base_ne hen hl hsl
  | bi => exact lift1_station_base_ne hen hl hsl
  | cp => exact lift1_station_base_ne hen hl hsl
  | branch b0 => exact lift1_station_base_ne hen hl hsl
  | q b0 => exact lift1_station_base_ne hen hl hsl
  | d b0 => exact lift1_station_base_ne hen hl hsl
  | sa b0 => exact lift1_station_base_ne hen hl hsl
  | store e0 => exact lift1_station_base_ne hen hl hsl
  | northPath n => exact lift1_station_base_ne hen hl hsl
  | evenJog e0 => exact lift1_station_base_ne hen hl hsl
  | evenDrop e0 => exact lift1_station_base_ne hen hl hsl
  | oddRepair n => exact lift1_station_base_ne hen hl hsl
  | returnPath n => exact lift1_station_base_ne hen hl hsl
  | bridge k0 o => exact lift1_station_base_ne hen hl hsl
  | guide g => exact lift1_station_base_ne hen hl hsl

/-- **A LIFT_1 route label is never the TRAVEL reset start.** -/
theorem lift1_route_ym_ne (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) (p' : Parity) (q : State) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ym ≠
        some (resetStartSpell p' q) := by
  intro h
  simp only [Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,
      Tile.Construction.Passes.Lift.Lift1J.relabel] at h
  obtain ⟨l, hl, hsl⟩ := Option.map_eq_some_iff.mp h
  have key : ∀ (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
      (hsl : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l = resetStartSpell p' q),
      False := by
    intro l
    cases l with
    | shear l0 n =>
        intro hsl
        simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
            Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] at hsl
        exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k) l0) n)
          (hsl ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
    | missing => intro hsl; exact missing_ne_reset p' q hsl
    | resetStart =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .resetStart
              (by trivial))
    | tailEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.tailEdge i)
              (by trivial))
    | tailFork =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .tailFork (by trivial))
    | lowerStart f =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.lowerStart f)
              (by trivial))
    | lowerEdge f i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.lowerEdge f i)
              (by trivial))
    | westIn =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .westIn (by trivial))
    | westEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.westEdge i)
              (by trivial))
    | westArrive =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .westArrive
              (by trivial))
    | upperStart =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .upperStart
              (by trivial))
    | headEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.headEdge i)
              (by trivial))
    | launch =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .launch (by trivial))
  exact key l hsl

/-- **No LIFT_1 tile carries the dormant TRAVEL reset label at `ym`.** -/
theorem lift1_ne_dormant (p' : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    t ym ≠ some (resetStartSpell p' q) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with hst | hrt
  · obtain ⟨p, s, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases t hst
    exact lift1_station_ym_ne p s b en hen p' q
  · obtain ⟨p, k, en, hen, rfl⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.mem_route_cases t
      hrt
    exact lift1_route_ym_ne p k en hen p' q

/-- **No COPY tile carries the dormant TRAVEL reset label at `ym`.** -/
theorem copy_ne_dormant (p' : Parity) (q : State) (p0 : Parity)
    (j0 : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool)
    (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu bits) :
    m.2 ym ≠ some (resetStartSpell p' q) := by
  intro hface
  have hgood := Tile.Construction.Passes.Lift.LftTravelReceiver.shearMoves_faceGood
    (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p0 j0 mu bits) m hm
  rcases hgood ym (resetStartSpell p' q) hface with
    ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · have hs : Tile.Construction.Travel.TrvLabelDir.Char7 's' (resetStartSpell p' q) := by
      rw [hshear]
      exact Tile.Construction.Passes.Lift.LftTravelReceiver.shearLabel_char7 c n
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hs
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q))
      (by decide)
  · rw [← hTx] at hface0
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.orderedPass_labels p0 j0 mu bits x.1 x.2
        hx ym
      (resetStartSpell p' q) hface0 with htilde | ⟨hezp, -⟩
    · exact noTildeD p' q htilde
    · exact absurd hezp (by decide)

/-- **No LIFT/COPY tile of any frame carries the dormant reset label at `rot f ym`.** -/
theorem lft_ne_dormant_proof (p' : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  have hRecv : Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p' q) ym :=
      recvDormant p' q
  have hFS : Tile.Construction.Travel.TrvComponentOrient.FrameSafe (resetStartSpell p' q) :=
    Tile.Construction.Travel.TrvComponentOrient.recvDir_fs hRecv
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R :=
        Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft)
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply] at ha
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_ne_dormant p' q t ht ha
  · obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    obtain ⟨⟨p0, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).length := idx.isLt
    have hm : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi) ∈
        Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v) :=
      List.getElem_mem hi
    have htile : (((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      change ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).getD idx.val
            (Tile.Checker.TreeStock.pos 0 0 0, fun _ => none)).2 = t at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_ne_dormant p' q p0 j0 mu (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)
        _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T ym) htile).trans ha)

end Tile.Construction.Orientation.Trv



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Trv in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State written step finalKey initial) in
open Tile.Construction.Travel.TrvKey (Key) in
open Tile.Construction.Family.SelectKeyedRoute (Port Role) in
open Tile.Construction.Passes.Lift.Lift1J (Ent) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward) in
open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing) in
open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell) in
open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free) in
theorem solution :
    ∀ (p' : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f j : Fin 4),
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) :=
  @Tile.Construction.Orientation.Trv.lft_ne_dormant_proof
end
