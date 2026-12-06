-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:10:31.372392+00:00
-- url     : https://prove2.me/submissions/9985b2ca-c292-43e9-aba7-b08ae00e743a

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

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

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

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

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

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

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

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

end Tile.Construction.Passes.Tdm.ComponentOrient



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

attribute [local irreducible] Avoid

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

theorem hasM_mem {s : String} (h : HasM s) : 'M' ∈ s.toList := h

theorem hasM_pass (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    HasM (Tile.Construction.Passes.Tdm.Core.passName j) := by
  change 'M' ∈ ("TDM." ++ toString (j.val+1)).toList
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (by decide)

theorem hasM_key (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    HasM (Tile.Construction.Passes.Tdm.RouteFamily.routeKey j) := by
  change 'M' ∈ ("TDM" ++ toString (j.val+1)).toList
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (by decide)

theorem hasM_append_iff {a b : String} : HasM (a ++ b) ↔ HasM a ∨ HasM b := by
  simp only [HasM, String.toList_append, List.mem_append]

theorem hasM_iff (s : String) : HasM s ↔ 'M' ∈ s.toList := Iff.rfl

attribute [local irreducible] HasM

theorem tdm_base_M (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (p b : Bool) (l : LL) (hl : Tile.Construction.Passes.Tdm.SpellInj.NS l) :
    HasM (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b l) := by
  cases l <;> (try exact (hl : False).elim) <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Tdm.StationRef.spellM,
        Tile.Construction.Passes.Tdm.StationRef.spellBaseM,
      Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
      Tile.Construction.Passes.Tdm.North.transitionFields,
          Tile.Construction.Passes.Tdm.North.bridgeLab,
      Tile.Construction.Passes.Tdm.North.sa, Tile.Construction.Passes.Tdm.North.baseLab,
          Tile.Construction.Passes.Tdm.North.rawLab,
      Tile.Construction.Passes.Tdm.North.stateName, Tile.Construction.Passes.Tdm.Core.modeSpell,
      Tile.Construction.Passes.Tdm.Core.guidePortSpell,
          Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
  all_goals
    try simp only
            [List.cons_append, List.nil_append,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
          Tile.Construction.Probe.SpellFaithful3.intercalate5,
      Tile.Construction.Probe.SpellFaithful3.intercalate6,
          Tile.Construction.Probe.SpellFaithful3.intercalate7]
    (try simp only [hasM_append_iff, hasM_pass, true_or, or_true])
    all_goals simp (config := {decide := true}) only [hasM_iff, true_or, or_true]

theorem delayBase_Y (p : Bool) :
    'Y' ∈ (Tile.Construction.Passes.Tdm.ComponentOrient.delayBase p).toList := by
  obtain ⟨tail,hs⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.delay_name_head
      Tile.Construction.Passes.Delay.Control.initial
  have hy : 'Y' ∈ ("DLY." : String).toList := by decide
  dsimp only [Tile.Construction.Passes.Tdm.ComponentOrient.delayBase,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Delay.Control.sourceStateName]
  rw [hs]
  simp only [String.toList_append, List.mem_append]
  tauto

theorem tdm_route_hit_proof (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (p : Bool)
    (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'M' ∈ (spellTM j mu p l).toList ∨ 'Y' ∈ (spellTM j mu p l).toList := by
  cases l
  case missing => exact (hl : False).elim
  case shear a n =>
    have ih : 'M' ∈ (spellTM j mu p a).toList ∨ 'Y' ∈ (spellTM j mu p a).toList := by
      exact tdm_route_hit_proof j mu p a
          (Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear hl)
    dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
    simp only [String.toList_append, List.mem_append]
    tauto
  case launch =>
    by_cases hj : j.val < 2
    · left
      change 'M' ∈ (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p).toList
      dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
      rw [dif_pos hj]
      exact hasM_mem (tdm_base_M ⟨j.val+1,by omega⟩ mu (!p) false (.lo false 3) trivial)
    · right
      rw [Tile.Construction.Passes.Tdm.ComponentOrient.final_launch j mu p hj, String.toList_append]
      exact List.mem_append_left _ (delayBase_Y p)
  all_goals
    left
    apply hasM_mem
    dsimp only [spellTM, Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westIn,
          Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
          Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
      Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
      Tile.Construction.Passes.Tdm.RouteFamily.keyed, Tile.Construction.Passes.Tdm.Core.modeSpell]
    simp only [hasM_append_iff, hasM_key, true_or, or_true]
termination_by l

end Tile.Construction.Passes.Tdm.CrossOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.CrossOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab) in
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy) in
open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm) in
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord in
theorem solution :
    ∀ (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (p : Bool)
    (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l),
    'M' ∈ (spellTM j mu p l).toList ∨ 'Y' ∈ (spellTM j mu p l).toList :=
  @Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit_proof
end
