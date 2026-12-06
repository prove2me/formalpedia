-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:51:06.236255+00:00
-- url     : https://prove2.me/submissions/00ee7b7c-5566-4708-b542-198482532f1f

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

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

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

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN shearN_form)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem ns_of_canon (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    ∃ j p b l, NS l ∧ (γ = .rdr j p l ∨ γ = .prv j p b l) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · refine ⟨j, p, false, l, ?_, Or.inl rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl)
  · refine ⟨j, p, b, l, ?_, Or.inr rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl) |
      exact absurd hs (Bool.eq_false_iff.mp rfl)

theorem shearM_toList (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) (k : ℕ) :
    (spellGM jm μ (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdm,".toList ++ ((spellGM jm μ (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellGM, spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
  simp

end Tile.Construction.Passes.Tdm.LabelDir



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

theorem tdm_station_M_proof (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : GLab) (hg : CanonN gamma = true) : 'M' ∈ (spellGM j mu gamma).toList := by
  have hb (gamma : GLab) (hg : CanonN gamma = true) (hs : NSN gamma = true) :
      'M' ∈ (spellGM j mu gamma).toList := by
    obtain ⟨jN,p,b,l,hl,rfl | rfl⟩ := Tile.Construction.Passes.Tdm.LabelDir.ns_of_canon gamma hg hs
    · exact hasM_mem (tdm_base_M j mu p false l hl)
    · exact hasM_mem (tdm_base_M j mu p b l hl)
  cases hs : NSN gamma
  · obtain ⟨jN,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form hs
    have hbase : CanonN (.prv jN p b l) = true ∧ NSN (.prv jN p b l) = true := by
      cases l <;> simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    rw [Tile.Construction.Passes.Tdm.LabelDir.shearM_toList]
    exact List.mem_append_right _ (List.mem_append_left _ (hb _ hbase.1 hbase.2))
  · exact hb gamma hg hs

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
    ∀ (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : GLab) (hg : CanonN gamma = true),
    'M' ∈ (spellGM j mu gamma).toList :=
  @Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M_proof
end
