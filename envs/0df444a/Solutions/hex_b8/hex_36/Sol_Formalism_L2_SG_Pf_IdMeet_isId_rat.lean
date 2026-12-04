-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.isId_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:46:18.997779+00:00
-- url     : https://prove2.me/submissions/3b8d2c60-45d9-4ac8-b4f5-3c6d7b473eca

import Definitions.hex_77.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetKey
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_eb.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetKeyPf
import Theorems.hex_3b.hex_29.Thm_Formalism_L2_SG_FourParts_isInS_mk
import Theorems.hex_a7.hex_70.Thm_Formalism_L2_SG_FourParts_isInS_of_isIdT
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_fe.hex_9a.Thm_PI_InSClassConstW_inSFun_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
  Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.SlabCoverPf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
    (t : GTerm X u u (X.Fu u) (X.Fu u) what₂ what₂) (ht : t.isId) :
    (∀ a : Fin D.R.rS, t.lin (X.eX a) - X.eX a ∈ Submodule.span D.host.E (X.eX '' {i | i.1 < a.1})) ∧
      t.lin (X.zu u) - X.zu u ∈ Submodule.span D.host.E (Set.range X.eX) := by
  have hin := Formalism.L2.SG.FourParts.isInS_of_isIdT ht
  have hS : Formalism.L2.SG.FourParts.InSF (lf D (X.Fu u)) t.frame :=
    (Formalism.L2.SG.FourParts.isInS_mk (Λ := t.lam) (F := lf D (X.Fu u))
      (P := Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u)
      (PI.InSClassConstW.inSFun_all _ _ _) ⟨t.frame, t.rep.2.2.2.2⟩).1 hin
  have hfr : t.frame.fl = mapFlag t.rep.1.2 t.rep.2.2.1 (lf D (X.Fu u)).fl := by
    show (mapLF t.rep.1.2 (lf D (X.Fu u))).fl = _
    unfold mapLF
    rw [dif_pos t.rep.2.2.1]
    try rfl
  refine ⟨fun a => ?_, ?_⟩
  · have h := hS.1 a
    have e1 : t.frame.fl.e a = t.lin (X.eX a) := by
      rw [hfr]
      show t.rep.1.2 ((X.Fu u).e a) = t.rep.1.2 (X.eX a)
      rw [X.Fu_e u]
    have e2 : (lf D (X.Fu u)).fl.e a = X.eX a := by
      show (X.Fu u).e a = _
      rw [X.Fu_e u]
    have e3 : Xflag (lf D (X.Fu u)) a.val = Submodule.span D.host.E ((X.Fu u).e '' {i | i.1 < a.1}) := rfl
    rw [e1, e2, e3, X.Fu_e u] at h
    exact h
  · have h := hS.2
    have e1 : t.frame.fl.z = t.lin (X.zu u) := by
      rw [hfr]
      show t.rep.1.2 ((X.Fu u).z) = t.rep.1.2 (X.zu u)
      rw [X.flagZVector u]
    have e2 : (lf D (X.Fu u)).fl.z = X.zu u := by
      show (X.Fu u).z = _
      rw [X.flagZVector u]
    have e3 : Xsp (lf D (X.Fu u)) = Submodule.span D.host.E (Set.range (X.Fu u).e) := rfl
    rw [e1, e2, e3, X.Fu_e u] at h
    exact h
end Formalism.L2.SG.Pf.IdMeet
