-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PairValG.vRdef_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:16.497461+00:00
-- url     : https://prove2.me/submissions/601e24e2-a9a4-4f33-bf12-fc2a6b1c7161

import Mathlib
import Definitions.hex_c0.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_Development
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_InvMulMemOfScaledEntriesCongr
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_89.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_VolumeIndexRepresentationOfData
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Theorems.hex_e6.hex_8f.Thm_Formalism_L2_SG_Pf_PairValG_gval_eq_G
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_SG_Pf_PairValG_atPt_of_normRep
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_fb.hex_bb.Thm_Formalism_L2_SG_Pf_cell_point_unique_of_term_fun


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PairValG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.PairValG
theorem _root_.solution (hV : Formalism.L2.SG.Pf.RelativeIndexFlags.VolumeIndexRepresentationNonzero D u u' F0 what₂) (hrows : IsRowReps D F0 what₂)
    (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hAg : ∀ p, Formalism.MainNotions.S.LocalSplitGroups.Agree δ M p) (t : Term D u u' F0 what₂) (w : Point D.host.E (D.R.rS + 1))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : MatR D) (hr : t.relevant) (hg : t.generic)
    (hN : NormRep t w F' L U) (hG : Gval (lf D F0) F' ≠ 0) :
    vRdef D u u' F0 what₂ δ M t = volIdx D u u' F0 what₂ δ M t w F' L := by
  have hex : t.relevant ∧ t.generic ∧
      ∃ x : Point D.host.E (D.R.rS + 1) × LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) × MatR D × MatR D,
        NormRep t x.1 x.2.1 x.2.2.1 x.2.2.2 := ⟨hr, hg, ⟨(w, F', L, U), hN⟩⟩
  unfold vRdef
  rw [dif_pos hex]
  have hx := hex.2.2.choose_spec
  set x := hex.2.2.choose with hxdef
  have hGx : Gval (lf D F0) x.2.1 ≠ 0 := by
    rw [gval_eq_G hrows hx.1, ← gval_eq_G hrows hN.1]; exact hG
  have hw : x.1 = w := cell_point_unique_of_term_fun (Formalism.L2.SG.Closed.TermFun_holds D u u') hrows t x.1 w
    (atPt_of_normRep hx hGx) (atPt_of_normRep hN hG)
  have hx' : NormRep t w x.2.1 x.2.2.1 x.2.2.2 := hw ▸ hx
  have e1 : volIdx D u u' F0 what₂ δ M t x.1 x.2.1 x.2.2.1 = volIdx D u u' F0 what₂ δ M t w x.2.1 x.2.2.1 := by rw [hw]
  rw [e1]
  exact hV δ M hAg t w x.2.1 F' x.2.2.1 x.2.2.2 L U hr hg hx' hGx hN hG
end Formalism.L2.SG.Pf.PairValG
