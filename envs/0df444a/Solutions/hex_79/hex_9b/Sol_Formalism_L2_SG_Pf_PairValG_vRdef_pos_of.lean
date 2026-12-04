-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PairValG.vRdef_pos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:10.12956+00:00
-- url     : https://prove2.me/submissions/2772366b-95ea-40e2-bea2-c6861268a844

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
theorem _root_.solution (hFin : Formalism.L2.SG.Pf.RelativeIndexFlags.VolIdxFinP D u u' F0 what₂) (hrows : IsRowReps D F0 what₂)
    (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hAg : ∀ p, Formalism.MainNotions.S.LocalSplitGroups.Agree δ M p) (t : Term D u u' F0 what₂) (hG : t.G ≠ 0) :
    0 < vRdef D u u' F0 what₂ δ M t := by
  unfold vRdef
  split_ifs with h
  · have hx := h.2.2.choose_spec
    have hGx : Gval (lf D F0) h.2.2.choose.2.1 ≠ 0 := by rw [gval_eq_G hrows hx.1]; exact hG
    obtain ⟨h1, h2⟩ := hFin δ M hAg t _ _ _ _ h.1 h.2.1 hx hGx
    unfold volIdx
    exact div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h1)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero h2))
  · exact one_pos
end Formalism.L2.SG.Pf.PairValG
