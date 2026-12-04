-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ThmBChain5.remainingFactsLocal_of_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:01.299284+00:00
-- url     : https://prove2.me/submissions/0756374f-beff-4c36-86ca-9c75cb2c1f6e

import Mathlib
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocNorm
import Definitions.hex_8b.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RemainingFactsLocalOfChoice
import Theorems.hex_e0.hex_8c.Thm_Formalism_L2_SG_Pf_LocNorm_locNormPK_of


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.BDat Formalism.L2.SG.Pf.ThmBChain Formalism.L2.SG.Pf.OOCore3 Formalism.L2.SG.Pf.LocNorm
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThmBChain5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.ThmBChain5
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
    {ν : X.B.I.Ginf → Measure X.B.I.Ginf} {C1 Cn Ire : ℝ} (h : AmplitudeBoundsForChoice large₂ Y u u' ν C1 Cn Ire) :
    LocalAmplitudeBounds large₂ Y u u' ν C1 Cn Ire := by
  obtain ⟨hIre, θ, C, hB, h0, hw, hl, ⟨νl, hQ, hU, hM⟩, hK, hW, hN⟩ := h
  exact ⟨hIre, θ, C, hB, h0, hw, hl, ⟨νl, hQ, locNormPK_of Y u u' C hB large₂ C1 νl hU hM hK hW⟩, hN⟩
end Formalism.L2.SG.Pf.ThmBChain5
