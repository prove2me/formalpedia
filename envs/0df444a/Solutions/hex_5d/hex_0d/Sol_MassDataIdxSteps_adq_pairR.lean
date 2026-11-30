-- Prove2me | solution 1 for MassDataIdxSteps.adq_pairR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:36.412136+00:00
-- url     : https://prove2.me/submissions/87ac5d17-057c-4f87-9e41-1d7e02cd635b

import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Theorems.hex_ea.hex_7e.Thm_MassDataIdxSteps_adq_hR_ratV
import Theorems.hex_ae.hex_ca.Thm_MassDataIdxSteps_pair1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (x y : Fin X.B.I.n → X.B.I.E) :
    crd2 X p θ Q (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) x) ⬝ᵥ crd1 X p θ Q (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) y) =
      (θ (inclR (FpX X p) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.hE X.B.I.cm.sig X.B.I.J x y))).1 := by
  rw [pair1 X p θ Q hθ, adq_hR_ratV]
end MassDataIdxSteps
