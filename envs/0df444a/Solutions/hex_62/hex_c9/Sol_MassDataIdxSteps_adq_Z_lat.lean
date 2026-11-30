-- Prove2me | solution 1 for MassDataIdxSteps.adq_Z_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:36.180959+00:00
-- url     : https://prove2.me/submissions/a4c6e8b7-0987-48d1-a369-4fbda59c87f3

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Theorems.hex_64.hex_91.Thm_MassDataIdxSteps_adq_lat
import Theorems.hex_49.hex_c2.Thm_MassDataIdxSteps_adq_lat_of
import Theorems.hex_0b.hex_93.Thm_MassDataIdxSteps_adq_z_cong
import Theorems.hex_43.hex_0c.Thm_MassDataIdxSteps_colV_lat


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
include hb
namespace MassDataIdxSteps
theorem _root_.solution :
    adqZ X u p ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
  adq_lat_of (X := X) (p := p) _ _
    (adq_lat (X := X) (hb := hb) (u := u) (p := p) _ (colV_lat (X := X) (p := p) zI))
    (adq_z_cong (X := X) (hb := hb) (u := u) (p := p))
end MassDataIdxSteps
