-- Prove2me | solution 1 for PIW.MassDataColumns.unipotent_fixes_basisVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:32.702014+00:00
-- url     : https://prove2.me/submissions/174c67c2-58c3-4b5f-a7d5-6a1c8fa7e9e8

import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Theorems.hex_bf.hex_e2.Thm_PIW_MassDataColumns_vecV_fmat
import Theorems.hex_96.hex_3d.Thm_PIW_MassDataColumns_vecV_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (b : Fin D.R.rS) :
    ((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (xuP X hb u p) : GL (Fin X.B.I.n) (TpX X p)) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
        ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.eX b)) =
      ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.eX b)) := by
  have h1 := vecV_fmat X hb p (X.xu u) (Formalism.L2.SG.HidaSetting.incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX b)))
  rw [(X.xu_fix u b).1, vecV_incl] at h1
  exact h1.symm
end PIW.MassDataColumns
