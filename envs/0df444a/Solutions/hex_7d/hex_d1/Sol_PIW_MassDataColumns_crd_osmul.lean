-- Prove2me | solution 1 for PIW.MassDataColumns.crd_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:27:57.172905+00:00
-- url     : https://prove2.me/submissions/d57e27be-16ab-402b-b6d7-76d813824c75

import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero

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
variable (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (c : p.1.adicCompletionIntegers X.B.I.F) (v : Fin X.B.I.n → TpX X p) :
    crd X p θ Q (c • v) = (c : FpX X p) • crd X p θ Q v := by
  have hcv : c • v = (c : FpX X p) • v := by
    first
      | rfl
      | exact (algebraMap_smul (FpX X p) c v).symm
  rw [hcv]
  unfold crd
  rw [map_smul]
  exact Matrix.mulVec_smul _ _ _
end PIW.MassDataColumns
