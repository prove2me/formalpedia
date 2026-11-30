-- Prove2me | solution 1 for PIW.MassDataColumns.lat_of_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:54.419126+00:00
-- url     : https://prove2.me/submissions/03ba9dae-caf7-4ef5-b2be-b03489c30a08

import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
import Theorems.hex_68.hex_c3.Thm_PIW_MassDataColumns_reindex_inv_mulVec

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
theorem _root_.solution (hL : LatBasis X p θ (reindex₂ X p Q)) (v : Fin X.B.I.n → TpX X p)
    (h2 : pr2 θ v = 0) (h1 : ∀ s, crd X p θ Q v s ∈ p.1.adicCompletionIntegers X.B.I.F) :
    v ∈ latLoc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by
  refine (hL v).mpr ⟨fun i => ?_, ?_⟩
  · have h := h1 ((idxEquiv X) i)
    rw [reindex_inv_mulVec, Function.comp_apply]
    exact h
  · intro i
    have hz : (fun j => th2 X p θ (v j)) = 0 := h2
    rw [hz, Matrix.mulVec_zero]
    exact zero_mem _
end PIW.MassDataColumns
