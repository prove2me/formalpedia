-- Prove2me | solution 1 for PIW.MassDataColumns.reindex_inv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:47.690527+00:00
-- url     : https://prove2.me/submissions/e621a56b-20f9-4a65-a57d-8510a880758b

import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec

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
theorem _root_.solution (w : Fin X.B.I.n → FpX X p) :
    ((reindex₂ X p Q)⁻¹ : GL (Fin X.B.I.n) (FpX X p)) *ᵥ w =
      (((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *ᵥ
        (w ∘ (idxEquiv X).symm)) ∘ (idxEquiv X) := by
  unfold reindex₂
  show (Matrix.reindexAlgEquiv (FpX X p) (FpX X p) (idxEquiv X).symm
    ((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p))) *ᵥ w = _
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mulVec_equiv]
end PIW.MassDataColumns
