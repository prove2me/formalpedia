-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.qIter_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:46.79006+00:00
-- url     : https://prove2.me/submissions/66a3e2bb-59c5-4a5a-bb58-8b24117f15d0

import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} :
    ∀ (j : ℕ) (τ : MRep k (n + j)), Function.Surjective (qIter k ψ j τ)
  | 0, _ => Function.surjective_id
  | j + 1, τ => (solution ψ j (MRep.phiM k ψ τ)).comp (Submodule.mkQ_surjective _)
end PositivityTheory.RgUd.Form.U.Asm
