-- Prove2me | solution 1 for GlobalTheory.DomainDens.matrixHolomorphicPartialDeriv_flatCoordinateMatrixBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:15.76834+00:00
-- url     : https://prove2.me/submissions/4a8b978f-2fa8-4ed9-9542-da91c88dd691

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_f2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CurvatureFormMatrixBoundedDomainModelMetricAtZer
import Theorems.hex_09.hex_85.Thm_GlobalTheory_DomainDens_flatCoordinateMatrixBlock_entry_eq_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial Filter Topology ComplexConjugate
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.DomainDens
variable {ι : Type} [Fintype ι] {p q n : ℕ} (h : Fintype.card (ι × Fin p × Fin q) = n) (τ : ι)
namespace GlobalTheory.DomainDens
theorem _root_.solution (x ξ : ReciprocityTheory.L2DbarEstimates.V n) : mdel (flatCoordinateMatrixBlock h τ) x ξ = flatCoordinateMatrixBlock h τ ξ := by
  ext i b
  rw [mdel_apply, flatCoordinateMatrixBlock_entry_eq_proj, del_eq_fderiv (ContinuousLinearMap.differentiableAt _),
    ContinuousLinearMap.fderiv]
  rfl
end GlobalTheory.DomainDens
