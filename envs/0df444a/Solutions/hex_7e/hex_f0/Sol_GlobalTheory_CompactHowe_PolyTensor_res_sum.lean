-- Prove2me | solution 1 for GlobalTheory.CompactHowe.PolyTensor.res_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:22.583897+00:00
-- url     : https://prove2.me/submissions/399cefa0-71b9-4529-9c62-38308987f0f4

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantPiTensorPolynomialBilinear
import Theorems.hex_24.hex_c6.Thm_GlobalTheory_CompactHowe_PolyTensor_sum_mapDomain_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.PolyTensor
open MvPolynomial
variable {ι σ : Type} [Fintype ι]
namespace GlobalTheory.CompactHowe.PolyTensor
theorem _root_.solution (a : ι → σ →₀ ℕ) : res (∑ i, Finsupp.mapDomain (Prod.mk i) (a i)) = a := by
  funext j
  ext s
  exact sum_mapDomain_apply a j s
end GlobalTheory.CompactHowe.PolyTensor
