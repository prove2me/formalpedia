-- Prove2me | solution 1 for UpperTheory.Esk.KernelSeriesConvergence.Kap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:32:57.538161+00:00
-- url     : https://prove2.me/submissions/b1422c40-e99c-402b-8dac-05bf71691d68

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_ae.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
import Theorems.hex_aa.hex_34.Thm_UpperTheory_Esk_KernelSeriesConvergence_kap_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelSeriesConvergence
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]
namespace UpperTheory.Esk.KernelSeriesConvergence
theorem _root_.solution (k : I → ℕ) (z w : X I) : 0 ≤ Kap k z w :=
  Finset.prod_nonneg fun v _ => Real.rpow_nonneg (kap_nonneg _ _) _
end UpperTheory.Esk.KernelSeriesConvergence
