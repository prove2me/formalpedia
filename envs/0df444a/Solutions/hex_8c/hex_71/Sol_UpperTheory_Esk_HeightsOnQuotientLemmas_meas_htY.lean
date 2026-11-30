-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.meas_htY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:51.404866+00:00
-- url     : https://prove2.me/submissions/c7ecb1bd-da2e-4bf6-8080-59fc38ac87b0

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_6d.hex_2c.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_ht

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (s : Fin 2 → F) : Measurable (D.HtY s) := by
  have := hA.cO
  exact measurable_from_prod_countable_right fun ω => meas_ht D s (D.rep ω)
end UpperTheory.Esk.HeightsOnQuotientLemmas
