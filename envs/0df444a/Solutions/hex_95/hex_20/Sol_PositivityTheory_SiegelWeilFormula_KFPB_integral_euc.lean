-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFPB.integral_euc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:19:10.580243+00:00
-- url     : https://prove2.me/submissions/ba9f1738-bf80-4a86-987c-182a60ae0119

import Mathlib
import Definitions.hex_c6.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntgPowQuad
import Definitions.hex_f3.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_IntegrablePolyGauss
import Theorems.hex_19.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_eq
import Theorems.hex_f5.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_zero
import Theorems.hex_18.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_KLI_intg_pow_quad
import Theorems.hex_bc.hex_12.Thm_PositivityTheory_SiegelWeilFormula_KLI_pk_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped FourierTransform
open MeasureTheory Complex MvPolynomial
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFPB
open PositivityTheory.SiegelWeilFormula.KLI (J pk J_eq J_zero intg_pow_quad pk_deg)
variable {ι : Type} [Fintype ι]
namespace PositivityTheory.SiegelWeilFormula.KFPB
theorem _root_.solution (g : EuclideanSpace ℝ ι → ℂ) :
    ∫ η, g η = ∫ x : ι → ℝ, g (WithLp.toLp 2 x) := by
  have h := (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding g
  rw [← h]
end PositivityTheory.SiegelWeilFormula.KFPB
