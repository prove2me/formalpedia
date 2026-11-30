-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:00.720911+00:00
-- url     : https://prove2.me/submissions/2303e951-2c39-4235-918f-45dc43a997f6

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace GramDetSandwich
theorem _root_.solution {k : ℕ} (t : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) :
    ((t : ℂ) • X).det.re = t ^ k * X.det.re := by
  rw [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
end GramDetSandwich
end GroundTheory.Heights₂.Heights.NineStatements
