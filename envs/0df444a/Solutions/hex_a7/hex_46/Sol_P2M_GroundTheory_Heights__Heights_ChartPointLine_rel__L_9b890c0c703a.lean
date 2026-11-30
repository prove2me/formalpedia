-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartPointLine_rel__L_9b890c0c703a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:12:26.246705+00:00
-- url     : https://prove2.me/submissions/9a1161aa-5184-4fd6-ad62-850c209fce01

import Mathlib
import Definitions.hex_7b.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfFreeParAlgIndep
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
import Definitions.hex_50.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartPointSeparable
import Theorems.hex_fd.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ChartPointLine_uL_ne_zero_62225b84ab1b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ChartPointLine
namespace GroundTheory.Heights₂.Heights.ChartPointLine
theorem _root_.solution : ∀ i : Fin 1, ∑ m, algebraMap KL KL (uL (i, m)) * ηL m = 0 := by
  intro i
  fin_cases i
  simp only [Fin.sum_univ_two, Algebra.algebraMap_self, RingHom.id_apply, ηL]
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one]
  field_simp [uL_ne_zero (0, 0)]
  ring
end GroundTheory.Heights₂.Heights.ChartPointLine
