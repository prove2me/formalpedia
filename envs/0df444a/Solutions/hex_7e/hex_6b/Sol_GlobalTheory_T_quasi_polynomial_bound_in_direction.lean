-- Prove2me | solution 1 for GlobalTheory.T.quasi_polynomial_bound_in_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:00.927698+00:00
-- url     : https://prove2.me/submissions/a26af6e0-f75d-4114-af22-56d13a52cefe

import Mathlib
import Definitions.hex_c7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPolynomialBoundInDirection
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPolynomialBoundInDirectionStatement
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_CovHt_qPolBd_onObj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ A T _ _ => ∀ c, (T.F c).QPolBd A.dir := by
  first | exact @GlobalTheory.CovHt.qPolBd_onObj | exact GlobalTheory.CovHt.qPolBd_onObj | (intros; apply GlobalTheory.CovHt.qPolBd_onObj <;> assumption)
end _root_.GlobalTheory.T
