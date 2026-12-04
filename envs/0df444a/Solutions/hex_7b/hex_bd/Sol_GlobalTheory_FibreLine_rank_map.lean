-- Prove2me | solution 1 for GlobalTheory.FibreLine.rank_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:47:33.408547+00:00
-- url     : https://prove2.me/submissions/be48538d-8c53-48f4-a068-ec71f84c9f86

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_02.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLine
import Theorems.hex_db.hex_03.Thm_GlobalTheory_WachPlace_rank_of_mul_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibreLine
namespace GlobalTheory.FibreLine
theorem _root_.solution {O F : Type} [CommRing O] [Field F] (f : O →+* F) {a b : ℕ} (A : Matrix (Fin a) (Fin b) O)
    (B : Matrix (Fin b) (Fin a) O) (h : A * B = 1) : (A.map f).rank = a ∧ (B.map f).rank = a :=
  rank_of_mul_eq_one _ _ (by rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)])
end GlobalTheory.FibreLine
