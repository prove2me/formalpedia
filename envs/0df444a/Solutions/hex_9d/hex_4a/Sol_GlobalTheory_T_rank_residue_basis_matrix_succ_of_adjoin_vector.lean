-- Prove2me | solution 1 for GlobalTheory.T.rank_residue_basis_matrix_succ_of_adjoin_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:31:49.355837+00:00
-- url     : https://prove2.me/submissions/3c039d39-41ec-4d52-a968-23199f2b955a

import Mathlib
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVector
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVectorStatement
import Theorems.hex_88.hex_f1.Thm_GlobalTheory_rank_residue_succ_of_adjoin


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (n : ℕ) (ϖ : O) (Ac As : Matrix (Fin n) (Fin n) O) (x : Fin n → O), Irreducible ϖ → (∀ y : Fin n → O, ∃ u, Ac *ᵥ u = fun a => ϖ * y a) → (∀ w, ∃ u c, As *ᵥ w = Ac *ᵥ u + fun a => c * x a) → (∃ w, As *ᵥ w = x) → (∀ u, ∃ w, As *ᵥ w = Ac *ᵥ u) → (¬ ∃ u, Ac *ᵥ u = x) → (As.map (residue O)).rank = (Ac.map (residue O)).rank + 1 := by
  first | exact @GlobalTheory.rank_residue_succ_of_adjoin | exact GlobalTheory.rank_residue_succ_of_adjoin | (intros; apply GlobalTheory.rank_residue_succ_of_adjoin <;> assumption)
end _root_.GlobalTheory.T
