-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.denom_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:27:50.711588+00:00
-- url     : https://prove2.me/submissions/d52fb99b-fc2d-487c-990b-7d3934400bd0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_0f.hex_d2.Thm_GlobalTheory_NormSum_Expand_denom
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution {κ : Type} [Fintype κ] (f : κ → AE D) :
    ∃ n : ℕ, 0 < n ∧ ∀ k, (n : AE D) * f k ∈ OhE D := by
  choose n hn h using fun k => denom (f k)
  refine ⟨∏ k, n k, Finset.prod_pos fun k _ => hn k, fun k => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Nat.cast_mul, mul_right_comm]
  exact mul_mem (h k) (natCast_mem _ _)
end GlobalTheory.NormSum.Expand
