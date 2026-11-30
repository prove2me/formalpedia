-- Prove2me | solution 1 for GlobalTheory.CompletedLattice.moves_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:13.743929+00:00
-- url     : https://prove2.me/submissions/8372c6c8-4c9f-45e4-bf3e-1b5344148822

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_29.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleStrongApproxModAdelicIdeal
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_c6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticeProperties
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_NormSum_exists_lattice_of_adelic_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.CompletedLattice
variable (D : D7)
namespace GlobalTheory.CompletedLattice
theorem _root_.solution (N : ℕ) : Moves D ((1 : GA D N) : GL (Fin N) (AE D)) (stdL D N) := by
  obtain ⟨Lt, h1, h2, -⟩ := GlobalTheory.NormSum.exists_lattice_of_adelic_point D N
  rw [← h2]
  exact (h1 1).1
end GlobalTheory.CompletedLattice
