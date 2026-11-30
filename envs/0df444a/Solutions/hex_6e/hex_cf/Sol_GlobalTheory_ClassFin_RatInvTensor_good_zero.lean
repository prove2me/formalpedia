-- Prove2me | solution 1 for GlobalTheory.ClassFin.RatInvTensor.good_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:36:17.819084+00:00
-- url     : https://prove2.me/submissions/a5783a57-437a-4652-889d-520b3022ae1e

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperatorStatement
import Definitions.hex_a6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPolyStatement
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantFormEqSumInvariantTensorsStatement
import Definitions.hex_f8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariantsStatement
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalInvariantTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatInvTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ClassFin.RatInvTensor
theorem _root_.solution (Γ : Set (Matrix ι ι ℂ)) : Good Γ 0 :=
  ⟨∅, Set.finite_empty, fun _ h => h.elim, Subalgebra.zero_mem _⟩
end GlobalTheory.ClassFin.RatInvTensor
