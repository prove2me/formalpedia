-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.repr_sum_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:09:04.728069+00:00
-- url     : https://prove2.me/submissions/1c644a95-2ed9-415d-9e5e-3875f294b833

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (a : Fin (ramIdx p hϖ) → WittOver p ι) (j : Fin (ramIdx p hϖ)) :
    (gammaBasis p ι hϖ).repr (∑ i, a i ⊗ₜ (ϖ ^ (i : ℕ))) j = a j := by
  have : ∑ i, a i ⊗ₜ (ϖ ^ (i : ℕ)) = ∑ i, a i • gammaBasis p ι hϖ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gammaBasis, Algebra.TensorProduct.basis_repr_symm_apply', cohenBasis_apply]
  rw [this, Module.Basis.repr_sum_self]
end GroundTheory.PAdicHodge.ExtRobba
