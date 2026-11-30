-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.repr_mem_span_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:29.162956+00:00
-- url     : https://prove2.me/submissions/0d392ffb-c526-4e2b-b613-1dada8e38a49

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_79.hex_f9.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOver_equiv_natCast
import Theorems.hex_d0.hex_5d.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_natCast_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {x : Gamma p ι} {m : ℕ}
    (hx : x ∈ span {(p : Gamma p ι) ^ m}) (j : Fin (ramIdx p hϖ)) :
    WittOver.equiv p ι ((gammaBasis p ι hϖ).repr x j) ∈ span {(p : WittVector p L) ^ m} := by
  obtain ⟨z, rfl⟩ := mem_span_singleton'.1 hx
  rw [mul_comm, repr_natCast_pow_mul p ι hϖ, map_mul, map_pow, wittOver_equiv_natCast]
  exact mem_span_singleton.2 ⟨_, rfl⟩
end GroundTheory.PAdicHodge.ExtRobba
