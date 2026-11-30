-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.eq_zero_of_natCast_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:44:39.644055+00:00
-- url     : https://prove2.me/submissions/c6f71bfd-e4ff-44e2-acf5-3eb045df2006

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
theorem _root_.solution {x : Gamma p ι} (hx : (p : Gamma p ι) * x = 0) : x = 0 := by
  apply (gammaBasis p ι hϖ).repr.injective
  ext j
  have h := congrArg (fun z => (gammaBasis p ι hϖ).repr z j) hx
  rw [← pow_one (p : Gamma p ι), repr_natCast_pow_mul p ι hϖ, pow_one, map_zero, Finsupp.zero_apply] at h
  rw [map_zero, Finsupp.zero_apply]
  apply (WittOver.equiv p ι).injective
  have h2 := congrArg (WittOver.equiv p ι) h
  rw [map_mul, wittOver_equiv_natCast, map_zero] at h2
  rw [map_zero]
  exact (mul_eq_zero.1 h2).resolve_left (WittVector.p_nonzero p L)
end GroundTheory.PAdicHodge.ExtRobba
