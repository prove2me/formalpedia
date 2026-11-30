-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.exists_gammaPi_pow_ramIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:22:48.850545+00:00
-- url     : https://prove2.me/submissions/153f3cb8-a933-4f14-ae45-4e683d505ea3

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_5e.hex_cb.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPi_eq
import Theorems.hex_22.hex_69.Thm_GroundTheory_PAdicHodge_ExtRobba_natCast_eq_tmul_right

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
theorem _root_.solution :
    ∃ v : (Gamma p ι)ˣ, gammaPi p ι ϖ ^ ramIdx p hϖ = (p : Gamma p ι) * v := by
  obtain ⟨u, hu⟩ := exists_unit_natCast_prime_eq p hϖ
  refine ⟨Units.map (gammaOfInt p ι).toMonoidHom u⁻¹, ?_⟩
  rw [gammaPi_eq, Algebra.TensorProduct.tmul_pow, one_pow, natCast_eq_tmul_right,
    Units.coe_map]
  change _ = _ * (gammaOfInt p ι) _
  rw [gammaOfInt_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hu, mul_assoc, Units.mul_inv,
    mul_one]
end GroundTheory.PAdicHodge.ExtRobba
