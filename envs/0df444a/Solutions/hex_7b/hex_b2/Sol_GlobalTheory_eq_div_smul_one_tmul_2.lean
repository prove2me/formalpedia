-- Prove2me | solution 2 for GlobalTheory.eq_div_smul_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:29.332905+00:00
-- url     : https://prove2.me/submissions/b6b4ae75-535a-43ff-afb1-977b1d1d892f

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_8f.hex_3d.Thm_GlobalTheory_smul_eq_smul_one_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}
namespace GlobalTheory
theorem _root_.solution {K : Type*} [Field K] [Algebra R K] {ε : D →ₐ[R] R} {Λ : D}
    (hΛ : Λ ∈ (RingHom.ker ε).annihilator) (h0 : algebraMap R K (ε Λ) ≠ 0)
    {T : K ⊗[R] D} (hT : T ∈ (RingHom.ker (augmentationBaseChange K ε)).annihilator) :
    T = (augmentationBaseChange K ε T / algebraMap R K (ε Λ)) • (1 : K) ⊗ₜ[R] Λ := by
  rw [div_eq_inv_mul, mul_smul, ← smul_eq_smul_one_tmul hΛ hT, inv_smul_smul₀ h0]
end GlobalTheory
