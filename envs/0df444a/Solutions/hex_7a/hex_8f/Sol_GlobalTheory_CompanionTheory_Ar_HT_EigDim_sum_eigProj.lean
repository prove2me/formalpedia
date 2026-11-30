-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.EigDim.sum_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:37.620242+00:00
-- url     : https://prove2.me/submissions/0e1a83d0-66a0-4f3e-a905-0ba72bfbda10

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Theorems.hex_48.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_HT_EigDim_sum_embedding_dualInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.EigDim
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.EigDim
theorem _root_.solution [IsAlgClosed K] [CharZero K] (ρ : 𝓞 E →+* Module.End K V) :
    ∑ σ : E →+* K, eigProj ρ σ = 1 := by
  unfold eigProj
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_embedding_dualInt]
  conv_rhs => rw [← map_one ρ, ← (RingOfIntegers.basis E).sum_repr 1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, Int.cast_smul_eq_zsmul]
end GlobalTheory.CompanionTheory.Ar.HT.EigDim
