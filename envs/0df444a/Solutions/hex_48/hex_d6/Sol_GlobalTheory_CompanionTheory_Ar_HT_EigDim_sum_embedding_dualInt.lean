-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.EigDim.sum_embedding_dualInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:23:25.211254+00:00
-- url     : https://prove2.me/submissions/ba1d9f7c-10d5-4605-a66f-f2967819aca4

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Theorems.hex_d6.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_repr_eq_trace
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.EigDim
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.EigDim
theorem _root_.solution [IsAlgClosed K] [CharZero K]
    (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ∑ σ : E →+* K, σ (dualInt E k) = (((RingOfIntegers.basis E).repr 1 k : ℤ) : K) := by
  have h1 : ∑ σ : E →+* K, σ (dualInt E k) = ∑ σ : E →ₐ[ℚ] K, σ (dualInt E k) :=
    Fintype.sum_equiv (RingHom.equivRatAlgHom E K) _ _ fun _ => rfl
  have h2 := repr_eq_trace (E := E) 1 k
  rw [h1, ← trace_eq_sum_embeddings (E := K) (K := ℚ) (L := E)]
  have h3 : ((1 : 𝓞 E) : E) = 1 := map_one (algebraMap (𝓞 E) E)
  rw [h3, mul_one] at h2
  rw [← h2]
  simp
end GlobalTheory.CompanionTheory.Ar.HT.EigDim
