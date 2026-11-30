-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.exists_supNorm_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:10:42.044131+00:00
-- url     : https://prove2.me/submissions/005d0dce-d306-4e15-a8be-e1a930a4f10f

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Theorems.hex_92.hex_6c.Thm_GlobalTheory_GroupLikeDerivation_norm_le_of_mem_span
import Theorems.hex_a8.hex_8e.Thm_GlobalTheory_GroupLikeDerivation_le_supNorm
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_GroupLikeDerivation_supNorm_le
import Theorems.hex_b8.hex_55.Thm_GlobalTheory_GroupLikeDerivation_supNorm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution [Module.Finite ↥(intO C) M] [Coalgebra ↥(intO C) M]
    [IsCocomm ↥(intO C) M] {y : WithConv (M →ₗ[↥(intO C)] C)} (hy : IsIntegral ↥(intO C) y) :
    ∃ K : ℝ, ∀ k : ℕ, supNorm (y ^ k) ≤ K := by
  obtain ⟨s, hs⟩ := hy.fg_adjoin_singleton
  refine ⟨∑ f ∈ s, supNorm f, fun k => supNorm_le fun m => ?_⟩
  have hk : y ^ k ∈ Submodule.span ↥(intO C) (s : Set (WithConv (M →ₗ[↥(intO C)] C))) := by
    rw [hs]
    exact pow_mem (Algebra.self_mem_adjoin_singleton _ y) k
  let ev : WithConv (M →ₗ[↥(intO C)] C) →ₗ[↥(intO C)] C :=
    { toFun := fun f => f.ofConv m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact norm_le_of_mem_span ev (Finset.sum_nonneg fun _ _ => supNorm_nonneg _)
    (fun f hf => (le_supNorm f m).trans
      (Finset.single_le_sum (f := fun f => supNorm f) (fun _ _ => supNorm_nonneg _) hf)) hk
end GlobalTheory.GroupLikeDerivation
