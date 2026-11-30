-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:30.875846+00:00
-- url     : https://prove2.me/submissions/e2988e0d-672b-409c-b7f3-4c96cc91a060

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {k L M U I : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M] [Module k M] [AddCommGroup U]
    [Module k U] [Fintype I] [DecidableEq I] (b : Module.Basis I k M) (f : M →ₗ[k] U) (hf : Function.Injective f) :
    ∃ E : (I → L) →ₗ[L] L ⊗[k] U, Function.Injective E ∧ ∀ (T : M →ₗ[k] M) (S : U →ₗ[k] U), (∀ x, S (f x) = f (T x)) →
      ∀ v, S.baseChange L (E v) = E ((LinearMap.toMatrix b b T).map (algebraMap k L) *ᵥ v) := by
  let c := Algebra.TensorProduct.basis L b
  refine ⟨f.baseChange L ∘ₗ c.equivFun.symm.toLinearMap, ?_, fun T S h v => ?_⟩
  · exact (Module.Flat.lTensor_preserves_injective_linearMap (M := L) f hf).comp c.equivFun.symm.injective
  · have h1 : S ∘ₗ f = f ∘ₗ T := LinearMap.ext h
    have h2 : T.baseChange L (c.equivFun.symm v) = c.equivFun.symm ((LinearMap.toMatrix b b T).map (algebraMap k L) *ᵥ v) := by
      rw [← LinearMap.toMatrix_baseChange, LinearEquiv.eq_symm_apply, Module.Basis.equivFun_apply,
        ← LinearMap.toMatrix_mulVec_repr c c]
      exact congrArg _ (c.equivFun.apply_symm_apply v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h2, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1, LinearMap.baseChange_comp, LinearMap.comp_apply]
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
