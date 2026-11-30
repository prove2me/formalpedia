-- Prove2me | solution 1 for GlobalTheory.existsUnique_isCoaction_of_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:24.318467+00:00
-- url     : https://prove2.me/submissions/6961ec8e-d97a-4091-b38d-6564476eb4da

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer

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
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
variable [Coalgebra R C]
namespace GlobalTheory
theorem _root_.solution [Module.Finite R C] [Module.Projective R C]
    [Module (CartierDual R C) M] [IsScalarTower R (CartierDual R C) M] :
    ∃! ρ : M →ₗ[R] M ⊗[R] C, IsCoaction ρ ∧
      ∀ (w : CartierDual R C) (m : M), dualContraction ρ w m = w • m := by
  let θ : CartierDual R C →ₐ[R] Module.End R M := Algebra.lsmul R R M
  refine ⟨((coactionEquivDualAction R C M).symm θ).1,
    ⟨((coactionEquivDualAction R C M).symm θ).2, fun w m =>
      congr($((coactionEquivDualAction R C M).apply_symm_apply θ) w m)⟩, fun ρ hρ => ?_⟩
  have : coactionEquivDualAction R C M ⟨ρ, hρ.1⟩ = θ :=
    AlgHom.ext fun w => LinearMap.ext fun m => hρ.2 w m
  rw [← this, Equiv.symm_apply_apply]
end GlobalTheory
