-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.mem_Dinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:58.462867+00:00
-- url     : https://prove2.me/submissions/d0ffe3f5-3400-4f5f-b39b-f8203e1c69a6

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Module
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
variable {F G B : Type} [Field F] [Group G] [AddCommGroup B] [Module F B] (σ : G → End F B) (ψ : End F B)
  {L : Type} [Field L] [Algebra F L] {V : Type} [AddCommGroup V] [Module L V] [Module F V] [IsScalarTower F L V]
namespace UpperTheory.Gal.crystallineComparison
theorem _root_.solution {ρ : Representation L G V} {x : V ⊗[F] B} :
    x ∈ Dinv σ ρ ↔ ∀ g, AlgebraTensorModule.map (ρ g) (σ g) x = x := by
  simp [Dinv, Submodule.mem_iInf, sub_eq_zero]
end UpperTheory.Gal.crystallineComparison
