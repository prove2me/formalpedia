-- Prove2me | solution 1 for GlobalTheory.HeightCounting.finrank_eq_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:15.99899+00:00
-- url     : https://prove2.me/submissions/fb60b44f-fe97-4f09-b4f9-bda8b8718af7

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {Qp LL V B : Type} [Field Qp] [Field LL] [Algebra Qp LL] [AddCommGroup V] [Module LL V] [Module Qp V]
  [IsScalarTower Qp LL V] [AddCommGroup B] [Module Qp B]
namespace GlobalTheory.HeightCounting
theorem _root_.solution {M : Type} [AddCommGroup M] [Module LL M] (T : M ≃ₗ[LL] M) (S S' : Submodule LL M)
    (h : ∀ x, x ∈ S ↔ T x ∈ S') : finrank LL ↥S = finrank LL ↥S' := by
  have : S.map (T : M →ₗ[LL] M) = S' := by
    ext y
    rw [Submodule.mem_map_equiv, h, T.apply_symm_apply]
  rw [← this, LinearEquiv.finrank_map_eq]
end GlobalTheory.HeightCounting
