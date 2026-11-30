-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.ext_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:07:32.684897+00:00
-- url     : https://prove2.me/submissions/fc398531-93fe-45bc-8bf7-91b98f54a22c

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution [Fintype ι] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V) (x : V) :
    letI := σ.toAlgebra; ext σ e b ((1 : ℂ) ⊗ₜ[K] x) = e x := by
  letI := σ.toAlgebra
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.map_smulₛₗ, TensorProduct.tmul_smul, ← algebraMap_smul ℂ, map_smul]
  congr 1
  rw [← Algebra.TensorProduct.basis_apply, ext, Module.Basis.constr_basis]
end GlobalTheory.Mem.DivModel
