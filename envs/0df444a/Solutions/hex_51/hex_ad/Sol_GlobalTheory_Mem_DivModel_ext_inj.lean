-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.ext_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:34:46.923925+00:00
-- url     : https://prove2.me/submissions/9ea15e65-3a40-4ef9-9583-cac0851977c8

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage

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
theorem _root_.solution (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)
    (h : LinearIndependent ℂ (fun a => e (b a))) : Function.Injective (ext σ e b) := by
  letI := σ.toAlgebra
  exact Module.Basis.injective_constr_of_linearIndependent _ h
end GlobalTheory.Mem.DivModel
