-- Prove2me | solution 1 for UpperTheory.GalC.Alg.cutM_tf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:24.640546+00:00
-- url     : https://prove2.me/submissions/09cf4d8e-c138-45c3-a445-6676552ec10a

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
omit hs [Fintype X]
namespace UpperTheory.GalC.Alg
theorem _root_.solution [Module.IsTorsionFree O M] : Module.IsTorsionFree O (cutM T act S) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c u h => ?_
  obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
  refine or_iff_not_imp_left.2 fun hc => ?_
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_outM] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_outM]
  intro f hf
  have := h f hf
  rw [map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left hc
end UpperTheory.GalC.Alg
