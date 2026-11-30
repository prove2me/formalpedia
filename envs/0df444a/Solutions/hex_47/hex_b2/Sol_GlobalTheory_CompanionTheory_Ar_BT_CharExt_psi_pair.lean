-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharExt.psi_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:29:35.434586+00:00
-- url     : https://prove2.me/submissions/833d23e2-8d66-44a8-a479-188fe97a2050

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
theorem _root_.solution [FaithfulSMul R K] {A : Subalgebra R (T → R)} {d : R} (hd0 : d ≠ 0) (hd : ∀ f : T → R, d • f ∈ A)
    (l : Module.Dual R A) (f : T → R) (hf : f ∈ A) :
    ∑ t, psi (K := K) d hd l t * algebraMap R K (f t) = algebraMap R K (l ⟨f, hf⟩) := by
  classical
  have hdK : algebraMap R K d ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective R K).ne hd0
  have e : d • (⟨f, hf⟩ : A) = ∑ t, f t • (⟨d • Pi.single t 1, hd _⟩ : A) := by
    apply Subtype.ext
    funext s
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  have e2 := congrArg (fun a => algebraMap R K (l a)) e
  simp only [map_smul, map_sum, smul_eq_mul, map_mul] at e2
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eq_comm, ← mul_right_inj' hdK, e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp
end GlobalTheory.CompanionTheory.Ar.BT.CharExt
