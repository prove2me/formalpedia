-- Prove2me | solution 1 for GlobalTheory.AdIsom.transport_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:30.813952+00:00
-- url     : https://prove2.me/submissions/cb54286b-bbb9-4be5-b49c-d3126afb41fb

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdIsom
theorem _root_.solution (S : Subring A) (σ : A →+* A) {m k : ℕ} (h : m = k) (n : ℕ) (J : Matrix (Fin m) (Fin m) A)
    (J' : Matrix (Fin k) (Fin k) A) (β : GL (Fin m) A) (β' : GL (Fin k) A) (h1 : cT σ β.val * J * β.val = 1)
    (h2 : cT σ β'.val * J' * β'.val = 1) :
    ∃ x : Matrix (Fin k) (Fin m) A, Function.Bijective (x.mulVec : (Fin m → A) → (Fin k → A)) ∧
      (∀ a b, hform σ J' (x *ᵥ b) (x *ᵥ a) = hform σ J b a) ∧
      (∀ a, (∀ i, ((β⁻¹).val *ᵥ a) i ∈ S) ↔ ∀ i, ((β'⁻¹).val *ᵥ (x *ᵥ a)) i ∈ S) ∧
      x * (β.val * idM A m n) = β'.val * idM A k n := by
  subst h
  have key : ∀ (J : Matrix (Fin m) (Fin m) A) (β : GL (Fin m) A), cT σ β.val * J * β.val = 1 → ∀ a b,
      hform σ J b a = hform σ 1 ((β⁻¹).val *ᵥ b) ((β⁻¹).val *ᵥ a) := by
    intro J β h a b
    rw [← h, ← Formalism.UG.P.hform_mulVec, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, one_mulVec]
  have e : ∀ a, (β'⁻¹).val *ᵥ ((β' * β⁻¹).val *ᵥ a) = (β⁻¹).val *ᵥ a := fun a => by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left]
  refine ⟨(β' * β⁻¹).val, ⟨Matrix.mulVec_injective_of_isUnit (Units.isUnit _),
    Matrix.mulVec_surjective_iff_isUnit.2 (Units.isUnit _)⟩, fun a b => ?_, fun a => by rw [e], ?_⟩
  · rw [key J' β' h2, key J β h1, e, e]
  · rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]
end GlobalTheory.AdIsom
