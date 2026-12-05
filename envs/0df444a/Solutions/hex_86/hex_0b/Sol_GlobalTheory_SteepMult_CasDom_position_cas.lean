-- Prove2me | solution 1 for GlobalTheory.SteepMult.CasDom.position_cas
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:23.158831+00:00
-- url     : https://prove2.me/submissions/e033c452-ce51-4425-a5a9-3f0bcbdd9ac1

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_SteepMult_CasDom_adCoeff_casimir
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
import Theorems.hex_96.hex_b2.Thm_P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
namespace GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem position_cas_of (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (x : (Fin 1 → NC R S) → W)
    (hC : ∀ z w : NC R S, ∑ a, ∑ b, (if sameBlock a b then
      ∑ y, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0) =
      if z = w then ((R + S : ℕ) : ℂ) else 0) :
    ∑ a, ∑ b, (if sameBlock a b then formT 1 B (factorOp 1 0 (Eab b a) x) (factorOp 1 0 (Eab b a) x) else 0) =
      ((R + S : ℕ) : ℂ) * formT 1 B x x := by
  classical
  set X : NC R S → W := fun z => x (fun _ => z) with hX
  have hu : ∀ (h : Fin 1 → NC R S) z, Function.update h (0 : Fin 1) z = fun _ => z := by
    intro h z; funext j; rw [Subsingleton.elim j 0]; simp
  have hx : ∀ h : Fin 1 → NC R S, x h = X (h 0) := by
    intro h; simp only [hX]; congr 1; funext j; rw [Subsingleton.elim j 0]
  have hsum : ∀ F : NC R S → ℂ, ∑ h : Fin 1 → NC R S, F (h 0) = ∑ y, F y := fun F =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (NC R S)) _ _ (fun h => rfl)
  have hform : ∀ Z : Mat R S, formT 1 B (factorOp 1 0 Z x) (factorOp 1 0 Z x) =
      ∑ z, ∑ w, (∑ y, (starRingEnd ℂ) (adP Z y z) * adP Z y w) * B (X z) (X w) := by
    intro Z
    have e : ∀ h : Fin 1 → NC R S, factorOp 1 0 Z x h = ∑ z, adP Z (h 0) z • X z := by
      intro h; simp [factorOp, hu, hX]
    simp only [formT_apply, e]
    rw [hsum (fun y => B (∑ z, adP Z y z • X z) (∑ w, adP Z y w • X w))]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [RingHom.id_apply]
    ring
  have hr : formT 1 B x x = ∑ y, B (X y) (X y) := by
    simp only [formT_apply, hx]
    exact hsum (fun y => B (X y) (X y))
  calc _ = ∑ a, ∑ b, ∑ z, ∑ w, (if sameBlock a b then
        ∑ y, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0) * B (X z) (X w) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : sameBlock a b
        · simp only [if_pos h, hform]
        · simp [h]
    _ = ∑ z, ∑ w, ∑ a, ∑ b, (if sameBlock a b then
        ∑ y, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0) * B (X z) (X w) := sum4' _
    _ = ∑ z, ∑ w, (if z = w then ((R + S : ℕ) : ℂ) else 0) * B (X z) (X w) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        rw [← hC z w, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
        rw [hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [ite_mul]
end GlobalTheory.SteepMult.CasDom
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (x : (Fin 1 → NC R S) → W) :
    ∑ a, ∑ b, (if sameBlock a b then formT 1 B (factorOp 1 0 (Eab b a) x) (factorOp 1 0 (Eab b a) x) else 0) =
      ((R + S : ℕ) : ℂ) * formT 1 B x x := by
  exact position_cas_of B x adCoeff_casimir
