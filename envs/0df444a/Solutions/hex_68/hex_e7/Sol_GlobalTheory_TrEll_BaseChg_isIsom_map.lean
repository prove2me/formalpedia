-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.isIsom_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:00.805482+00:00
-- url     : https://prove2.me/submissions/de13c976-8f0c-48ba-a322-d057d83db805

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Theorems.hex_34.hex_14.Thm_GlobalTheory_TrEll_BaseChg_hform_add_left
import Theorems.hex_7d.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_hform_add_right
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_TrEll_BaseChg_hform_smul_left
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_TrEll_BaseChg_hform_smul_right
import Theorems.hex_74.hex_90.Thm_GlobalTheory_TrEll_BaseChg_hform_zero_left
import Theorems.hex_90.hex_cd.Thm_GlobalTheory_TrEll_BaseChg_hform_zero_right
import Theorems.hex_66.hex_09.Thm_GlobalTheory_TrEll_BaseChg_hx_map
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_TrEll_BaseChg_map_hform
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_tmul_eq_smul
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_TrEll_BaseChg_trBase_tmul_one_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}
theorem solution {J : Matrix (Fin n) (Fin n) E} {x : k ⊗[F] Fld P}
    {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} (h : IsIsom P k J x φ)
    {φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E)}
    (hφ' : ∀ y, φ' (mapL P ψ y) = fun i => mapE ψ (φ y i)) : IsIsom P k' J (mapL P ψ x) φ' := by
  have base : ∀ l l' : Fld P, Formalism.UG.hform (sigR k' σ) (JR k' J) (φ' ((1 : k') ⊗ₜ l')) (φ' ((1 : k') ⊗ₜ l)) =
      hx P k' (mapL P ψ x) ((1 : k') ⊗ₜ l) ((1 : k') ⊗ₜ l') := by
    intro l l'
    have e : ∀ m : Fld P, ((1 : k') ⊗ₜ[F] m : k' ⊗[F] Fld P) = mapL P ψ ((1 : k) ⊗ₜ m) := fun m => by simp
    rw [e l, e l', hφ', hφ', ← map_hform, h, hx_map]
  intro y y'
  induction y using TensorProduct.induction_on with
  | zero => simp [hx, hform_zero_right]
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, hform_add_right, h₁, h₂]; simp only [hx, add_mul, mul_add, map_add]
  | tmul a l =>
    induction y' using TensorProduct.induction_on with
    | zero => simp [hx, hform_zero_left]
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, hform_add_left, h₁, h₂]; simp only [hx, add_mul, mul_add, map_add]
    | tmul a' l' =>
      rw [tmul_eq_smul P a l, tmul_eq_smul P a' l', map_smul, map_smul, hform_smul_left, hform_smul_right, base]
      simp only [hx, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have s1 : sigR k' σ (a' ⊗ₜ[F] (1 : E)) = a' ⊗ₜ 1 := by simp [sigR]
      rw [s1]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        map_one]
      have s2 : sigR k' (star' P) (a' ⊗ₜ[F] (1 : Fld P)) = a' ⊗ₜ 1 := by simp [sigR]
      rw [RingHom.map_mul (sigR k' (star' P)), s2]
      have e3 : mapL P ψ x * (a ⊗ₜ[F] 1 * 1 ⊗ₜ[F] l) * (a' ⊗ₜ[F] 1 * sigR k' (star' P) (1 ⊗ₜ[F] l')) =
          (a' ⊗ₜ[F] 1) * ((a ⊗ₜ[F] 1) * (mapL P ψ x * 1 ⊗ₜ[F] l * sigR k' (star' P) (1 ⊗ₜ[F] l'))) := by ring
      rw [e3, trBase_tmul_one_mul, trBase_tmul_one_mul]
