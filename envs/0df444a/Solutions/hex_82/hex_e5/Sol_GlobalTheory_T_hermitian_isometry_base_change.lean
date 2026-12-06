-- Prove2me | solution 1 for GlobalTheory.T.hermitian_isometry_base_change
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:17:59.372671+00:00
-- url     : https://prove2.me/submissions/dfbe67ac-4a40-40e5-842c-3890b3ab660b

import Mathlib
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChangeStatement
import Theorems.hex_fe.hex_e7.Thm_GlobalTheory_TrEll_BaseChg_coordE_apply
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_TrEll_BaseChg_coordF_map
import Theorems.hex_34.hex_14.Thm_GlobalTheory_TrEll_BaseChg_hform_add_left
import Theorems.hex_7d.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_hform_add_right
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_TrEll_BaseChg_hform_smul_left
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_TrEll_BaseChg_hform_smul_right
import Theorems.hex_74.hex_90.Thm_GlobalTheory_TrEll_BaseChg_hform_zero_left
import Theorems.hex_90.hex_cd.Thm_GlobalTheory_TrEll_BaseChg_hform_zero_right
import Theorems.hex_66.hex_09.Thm_GlobalTheory_TrEll_BaseChg_hx_map
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_TrEll_BaseChg_map_hform
import Theorems.hex_1e.hex_82.Thm_GlobalTheory_TrEll_BaseChg_sigR_map
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_tmul_eq_smul
import Theorems.hex_d8.hex_86.Thm_GlobalTheory_TrEll_BaseChg_torEmb_map
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_TrEll_BaseChg_trBase_tmul_one_mul
import Theorems.hex_22.hex_07.Thm_P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}
theorem exists_natural (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) :
    ∃ φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E),
      ∀ y, φ' (mapL P ψ y) = fun i => mapE ψ (φ y i) := by
  classical
  let ρ := (coordE P k).symm ≪≫ₗ φ
  let A := LinearMap.toMatrix' ρ.toLinearMap
  let B := LinearMap.toMatrix' ρ.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; ext v; simp
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; ext v; simp
  let f : k ⊗[F] E →+* k' ⊗[F] E := (mapE ψ).toRingHom
  have hAB' : A.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero f) (map_one f)]
  have hBA' : B.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero f) (map_one f)]
  let ρ' : (Fin (dimL P) → k' ⊗[F] E) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E) :=
    LinearEquiv.ofLinear (Matrix.toLin' (A.map f)) (Matrix.toLin' (B.map f))
      (by rw [← Matrix.toLin'_mul, hAB', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hBA', Matrix.toLin'_one])
  have hA : ∀ v, A *ᵥ v = ρ v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  refine ⟨coordE P k' ≪≫ₗ ρ', fun y => ?_⟩
  funext i
  show (A.map f *ᵥ coordE P k' (mapL P ψ y)) i = _
  rw [coordE_apply, coordF_map]
  have := RingHom.map_mulVec f A (coordF P k y) i
  rw [hA] at this
  refine this.symm.trans ?_
  show f (φ ((coordE P k).symm (coordE P k y)) i) = _
  rw [LinearEquiv.symm_apply_apply]; rfl
end GlobalTheory.TrEll.BaseChg
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}
theorem isIsom_map {J : Matrix (Fin n) (Fin n) E} {x : k ⊗[F] Fld P}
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
end GlobalTheory.TrEll.BaseChg
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.BaseChg
theorem exists_isom_baseChange : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k k' : Type) [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), ∃ (x' : plusUnits P k') (φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E)) (h' : IsIsom P k' J x'.1.1 φ'), x'.1.1 = Algebra.TensorProduct.map ψ (AlgHom.id F (Fld P)) x.1.1 ∧ gam h' = mapH σ J ψ (gam h) ∧ ∀ t, torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := by
  intro F E _ _ _ _ _ σ _ r n P J _ k k' _ _ _ _ ψ x φ h
  obtain ⟨φ', hφ'⟩ := exists_natural P ψ φ
  have hx : sigR k (star' P) x.1.1 = x.1.1 := congrArg Units.val x.2
  let x' : plusUnits P k' := ⟨Units.map (mapL P ψ).toMonoidHom x.1, by
    show Units.map (sigR k' (star' P)).toMonoidHom (Units.map (mapL P ψ).toMonoidHom x.1) = Units.map (mapL P ψ).toMonoidHom x.1
    apply Units.ext
    show sigR k' (star' P) (mapL P ψ x.1.1) = mapL P ψ x.1.1
    rw [sigR_map, hx]⟩
  have h' : IsIsom P k' J x'.1.1 φ' := isIsom_map P ψ h hφ'
  have ht : ∀ t, torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := torEmb_map P ψ h h' hφ'
  refine ⟨x', φ', h', rfl, ?_, ht⟩
  show torEmb h' (diagH (star' P) (one₁ P) k' (alphaRat P)) = mapH σ J ψ (torEmb h (diagH (star' P) (one₁ P) k (alphaRat P)))
  rw [← mapH_diagH' ψ, ht]
end GlobalTheory.TrEll.BaseChg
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k k' : Type) [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), ∃ (x' : plusUnits P k') (φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E)) (h' : IsIsom P k' J x'.1.1 φ'), x'.1.1 = Algebra.TensorProduct.map ψ (AlgHom.id F (Fld P)) x.1.1 ∧ gam h' = mapH σ J ψ (gam h) ∧ ∀ t, torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := by
  first | exact @GlobalTheory.TrEll.BaseChg.exists_isom_baseChange | exact GlobalTheory.TrEll.BaseChg.exists_isom_baseChange | (intros; apply GlobalTheory.TrEll.BaseChg.exists_isom_baseChange <;> assumption)
