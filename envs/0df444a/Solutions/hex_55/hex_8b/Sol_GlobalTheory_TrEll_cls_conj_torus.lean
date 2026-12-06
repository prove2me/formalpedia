-- Prove2me | solution 1 for GlobalTheory.TrEll.cls_conj_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:15:26.794241+00:00
-- url     : https://prove2.me/submissions/a9995b2a-358d-4734-9a64-55b3e4c8187c

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_de.hex_00.Thm_GlobalTheory_TrEll_eq_of_unitary
import Theorems.hex_0d.hex_7a.Thm_GlobalTheory_TrEll_exists_unit_of_comm
import Theorems.hex_62.hex_e9.Thm_GlobalTheory_TrEll_ha_conj_of_intertwine
import Theorems.hex_ab.hex_2d.Thm_GlobalTheory_TrEll_ha_mat_gam
import Theorems.hex_f3.hex_ba.Thm_GlobalTheory_TrEll_ha_unitary
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_TrEll_hform_mulVec_of_unitary
import Theorems.hex_91.hex_76.Thm_GlobalTheory_TrEll_intertwine_of_conj
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_TrEll_matrix_ext_mulVec
import Theorems.hex_5c.hex_4d.Thm_GlobalTheory_TrEll_mulMat_intertwine
import Theorems.hex_6c.hex_2d.Thm_GlobalTheory_TrEll_torEmb_conj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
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
noncomputable section
open GlobalTheory GlobalTheory.TrEll
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k : Type) [CommRing k] [Algebra F k], ∀ (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ) (x' : plusUnits P k) (φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h' : IsIsom P k J x'.1.1 φ'), ((QuotientGroup.mk x : Cls P k) = QuotientGroup.mk x' → ∃ g : HA k σ J, ∀ t, torEmb h' t = g * torEmb h t * g⁻¹) ∧ (IsConj (gam h) (gam h') → (QuotientGroup.mk x : Cls P k) = QuotientGroup.mk x') ∧ (∀ g : HA k σ J, gam h' = g * gam h * g⁻¹ → ∀ t, torEmb h' t = g * torEmb h t * g⁻¹) ∧ ∀ g : HA k σ J, HasCls P k J (g * gam h * g⁻¹) (QuotientGroup.mk x) := by
  intro F E _ _ _ _ _ σ _ r n P J _ k _ _ x φ h x' φ' h'
  refine ⟨fun heq => ?_, fun hcj => ?_, fun g hg t => ?_, fun g => ?_⟩
  · rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at heq
    obtain ⟨c, hc⟩ := heq
    have hcU : c * Units.map (sigR k (star' P)).toMonoidHom c = (x.1)⁻¹ * x'.1 := hc
    have hxU : x'.1 = x.1 * (c * Units.map (sigR k (star' P)).toMonoidHom c) := by
      rw [hcU, mul_inv_cancel_left]
    have hxx : (x'.1 : (k ⊗[F] Fld P)ˣ).1 = x.1.1 * (c.1 * sigR k (star' P) c.1) := by
      rw [hxU]; rfl
    let mc : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (k ⊗[F] Fld P) :=
      LinearEquiv.ofLinear (LinearMap.mulLeft (k ⊗[F] E) ((c⁻¹ : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P))
        (LinearMap.mulLeft (k ⊗[F] E) (c : k ⊗[F] Fld P))
        (LinearMap.ext fun y => by simp [← mul_assoc]) (LinearMap.ext fun y => by simp [← mul_assoc])
    let L := (φ.symm.trans mc).trans φ'
    let G : GL (Fin n) (k ⊗[F] E) :=
      ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap,
        matrix_ext_mulVec fun v => by
          rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
          exact L.apply_symm_apply v,
        matrix_ext_mulVec fun v => by
          rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
          exact L.symm_apply_apply v⟩
    have hGv : ∀ y, (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ y =
        φ' (((c⁻¹ : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P) * y) := fun y => by
      change LinearMap.toMatrix' L.toLinearMap *ᵥ φ y = _
      rw [LinearMap.toMatrix'_mulVec]
      simp [L, mc]
    have hU : Formalism.UG.cT (sigR k σ) (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) * JR k J *
        (G : Matrix (Fin n) (Fin n) (k ⊗[F] E)) = JR k J :=
      unitary_of_hform _ _ _ fun a b => by
        obtain ⟨y', rfl⟩ := φ.surjective a
        obtain ⟨y, rfl⟩ := φ.surjective b
        rw [hGv, hGv, h', h, hx, hx, hxx]
        congr 1
        have e1 : (c : k ⊗[F] Fld P) * ((c⁻¹ : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P) = 1 := c.mul_inv
        have e2 : sigR k (star' P) (c : k ⊗[F] Fld P) *
            sigR k (star' P) ((c⁻¹ : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P) = 1 := by
          rw [← map_mul, e1, map_one]
        rw [map_mul]
        linear_combination (x.1.1 * y * sigR k (star' P) y' * sigR k (star' P) (c : k ⊗[F] Fld P) *
          sigR k (star' P) ((c⁻¹ : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P)) * e1 + (x.1.1 * y * sigR k (star' P) y') * e2
    exact ⟨show HA k σ J from ⟨G, hU⟩, torEmb_conj h h' _ _ hGv⟩
  · obtain ⟨g, hg⟩ := isConj_iff.1 hcj
    have hG := intertwine_of_conj g _ _ hg
    rw [ha_mat_gam, ha_mat_gam] at hG
    obtain ⟨c, hc⟩ := exists_unit_of_comm _ hG
    have e := eq_of_unitary h h' _ (ha_unitary g) c hc
    have eU : x.1 = x'.1 * c * Units.map (sigR k (star' P)).toMonoidHom c := Units.ext e
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨c⁻¹, ?_⟩
    change c⁻¹ * Units.map (sigR k (star' P)).toMonoidHom c⁻¹ = (x.1)⁻¹ * x'.1
    rw [eU, map_inv]
    group
    exact mul_comm _ _
  · have hG := intertwine_of_conj g _ _ hg.symm
    rw [ha_mat_gam, ha_mat_gam] at hG
    obtain ⟨c, hc⟩ := exists_unit_of_comm _ hG
    exact torEmb_conj h h' g c hc t
  · let Gm : Matrix (Fin n) (Fin n) (k ⊗[F] E) := (HA.mat k σ J g : GL (Fin n) (k ⊗[F] E))
    let Ge : (Fin n → k ⊗[F] E) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E) :=
      LinearEquiv.ofLinear (Matrix.toLin' Gm)
        (Matrix.toLin' (((HA.mat k σ J g)⁻¹ : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)))
        (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
    have h0 : IsIsom P k J x.1.1 (φ.trans Ge) := fun y y' => by
      change Formalism.UG.hform _ _ (Gm *ᵥ φ y') (Gm *ᵥ φ y) = _
      rw [hform_mulVec_of_unitary _ _ _ (ha_unitary g)]
      exact h y y'
    refine ⟨x, φ.trans Ge, h0, rfl, ?_⟩
    refine ha_conj_of_intertwine g _ _ ?_
    rw [ha_mat_gam, ha_mat_gam]
    exact mulMat_intertwine _ 1 (fun y => by rw [one_mul]; rfl) _
