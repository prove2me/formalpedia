-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_subquotient_principalSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:24.65837+00:00
-- url     : https://prove2.me/submissions/700204fa-ec41-42cc-91e8-2a0d8e6ca66d

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Theorems.hex_cc.hex_1b.Thm_GroundTheory_Automorphic_Spherical_exists_ker_sphericalCharacter_eq
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_d1.hex_f5.Thm_GroundTheory_Automorphic_HeckeAlgebra_heckeAct_corner
import Theorems.hex_45.hex_90.Thm_GroundTheory_Automorphic_HeckeAlgebra_heckeAct_mul
import Theorems.hex_44.hex_20.Thm_GroundTheory_Automorphic_HeckeAlgebra_isSimpleModule_fixedVectors
import Theorems.hex_54.hex_2a.Thm_GroundTheory_Automorphic_HeckeAlgebra_nonempty_equiv_quotRep
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_4d.hex_29.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra HeckeAlgebraLevel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : IsSmooth ρ) [ρ.IsIrreducible]
    (hK : fixedVectors ρ (integralGL F n) ≠ ⊥) :
    ∃ χ : levi F n (id : Fin n → Fin n) →* ℂ, IsUnramified χ ∧
      ∃ W : Subrepresentation (principalSeries F n χ),
        ∃ f : Representation.IntertwiningMap W.toRepresentation ρ, Function.Surjective f := by
  borelize (GL (Fin n) F)
  let μ : Measure (GL (Fin n) F) := Measure.haar
  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  obtain ⟨v₀, hv₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  let s₀ := LinearMap.toSpanSingleton (SphericalHecke μ (F := F) (n := n))
    (fixedVectors ρ (integralGL F n)) ⟨v₀, hv₀⟩
  let I : Ideal (SphericalHecke μ (F := F) (n := n)) := LinearMap.ker s₀
  have hsimple := isSimpleModule_fixedVectors (μ := μ) hKc hKo hρ hK
  have hsurj : Function.Surjective s₀ :=
    ((isSimpleModule_iff_toSpanSingleton_surjective).1 hsimple).2 _
      fun h => h0 (congrArg Subtype.val h)
  haveI hI : I.IsMaximal := by
    rw [Ideal.isMaximal_def]
    exact isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective _ hsurj))
  obtain ⟨w, hw⟩ := exists_ker_sphericalCharacter_eq (μ := μ) I
  set χ := unramifiedChar (F := F) w
  have hχ := isUnramified_unramifiedChar (F := F) w
  refine ⟨χ, hχ, ?_⟩
  set φ := sphericalVector hχ
  have hs := isSmooth_parabolicInd (F := F) (n := n) (β := (id : Fin n → Fin n)) (charRep χ)
  have hφK := sphericalVector_mem_fixedVectors hχ
  have hIv : ∀ h : SphericalHecke μ (F := F) (n := n), h ∈ I ↔
      heckeAct μ ρ (h : HeckeAlgebra μ) v₀ = 0 := by
    intro h
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Subtype.ext_iff]
    rfl
  have hIφ : ∀ h : SphericalHecke μ (F := F) (n := n), h ∈ I ↔
      heckeAct μ (principalSeries F n χ) (h : HeckeAlgebra μ) φ = 0 := by
    intro h
    rw [heckeAct_sphericalVector hχ, smul_eq_zero, ← hw, RingHom.mem_ker, sphericalCharacter_apply]
    simp [φ, sphericalVector_ne_zero hχ]
  obtain ⟨A⟩ := nonempty_equiv_quotRep hKc hKo I hρ hv₀ h0 hIv
  let Φ : HeckeAlgebra μ →ₗ[ℂ] principalSeriesSpace F n χ := orbitMap φ (hs φ)
  have hΦ : ∀ f, Φ f = heckeAct μ (principalSeries F n χ) f φ := fun _ => rfl
  have hint : ∀ g f, Φ (leftReg μ g f) = principalSeries F n χ g (Φ f) := fun g f =>
    (heckeAct_ltrans g f.mem (hs φ)).symm
  have key : ∀ f g, heckeAct μ (principalSeries F n χ) (idem μ hKc hKo)
      (principalSeries F n χ g (Φ f)) =
        heckeAct μ (principalSeries F n χ) (cornerₗ hKc hKo (leftReg μ g f) : HeckeAlgebra μ) φ := by
    intro f g
    rw [hΦ, heckeAct_ltrans g f.mem (hs φ)]
    change heckeAct μ _ (idem μ hKc hKo) (heckeAct μ _ (leftReg μ g f : HeckeAlgebra μ) φ) = _
    rw [← heckeAct_mul _ _ (hs φ)]
    exact (heckeAct_corner hKc hKo hφK _).symm
  have hker : LinearMap.ker Φ ≤ heckeKernel hKc hKo I := by
    intro f hf g
    rw [LinearMap.mem_ker] at hf
    rw [hIφ, ← key, hf, map_zero]
    exact heckeAct_zero_right (idem μ hKc hKo).mem
  let W : Subrepresentation (principalSeries F n χ) :=
    ⟨LinearMap.range Φ, by
      rintro g _ ⟨f, rfl⟩
      exact ⟨leftReg μ g f, hint g f⟩⟩
  let Ψ : HeckeAlgebra μ →ₗ[ℂ] V := A.toLinearMap ∘ₗ (heckeKernel hKc hKo I).mkQ
  have hΨ : LinearMap.ker Φ ≤ LinearMap.ker Ψ := fun f hf => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (hker hf), map_zero]
  let T : LinearMap.range Φ →ₗ[ℂ] V :=
    (LinearMap.ker Φ).liftQ Ψ hΨ ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap
  have hT : ∀ f, T ⟨Φ f, LinearMap.mem_range_self Φ f⟩ = Ψ f := by
    intro f
    simp only [T, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hT' : ∀ (y : LinearMap.range Φ) (f) (_ : Φ f = y), T y = Ψ f := by
    rintro ⟨y, hy⟩ f rfl
    exact hT f
  refine ⟨W, ⟨T, fun g => LinearMap.ext fun y => ?_⟩, fun v => ?_⟩
  · obtain ⟨f, hf⟩ := y.2
    simp only [LinearMap.coe_comp, Function.comp_apply]
    have hy : (W.toRepresentation g y : principalSeriesSpace F n χ) = Φ (leftReg μ g f) := by
      rw [hint, hf]
      rfl
    rw [hT' _ _ hy.symm, hT' y f hf]
    simp only [Ψ, LinearMap.coe_comp, Function.comp_apply, Representation.Equiv.coe_toLinearMap]
    rw [← quotRep_mkQ]
    exact Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g _
  · obtain ⟨y, hy⟩ := A.toLinearEquiv.surjective v
    obtain ⟨f, rfl⟩ := (heckeKernel hKc hKo I).mkQ_surjective y
    refine ⟨⟨Φ f, LinearMap.mem_range_self Φ f⟩, ?_⟩
    change T _ = v
    rw [hT]
    exact hy
end GroundTheory.Automorphic.Spherical
