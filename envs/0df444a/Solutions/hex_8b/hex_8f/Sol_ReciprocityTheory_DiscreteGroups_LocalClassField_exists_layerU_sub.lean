-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_layerU_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:08:41.504353+00:00
-- url     : https://prove2.me/submissions/ff7b7ff5-1537-4880-b4d1-d5a513b8102f

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_16.hex_27.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Herbrand
import Definitions.hex_8b.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandF
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Theorems.hex_c4.hex_d5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_of_ball
import Theorems.hex_c5.hex_c0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_units_subgroup_padic
import Theorems.hex_85.hex_6e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_uval
import Theorems.hex_38.hex_68.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_iff
import Theorems.hex_39.hex_78.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_injective
import Theorems.hex_ac.hex_92.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_ne_zero
import Theorems.hex_cf.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_rho
import Theorems.hex_d2.hex_79.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_sub
import Theorems.hex_d8.hex_53.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_uval_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] [Fintype (GalLK p K L)] :
    ∃ W : Submodule ℤ (layerU p K L).V, (∀ g, ∀ w ∈ W, (layerU p K L).rho g w ∈ W) ∧
      W.toAddSubgroup.FiniteIndex ∧
      (∀ w ∈ W, (∀ g, (layerU p K L).rho g w = w) → ∃ w' ∈ W, ∑ g, (layerU p K L).rho g w' = w) ∧
      ∀ g₀ : GalLK p K L, (∀ g, g ∈ Subgroup.zpowers g₀) → ∀ w ∈ W, ∑ g, (layerU p K L).rho g w = 0 →
        ∃ w' ∈ W, (layerU p K L).rho g₀ w' - w' = w := by
  classical
  let E : IntermediateField K (PadicAlgCl p) := IntermediateField.extendScalars h
  have hfd : FiniteDimensional K E := by
    have : FiniteDimensional ℚ_[p] E := hL
    exact FiniteDimensional.right ℚ_[p] K _
  have hst : ∀ (σ : GK p K), ∀ x ∈ L, σ x ∈ L := (subG_normal_iff h).1 inferInstance
  have hnorm : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le']
    rintro σ _ ⟨x, hx, rfl⟩
    exact hst σ x hx
  have hgal : IsGalois K E := ⟨⟩
  obtain ⟨S, hS1, hS2, ⟨ε, hε, hS3⟩, hS4, hS5⟩ := exists_units_subgroup_padic hK E
  let r : GK p K →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hr : ∀ (σ : GK p K) (x : E), ((r σ x : E) : PadicAlgCl p) = σ x := fun σ x =>
    AlgEquiv.restrictNormalHom_apply E σ x
  have hrs : Surjective r := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (PadicAlgCl p)
  have hker : ∀ σ : GK p K, r σ = 1 ↔ σ ∈ subG p K L := by
    intro σ
    constructor
    · intro h1 x hx
      have := hr σ ⟨x, hx⟩
      rw [h1] at this
      exact this.symm
    · intro hσ
      ext x
      rw [hr]
      exact hσ x.1 x.2
  let f : GalLK p K L →* (E ≃ₐ[K] E) := QuotientGroup.lift (subG p K L) r fun σ hσ => (hker σ).2 hσ
  have hf : ∀ σ : GK p K, f (QuotientGroup.mk σ) = r σ := fun σ => rfl
  have hfb : Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).2 fun q hq => ?_, fun τ => ?_⟩
    · induction q using QuotientGroup.induction_on with
      | H σ => exact (QuotientGroup.eq_one_iff σ).2 ((hker σ).1 hq)
    · obtain ⟨σ, rfl⟩ := hrs τ
      exact ⟨QuotientGroup.mk σ, rfl⟩
  let e : GalLK p K L ≃* (E ≃ₐ[K] E) := MulEquiv.ofBijective f hfb
  let ι : (layerU p K L).V → Eˣ := fun w => Additive.toMul (uE h w)
  have hι : ∀ w, (((ι w : Eˣ) : E) : PadicAlgCl p) = uval w := fun w => rfl
  have hιrho : ∀ g w, ((ι ((layerU p K L).rho g w) : Eˣ) : E) = e g (ι w : E) := by
    intro g w
    induction g using QuotientGroup.induction_on with
    | H σ =>
      apply Subtype.ext
      rw [hι, uval_rho]
      exact (hr σ (ι w : E)).symm
  have hιsurj : ∀ v ∈ S, ∃ w, ι w = v := by
    intro v hv
    obtain ⟨w, hw⟩ := exists_uval (K := K) (L := L) (x := ((v : E) : PadicAlgCl p)) (v : E).2 (hS2 v hv)
    exact ⟨w, Units.ext (Subtype.ext hw)⟩
  have hprod : ∀ w, uval (∑ g, (layerU p K L).rho g w) = ((∏ τ : E ≃ₐ[K] E, τ (ι w : E) : E) : PadicAlgCl p) := by
    intro w
    rw [uval_sum, ← Fintype.prod_equiv e.toEquiv (fun g => e g (ι w : E)) (fun τ => τ (ι w : E)) (fun _ => rfl),
      IntermediateField.coe_prod]
    exact Finset.prod_congr rfl fun g _ => by rw [← hιrho, hι]
  let X : AddSubgroup (layerU p K L).V := (Subgroup.toAddSubgroup S).comap (uE h)
  have hX : ∀ w, w ∈ X ↔ ι w ∈ S := fun w => Iff.rfl
  refine ⟨AddSubgroup.toIntSubmodule X, fun g w hw => ?_, ?_, fun w hw hfix => ?_, fun g₀ hg₀ w hw hN => ?_⟩
  · exact hS1 (e g) (ι w) _ hw (hιrho g w)
  · rw [AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact finiteIndex_of_ball hL h X hε fun w hw => hS3 (ι w) hw
  · obtain ⟨v, hv, hvw⟩ := hS4 (ι w) hw fun τ => by
      obtain ⟨g, rfl⟩ := e.surjective τ
      rw [← hιrho, hfix]
    obtain ⟨w', rfl⟩ := hιsurj v hv
    refine ⟨w', hv, uval_injective ?_⟩
    rw [hprod, hvw, hι]
  · obtain ⟨v, hv, hvw⟩ := hS5 (e g₀) (fun τ => by
      obtain ⟨g, rfl⟩ := e.surjective τ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg₀ g)
      rw [map_zpow]
      exact Subgroup.zpow_mem_zpowers _ _) (ι w) hw (by
        apply Subtype.ext
        rw [← hprod, hN]
        rfl)
    obtain ⟨w', rfl⟩ := hιsurj v hv
    refine ⟨w', hv, uval_injective ?_⟩
    rw [uval_sub, ← hι, hιrho, hvw, MulMemClass.coe_mul, hι, hι, mul_assoc, mul_inv_cancel₀ (uval_ne_zero w'),
      mul_one]
end ReciprocityTheory.DiscreteGroups.LocalClassField
