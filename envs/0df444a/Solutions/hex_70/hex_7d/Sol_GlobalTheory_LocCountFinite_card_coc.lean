-- Prove2me | solution 1 for GlobalTheory.LocCountFinite.card_coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:25:46.229137+00:00
-- url     : https://prove2.me/submissions/ef30324f-e9c5-47ce-b4a5-ea24b0729fd2

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BkOnLeMapOfSurjectiveStatement
import Definitions.hex_d5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionOrderAboveLFiniteModules
import Theorems.hex_7f.hex_26.Thm_GlobalTheory_LocCountFinite_card_of_exact
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.LocCountFinite
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
namespace GlobalTheory.LocCountFinite
theorem _root_.solution (hc : ContAction ρ) (L : Submodule R (H1 ρ)) :
    Nat.card (coc ρ L) * Nat.card (H0 ρ) = Nat.card L * Nat.card M := by
  let B := (B1 ρ).comap (Z1 ρ).subtype
  have hB : B ≤ coc ρ L := fun z hz => by
    have : (Submodule.Quotient.mk z : H1 ρ) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hz
    change (Submodule.Quotient.mk z : H1 ρ) ∈ L
    rw [this]; exact L.zero_mem
  have h1 : Nat.card (coc ρ L) = Nat.card B * Nat.card L := by
    refine card_of_exact (Submodule.inclusion hB) ((Submodule.mkQ B).restrict (p := coc ρ L) (q := L) fun _ h => h)
      (Submodule.inclusion_injective _) (fun z => ?_) (fun x => ?_)
    · constructor
      · intro hz
        exact ⟨⟨z.1, (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hz)⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 b.2)
    · obtain ⟨x, hx⟩ := x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨⟨z, hx⟩, rfl⟩
  have h2 : Nat.card M = Nat.card (H0 ρ) * Nat.card B := by
    refine card_of_exact (H0 ρ).subtype
      (((d0 ρ).codRestrict (Z1 ρ) fun m => coboundaries_le_cocycles ρ hc ⟨m, rfl⟩).codRestrict B fun m => ⟨m, rfl⟩)
      (Submodule.subtype_injective _) (fun m => ?_) (fun x => ?_)
    · constructor
      · intro hm
        refine ⟨⟨m, (mem_riemannRochSpace_iff_regularAt_everywhere ρ m).2 fun g => ?_⟩, rfl⟩
        have : ρ g m - m = 0 := congrFun (congrArg (fun z => z.1.1) hm) g
        exact sub_eq_zero.1 this
      · rintro ⟨b, rfl⟩
        refine Subtype.ext (Subtype.ext (funext fun g => ?_))
        exact sub_eq_zero.2 ((mem_riemannRochSpace_iff_regularAt_everywhere ρ _).1 b.2 g)
    · obtain ⟨⟨z, hz⟩, m, hm⟩ := x
      exact ⟨m, Subtype.ext (Subtype.ext hm)⟩
  rw [h1, h2]; ring
end GlobalTheory.LocCountFinite
