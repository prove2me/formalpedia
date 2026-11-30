-- Prove2me | solution 1 for GlobalTheory.LocCountFinite.card_coc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:25:49.160391+00:00
-- url     : https://prove2.me/submissions/ac6b4262-d572-43cc-af58-ec215f412fde

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BkOnLeMapOfSurjectiveStatement
import Definitions.hex_d5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionOrderAboveLFiniteModules
import Theorems.hex_7f.hex_26.Thm_GlobalTheory_LocCountFinite_card_of_exact
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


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
theorem _root_.solution (u : M' →ₗ[R] M) (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hinj : Function.Injective u)
    (w : M →ₗ[R] M'') (hw : ∀ g m, w (ρ g m) = ρ'' g (w m)) (hex : Function.Exact u w) (hsurj : Function.Surjective w)
    (hc : ContAction ρ) (L' : Submodule R (H1 ρ')) (L : Submodule R (H1 ρ)) (L'' : Submodule R (H1 ρ''))
    (h1 : ∀ x, mapH1 ρ' ρ u continuous_of_discreteTopology hu x ∈ L ↔ x ∈ L')
    (h2 : ∀ x ∈ L, mapH1 ρ ρ'' w continuous_of_discreteTopology hw x ∈ L'')
    (h3 : L'' ≤ L.map (mapH1 ρ ρ'' w continuous_of_discreteTopology hw)) :
    Nat.card (coc ρ L) = Nat.card (coc ρ' L') * Nat.card (coc ρ'' L'') := by
  refine card_of_exact
    ((cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu).restrict (p := coc ρ' L') (q := coc ρ L) fun z h => (h1 _).2 h)
    ((cocycles1MapOfEquivariant ρ ρ'' w continuous_of_discreteTopology hw).restrict (p := coc ρ L) (q := coc ρ'' L'') fun z h => h2 _ h)
    (fun a b h => Subtype.ext (Subtype.ext (funext fun g => hinj (congrFun (congrArg (fun z => z.1.1) h) g))))
    (fun z => ?_) (fun x => ?_)
  · constructor
    · intro hz
      have e1 : ∀ g, u (Function.invFun u (z.1.1 g)) = z.1.1 g := fun g =>
        Function.invFun_eq ((hex _).1 (congrFun (congrArg (fun z => z.1.1) hz) g))
      let z' : Z1 ρ' := ⟨fun g => Function.invFun u (z.1.1 g),
        (continuous_of_discreteTopology (f := Function.invFun u)).comp z.1.2.1, fun g h => hinj (by
          rw [map_add, hu, e1, e1, e1]
          exact z.1.2.2 g h)⟩
      have e : cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu z' = z.1 := Subtype.ext (funext e1)
      refine ⟨⟨z', (h1 _).1 ?_⟩, Subtype.ext e⟩
      change Submodule.Quotient.mk (cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu z') ∈ L
      rw [e]; exact z.2
    · rintro ⟨b, rfl⟩
      exact Subtype.ext (Subtype.ext (funext fun g => hex.apply_apply_eq_zero _))
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy, e⟩ := h3 hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have e' : (Submodule.Quotient.mk (x - cocycles1MapOfEquivariant ρ ρ'' w continuous_of_discreteTopology hw z) : H1 ρ'') = 0 := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]
      exact e.symm
    obtain ⟨m, hm⟩ := (GlobalTheory.SelLeftExact.mk_eq_zero_iff ρ'' _).1 e'
    obtain ⟨m, rfl⟩ := hsurj m
    let b : Z1 ρ := ⟨d0 ρ m, coboundaries_le_cocycles ρ hc ⟨m, rfl⟩⟩
    have hb : (Submodule.Quotient.mk b : H1 ρ) = 0 := (GlobalTheory.SelLeftExact.mk_eq_zero_iff ρ b).2 ⟨m, fun _ => rfl⟩
    refine ⟨⟨z + b, ?_⟩, Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
    · change (Submodule.Quotient.mk (z + b) : H1 ρ) ∈ L
      rw [Submodule.Quotient.mk_add, hb, add_zero]
      exact hy
    · change w (z.1 g + (ρ g m - m)) = x.1 g
      have : x.1 g - w (z.1 g) = ρ'' g (w m) - w m := hm g
      rw [map_add, map_sub, hw, ← this]
      abel
end GlobalTheory.LocCountFinite
