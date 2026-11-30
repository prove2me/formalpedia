-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.mem_H1ur_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:52.241632+00:00
-- url     : https://prove2.me/submissions/c2d52c88-ea78-43bc-abb7-7705e240339c

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
namespace GlobalTheory.SelLeftExact
theorem _root_.solution (J : Subgroup Γ) (u : M' →ₗ[R] M) (hu : ∀ g m, u (ρ' g m) = ρ g (u m))
    (hinj : Function.Injective u) (hJ : ∀ g ∈ J, ∀ m, ρ g m = m) (x : H1 ρ')
    (hx : mapH1 ρ' ρ u continuous_of_discreteTopology hu x ∈ H1ur ρ J) : x ∈ H1ur ρ' J := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨m, hm⟩ := (mk_eq_zero_iff (ρ.comp J.subtype) (restrictCocycles1 ρ J.subtype continuous_subtype_val
    (cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu z))).1 hx
  refine (mk_eq_zero_iff (ρ'.comp J.subtype) (restrictCocycles1 ρ' J.subtype continuous_subtype_val z)).2 ⟨0, fun g => hinj ?_⟩
  have e : u (z.1 g.1) = ρ g.1 m - m := hm g
  rw [hJ g.1 g.2, sub_self] at e
  rw [map_zero, sub_self, map_zero]
  exact e
end GlobalTheory.SelLeftExact
