-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.res_h1Map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:10:56.560261+00:00
-- url     : https://prove2.me/submissions/6a8f66a1-33ed-43ed-b8eb-4c6fc8b14f1b

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients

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
variable {Γ O Λ B' B : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O] [CommRing Λ] [Algebra O Λ]
  [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B']
  [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B] {r : ℕ}
namespace GlobalTheory.SelLeftExact
theorem _root_.solution (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ) (U : Subgroup Γ) (f : B' →ₗ[Λ] B) (x : H1 (repOn ρ κ B')) :
    resH1 (repOn ρ κ B) U.subtype continuous_subtype_val (h1Map ρ κ f x) =
      h1MapSubgroup ρ κ U f (resH1 (repOn ρ κ B') U.subtype continuous_subtype_val x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl
end GlobalTheory.SelLeftExact
