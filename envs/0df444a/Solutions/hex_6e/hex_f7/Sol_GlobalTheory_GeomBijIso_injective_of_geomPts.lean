-- Prove2me | solution 1 for GlobalTheory.GeomBijIso.injective_of_geomPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:18:25.320495+00:00
-- url     : https://prove2.me/submissions/9c983c62-3c03-4393-ac81-3ffead99a8da

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_GeomBijIso_exists_point_over
import Theorems.hex_79.hex_10.Thm_GlobalTheory_OnePoint_point_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso
namespace GlobalTheory.GeomBijIso
theorem _root_.solution {K : Type} [Field K] [CharZero K] {X T : Scheme.{0}} (f : X ⟶ T)
    (q : T ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (hinj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
      Function.Injective fun a : Spec (.of Ω) ⟶ X ↦ a ≫ f) :
    Function.Injective f := by
  intro x₁ x₂ hx
  generalize ht : f x₁ = t at hx
  obtain ⟨a, ha, s₁, h₁⟩ := exists_point_over f q hinj t x₁ ht
  obtain ⟨b, hb, s₂, h₂⟩ := exists_point_over f q hinj t x₂ hx.symm
  have hab : a = b := by
    let Ω := AlgebraicClosure (T.residueField t)
    let g : Spec (.of Ω) ⟶ Spec (T.residueField t) :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t) Ω))
    refine GlobalTheory.OnePoint.point_ext (K := T.residueField t) g (hinj Ω ?_)
    show (g ≫ a) ≫ f = (g ≫ b) ≫ f
    simp only [Category.assoc, ha, hb]
  subst hab
  rw [← h₁, ← h₂, Subsingleton.elim s₁ s₂]
end GlobalTheory.GeomBijIso
