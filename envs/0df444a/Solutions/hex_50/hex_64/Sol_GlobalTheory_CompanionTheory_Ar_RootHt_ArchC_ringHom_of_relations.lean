-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.ringHom_of_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:52:53.704243+00:00
-- url     : https://prove2.me/submissions/9157f910-7d50-4f11-ab88-1dd1b83905f8

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution {Ω : Type} [Field Ω] {κ : Type} (r : κ → Ω) (ρ : κ → ℂ)
    (h : ∀ P : MvPolynomial κ ℤ, MvPolynomial.aeval r P = 0 → MvPolynomial.aeval ρ P = 0) :
    ∃ φ : Algebra.adjoin ℤ (Set.range r) →+* ℂ, ∀ j (hj : r j ∈ Algebra.adjoin ℤ (Set.range r)),
      φ ⟨r j, hj⟩ = ρ j := by
  have hm : ∀ P : MvPolynomial κ ℤ, MvPolynomial.aeval r P ∈ Algebra.adjoin ℤ (Set.range r) := by
    intro P
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  let f : MvPolynomial κ ℤ →+* Algebra.adjoin ℤ (Set.range r) :=
    (MvPolynomial.aeval r : MvPolynomial κ ℤ →ₐ[ℤ] Ω).toRingHom.codRestrict _ hm
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact ⟨P, Subtype.ext rfl⟩
  let g : MvPolynomial κ ℤ →+* ℂ := (MvPolynomial.aeval ρ : MvPolynomial κ ℤ →ₐ[ℤ] ℂ).toRingHom
  have hk : RingHom.ker f ≤ RingHom.ker g := by
    intro P hP
    refine h P ?_
    exact congrArg Subtype.val (show f P = 0 from hP)
  refine ⟨f.liftOfRightInverse _ (Function.rightInverse_surjInv hf) ⟨g, hk⟩, fun j hj => ?_⟩
  have e : f (MvPolynomial.X j) = ⟨r j, hj⟩ := Subtype.ext (MvPolynomial.aeval_X r j)
  rw [← e, RingHom.liftOfRightInverse_comp_apply]
  exact MvPolynomial.aeval_X ρ j
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
