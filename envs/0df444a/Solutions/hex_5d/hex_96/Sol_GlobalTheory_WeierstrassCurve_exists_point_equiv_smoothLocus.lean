-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.exists_point_equiv_smoothLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:23:22.402435+00:00
-- url     : https://prove2.me/submissions/87d4f6fd-47fe-4f2e-beab-98630e023e64

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_ac.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfLocallyRel
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointEquivSmoothLocus
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.WeierstrassCurve
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution {R : Type} [CommRing R] (W : WeierstrassCurve R)
    (U : (scheme W).Opens)
    (hU : ∀ (k : Type) [Field k] (ρ : R →+* k) (P : Fin 3 → k) (h : IsUnimodularSol (W.map ρ) P),
      ⊤ ≤ ptHom W ρ P h ⁻¹ᵁ U ↔ (W.map ρ).toProjective.Nonsingular P)
    (k : Type) [Field k] [Algebra R k] :
    ∃ c : (W.baseChange k).toProjective.Point ≃ (specOver R k ⟶ Over.mk (U.ι ≫ toSpec W)),
      ∀ p, (c p).left ≫ U.ι = (ofProjectivePoint W k p).left := by
  have hr : ∀ p, Set.range (ofProjectivePoint W k p).left ⊆ Set.range U.ι := by
    rintro @⟨⟨P⟩, hP⟩ _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hU k (algebraMap R k) P (.of_nonsingular hP)).mpr hP (Set.mem_univ z)
  let c : (W.baseChange k).toProjective.Point → (specOver R k ⟶ Over.mk (U.ι ≫ toSpec W)) :=
    fun p => Over.homMk (IsOpenImmersion.lift U.ι _ (hr p))
      ((IsOpenImmersion.lift_fac_assoc U.ι _ (hr p) _).trans (Over.w (ofProjectivePoint W k p)))
  have hc : ∀ p, (c p).left ≫ U.ι = (ofProjectivePoint W k p).left := fun p =>
    IsOpenImmersion.lift_fac U.ι _ (hr p)
  refine ⟨Equiv.ofBijective c ⟨fun p q e => ?_, fun x => ?_⟩, hc⟩
  · refine ofProjectivePoint_injective W k (Over.OverMorphism.ext ?_)
    rw [← hc, ← hc, e]
  · obtain ⟨P, hP, e⟩ := exists_eq_ptHom W (algebraMap R k) (x.left ≫ U.ι)
      ((Category.assoc _ _ _).trans (Over.w x))
    have hns : (W.baseChange k).toProjective.Nonsingular P := (hU k _ P hP).mp (by
      rw [← e]
      intro y _
      exact (x.left y).2)
    refine ⟨⟨(WeierstrassCurve.Projective.nonsingularLift_iff P).mpr hns⟩,
      Over.OverMorphism.ext ?_⟩
    exact (cancel_mono U.ι).mp ((hc _).trans e.symm)
end GlobalTheory.WeierstrassCurve
