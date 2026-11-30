-- Prove2me | solution 1 for GlobalTheory.AnValSym.hol_ptSecT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:27.119271+00:00
-- url     : https://prove2.me/submissions/e852039e-9cef-4500-812a-4cf0f454a8db

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancel
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInv
import Definitions.hex_4f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingPullbackPeriodRigid
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaConstSymmetricSquareEqOne
import Theorems.hex_1f.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolFam_vtfLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AnValSym
section Maps
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {T : Over S}
end Maps
section Frame
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
private theorem isHolFam_comp' {Y Y' : Scheme.{0}} {n : ℕ} {e : (Fin n → ℂ) → (Sp ℂ ⟶ Y)} (he : IsHolFam e)
    (h : Y ⟶ Y') : IsHolFam (fun z => e z ≫ h) := by
  intro U f
  obtain ⟨ho, hd⟩ := he (h ⁻¹ᵁ U) (h.app U f)
  have hv : ∀ z, valAt' (e z ≫ h) U f = valAt' (e z) (h ⁻¹ᵁ U) (h.app U f) := by
    intro z
    unfold valAt'
    by_cases hz : ⊤ ≤ e z ⁻¹ᵁ (h ⁻¹ᵁ U)
    · rw [dif_pos hz, dif_pos (by exact hz)]
      unfold valAt
      rfl
    · rw [dif_neg hz, dif_neg (by exact hz)]
  refine ⟨ho, ?_⟩
  simp only [hv]
  exact hd
end Frame
end GlobalTheory.AnValSym
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnValSym
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
namespace GlobalTheory.AnValSym
theorem _root_.solution : IsHolFam (fun z => ((ptSecT A (Φ.e z)).left : Sp ℂ ⟶ (Over.mk x0 ⊗ A).left)) := by
  have hA : ∀ z, (Φ.e z).left ≫ A.hom = x0 := fun z => Over.w (Φ.e z)
  have h1 := ReciprocityTheory.ChartRestriction.G.PullbackSections.isHolFam_vtfLift A.hom x0 (fun z => (Φ.e z).left) hA Φ.hol
  have h2 := isHolFam_comp' h1 (pullbackSymmetry A.hom x0).hom
  have key : (fun z => ((ptSecT A (Φ.e z)).left : Sp ℂ ⟶ (Over.mk x0 ⊗ A).left)) =
      fun z => ReciprocityTheory.ChartRestriction.G.PullbackSections.vtfLift A.hom x0 (fun z => (Φ.e z).left) hA z ≫ (pullbackSymmetry A.hom x0).hom := by
    funext z
    apply pullback.hom_ext
    · have h := congrArg Over.Hom.left (show ptSecT A (Φ.e z) ≫ fst (Over.mk x0) A = 𝟙 _ by
        unfold ptSecT
        exact lift_fst _ _)
      rw [Over.comp_left] at h
      simp only [Over.mk_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
      unfold ReciprocityTheory.ChartRestriction.G.PullbackSections.vtfLift
      rw [pullback.lift_snd]
      exact h
    · have h := congrArg Over.Hom.left (show ptSecT A (Φ.e z) ≫ snd (Over.mk x0) A = Φ.e z by
        unfold ptSecT
        exact lift_snd _ _)
      rw [Over.comp_left] at h
      simp only [Over.mk_hom, Category.assoc, pullbackSymmetry_hom_comp_snd]
      unfold ReciprocityTheory.ChartRestriction.G.PullbackSections.vtfLift
      rw [pullback.lift_fst]
      exact h
  rw [key]
  exact h2
end GlobalTheory.AnValSym
