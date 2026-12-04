-- Prove2me | solution 1 for GlobalTheory.NuRegular.vge_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:15:26.695902+00:00
-- url     : https://prove2.me/submissions/c235518a-58da-4a4b-992e-e07d7772e711

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Theorems.hex_96.hex_b8.Thm_GlobalTheory_NuRegular_exists_functional
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_FieldBaseChange_isExtension_termPull
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open GlobalTheory GlobalTheory.NuRegular
open GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)}
namespace GlobalTheory.NuRegular
theorem _root_.solution (hϖ : Irreducible ϖ) (hv : ValOver ϖ F v) {vK : AddValuation (FractionRing V) (WithTop ℚ)}
    (hvK : ValOver ϖ (FractionRing V) vK) {D : DegData V (maximalIdeal V)} {k : ℕ} {α : D.toPre.X}
    (E : FamTerm D.toPre (FractionRing V) k α)
    (h : VGe D F v k α (termPull D.toPre (FractionRing V) F k α E) 0) : VGe D (FractionRing V) vK k α E 0 := by
  obtain ⟨n, a, σ, σF, hσ, hva, hsum⟩ := h
  obtain ⟨ℓ, h1, hℓ⟩ := exists_functional hϖ hv a (fun i => by exact_mod_cast hva i)
  obtain ⟨Λ, hΛ⟩ := (isExtension_termPull D.toPre (FractionRing V) F k α).coord ℓ
  have e₁ : ∀ i, σF i = termPull D.toPre (FractionRing V) F k α (genericTerm D k α (σ i)) := fun i =>
    sec_ext' D.toPre.P.isLB fun y J hJ => (SectionScalarValuation.secScal_sval (hσ i) (𝟙 _) y hJ).symm.trans
      ((sval_pullOver _ _ _ _ hJ).trans ((sval_pullOver _ _ _ _ hJ).trans
        (congrArg (fun q => sval (σ i) q y J) ((Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·)
          (congrArg (fun q => q.left) (famMap_snd D.toPre (FractionRing V) F))))))).symm
  have e₂ : termPull D.toPre (FractionRing V) F k α E =
      ∑ i, a i • termPull D.toPre (FractionRing V) F k α (genericTerm D k α (σ i)) :=
    SecOver.ext _ _ fun j => (hsum j).trans (Eq.trans (Finset.sum_congr rfl fun i _ => by rw [e₁ i]; rfl)
      (map_sum (chartLin (famBase D.toPre F) _ j) _ _).symm)
  have e₃ : E = ∑ i, ℓ (a i) • genericTerm D k α (σ i) := by
    have := hΛ 1 E
    rw [one_smul, h1, one_smul, e₂, map_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => hΛ _ _
  refine ⟨n, fun i => ℓ (a i), σ, fun i => genericTerm D k α (σ i),
    fun i => SectionScalarValuation.secScal_of_sval D.toPre.P.isLB fun y J hJ => (sval_pullOver _ _ _ _ hJ).symm, fun i => ?_, fun j => ?_⟩
  · obtain ⟨b, hb⟩ := hℓ i
    show _ ≤ vK (ℓ (a i))
    rw [hb]
    exact GC.v_alg_nonneg hϖ hvK b
  · exact (congrArg (chartLin (famBase D.toPre (FractionRing V)) _ j) e₃).trans
      (map_sum (chartLin (famBase D.toPre (FractionRing V)) _ j) _ _)
end GlobalTheory.NuRegular
