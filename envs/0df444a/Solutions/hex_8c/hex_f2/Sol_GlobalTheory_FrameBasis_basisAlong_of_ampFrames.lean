-- Prove2me | solution 1 for GlobalTheory.FrameBasis.basisAlong_of_ampFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:57:57.827631+00:00
-- url     : https://prove2.me/submissions/ff0e2bf2-dc31-488f-9a9c-de9bd023a46c

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_c9.hex_31.Thm_GlobalTheory_FrameBasis_exists_trait
import Theorems.hex_b1.hex_0c.Thm_GlobalTheory_FrameBasis_basisAlong_iff
import Theorems.hex_35.hex_c9.Thm_GlobalTheory_FrameBasis_stableBas_of_traits
import Theorems.hex_f2.hex_94.Thm_GlobalTheory_FrameBasis_exists_stableBas_local
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.FrameBasis
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Z : Scheme.{0}) [IsLocallyNoetherian Z] (z : Z ⟶ Sp ℤ) (t : SAB H Z) (N : ℕ) (A : GlobalTheory.LN.AmpFrames t.G t.PP.L N), 0 < N → Geo.Tor.IsNormalScheme Z → Flat z → IsProper t.G.hom → Out.RelAmple t.G t.PP.L → Out.KTriv t.G t.PP.L → ∀ (i : A.A.ι) (R : Type) [CommRing R] (χ : Sp R ⟶ (A.A.U i).toScheme), GlobalTheory.LN.BasisAlong t.G t.PP.L 1 (Over.homMk χ rfl : Over.mk (χ ≫ (A.A.U i).ι) ⟶ Over.mk (A.A.U i).ι) (fun _ : Fin 1 => A.th i) ∧ GlobalTheory.LN.BasisAlong t.G t.PP.L N (Over.homMk χ rfl : Over.mk (χ ≫ (A.A.U i).ι) ⟶ Over.mk (A.A.U i).ι) (A.b i) := by
  intro _ h₂ E _ _ _ H Z _ z t N A hN hZ _ hp hA hK i R _ χ
  have hL := t.PP.isLB
  have tr : ∀ p : (A.A.U i).toScheme, ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (ψ : Sp W ⟶ (A.A.U i).toScheme),
      ψ (IsLocalRing.closedPoint W) = p ∧
      BasisAlong t.G t.PP.L 1 (Over.homMk ψ rfl : Over.mk (ψ ≫ (A.A.U i).ι) ⟶ Over.mk (A.A.U i).ι)
        (fun _ : Fin 1 => A.th i) ∧
      BasisAlong t.G t.PP.L N (Over.homMk ψ rfl : Over.mk (ψ ≫ (A.A.U i).ι) ⟶ Over.mk (A.A.U i).ι) (A.b i) := by
    intro p
    obtain ⟨W, _, _, _, ψ, hW, hψ⟩ := exists_trait z hZ p.1
    have hr : Set.range ψ ⊆ Set.range (A.A.U i).ι := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨_, (congrArg (fun U => y ∈ U)
        (Scheme.preimage_eq_top_of_closedPoint_mem ψ (U := A.A.U i) (hψ ▸ p.2))).mpr trivial⟩, rfl⟩
    refine ⟨W, inferInstance, inferInstance, IsOpenImmersion.lift _ ψ hr, ?_, A.trait i W hW _ fun _ _ K _ _ x _ => inferInstance⟩
    exact (A.A.U i).ι.isOpenEmbedding.injective
      ((congrArg (fun q => q (IsLocalRing.closedPoint W)) (IsOpenImmersion.lift_fac _ ψ hr)).trans hψ)
  have : IsAffine (Over.mk (χ ≫ (A.A.U i).ι)).left := inferInstanceAs (IsAffine (Sp R))
  refine ⟨(basisAlong_iff hL _ _ _).2 (stableBas_of_traits hL _
      (exists_stableBas_local h₂.secBaseChangeAny t hp hA hK 1 le_rfl) (fun p => ?_) _ _),
    (basisAlong_iff hL _ _ _).2 (stableBas_of_traits hL _
      (exists_stableBas_local h₂.secBaseChangeAny t hp hA hK N hN) (fun p => ?_) _ _)⟩
  · obtain ⟨W, _, _, ψ, e, h, -⟩ := tr p
    exact ⟨W, inferInstance, inferInstance, ψ, e, (basisAlong_iff hL _ _ _).1 h⟩
  · obtain ⟨W, _, _, ψ, e, -, h⟩ := tr p
    exact ⟨W, inferInstance, inferInstance, ψ, e, (basisAlong_iff hL _ _ _).1 h⟩
end GlobalTheory.FrameBasis
