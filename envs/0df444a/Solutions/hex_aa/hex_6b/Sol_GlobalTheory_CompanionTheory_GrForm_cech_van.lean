-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrForm.cech_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:15:07.038649+00:00
-- url     : https://prove2.me/submissions/0c48c6e1-a4da-4682-993a-3dcd947e8288

import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltrationStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequenceStatement
import Definitions.hex_86.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFiniteStatement
import Definitions.hex_79.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishesStatement
import Definitions.hex_2b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCoverStatement
import Definitions.hex_67.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCoverStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_ae.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphismStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_1a.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycleStatement
import Definitions.hex_80.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormExistsOfCocycleStatement
import Definitions.hex_05.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAddStatement
import Definitions.hex_d1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormSmulStatement
import Definitions.hex_a5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormRestrictStatement
import Definitions.hex_48.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormActionStatement
import Definitions.hex_65.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrameStatement
import Definitions.hex_0f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrameStatement
import Definitions.hex_b1.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrameStatement
import Definitions.hex_3e.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVectorBundleStatement
import Definitions.hex_37.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCoverStatement
import Definitions.hex_ba.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineGradedCohomologyVanishing
import Theorems.hex_19.hex_5a.Thm_GlobalTheory_CompanionTheory_GrForm_capT_eq
import Theorems.hex_d2.hex_c1.Thm_GlobalTheory_CompanionTheory_GrForm_subsingleton_H
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_CosieveBC_subsingleton_H
import Theorems.hex_f8.hex_60.Thm_GlobalTheory_CompanionTheory_GrVB_capT_eq
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_CompanionTheory_VBAff_subsingleton_H
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_T_coordinates_restrict_affine_open
import Theorems.hex_85.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm
namespace GlobalTheory.CompanionTheory.GrForm
theorem _root_.solution (hV : StVan) {O : Type} [CommRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {ι : Type} (U : ι → X.Opens) (d : ι → ℕ)
    (c : ∀ α, Coord q (U α) (d α)) (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i)) (r b a : ℕ) (hr : r < s)
    (hbr : b ≠ r) : Subsingleton ((CrystallineSemistableComparison.Pb.cechH (GF q r) (fun α => SS q l s (U α)) b).cx.H a) := by
  refine subsingleton_H _ a ?_
  refine ⟨fun x y => funext fun i => ?_⟩
  have e := capT_eq (q := q) (TF l s) U i
  obtain ⟨c', -⟩ := GlobalTheory.T.coordinates_restrict_affine_open (c (i 0)) (capO_le U i 0) (ha _ i)
  have : Subsingleton (HU (GF q r) (capT (fun α => SS q l s (U α)) i) b) := by
    rw [e]
    exact hV l s hb q c' r b hr hbr
  exact Subsingleton.elim _ _
end GlobalTheory.CompanionTheory.GrForm
