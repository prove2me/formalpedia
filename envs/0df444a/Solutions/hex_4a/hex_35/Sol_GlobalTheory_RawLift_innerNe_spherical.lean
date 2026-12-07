-- Prove2me | solution 1 for GlobalTheory.RawLift.innerNe_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:09.404492+00:00
-- url     : https://prove2.me/submissions/3e868a17-08db-4a32-b70f-e682b65f9296

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d1.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatIndexEqOneOfMem
import Definitions.hex_92.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvectorStatement
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCovolumeOneMeasureHomSpaceOfLawsStatement
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedVectorCoefficientLeftInvariantLevelGroupStatement
import Definitions.hex_21.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumInnerProductFinsuppLocalCosetFamiliesStatement
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCoefficientNontrivialCosetsSummableBoundStatement
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSumStatement
import Definitions.hex_4d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorFamilyProdUpdateStatement
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalOperatorScalarOnSphericalEigenspaceStatement
import Definitions.hex_42.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerNeSpherical
import Theorems.hex_19.hex_59.Thm_GlobalTheory_RawLift_Eu_innerNe_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift
namespace GlobalTheory.RawLift
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i t, FinSum R i t → FinMult R i t → LevFix R i t → VecNe R i t → LocSmall R i t → BadSupp R i t → LevProd R i → TransLaws R i → InnerNe R i t ∅ :=
  fun _ _ _ _ _ _ _ _ _ _ _ R F hL _ i t hFS hFM hLF hVN hLS hBS hLP hTL =>
    Eu.innerNe_main R F hL i t hFS hFM hLF hVN hLS hBS hLP hTL
end GlobalTheory.RawLift
