-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.eTot_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:49:39.270968+00:00
-- url     : https://prove2.me/submissions/7f0ff7da-f4cb-4b0e-b5ad-afcc555953d5

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_8c.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDoubleComplexMapStatement
import Definitions.hex_fd.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexDegenerateColumnIsoStatement
import Definitions.hex_27.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexLeadSurjectiveStatement
import Definitions.hex_55.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexMapLeadCompatStatement
import Definitions.hex_4c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeToCohomologyIso
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
variable {C : Type 1} [Category.{0} C]
variable {ι : Type}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (F : C ⥤ ModuleCat.{0} R) (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α))
    (hc : ∀ T, ∃ α, U α T) (n : ℕ) (x : CH.H F n) :
    eTot F U hU hc n x = (CH.cechAugRow (idxπ U hU) F).edge.mapH n
      ((CH.Mor.restrict F (CategoryOfElements.π ((Functor.const C).obj PUnit.{1}))).hom.mapH n x) := rfl
end GlobalTheory.CompanionTheory.CechSerre
