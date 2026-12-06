-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.eRow_clsZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:49:58.184532+00:00
-- url     : https://prove2.me/submissions/01a19834-b15a-42a8-b9dd-4495c3bf62dd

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
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_T_double_complex_degenerate_column_iso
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
theorem _root_.solution (F : C ⥤ ModuleCat.{0} R) (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (a : ℕ)
    (hv : ∀ n (i : Fin (n + 1) → ι) r, r ≠ a → Subsingleton (HU F (capT U i) r)) (j : ℕ)
    (z : Zf (dbl U hU F) (a + j) j) :
    eRow F U hU a hv j (clsZ (dbl U hU F) (a + j) j z) = leadE (dbl U hU F) j a z :=
  Classical.choose_spec (GlobalTheory.T.double_complex_degenerate_column_iso (dbl U hU F) a (fun p q hq => col_sub F U hU a hv p q hq) j) z
end GlobalTheory.CompanionTheory.CechSerre
