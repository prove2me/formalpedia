-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrInd.adjB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:44:05.548939+00:00
-- url     : https://prove2.me/submissions/d950b57f-f5bb-4d75-927e-7ca68cbb1b7f

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_7b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltrationStatement
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrameStatement
import Definitions.hex_d1.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycleStatement
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelationStatement
import Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrInd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T) {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.LocGrInd
theorem _root_.solution (Fil : ℤ → IdF Φ.A) (r : ℤ) (n : ℕ) : Function.Bijective ((Pm Q E σ Fil r).pull n) :=
  CrystallineSemistableComparison.P.adj _ _ _ (Cut.adjPσ Q σ) n
end GlobalTheory.CompanionTheory.LocGrInd
