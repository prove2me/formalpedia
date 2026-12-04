-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.loc_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:13:21.083181+00:00
-- url     : https://prove2.me/submissions/95667a67-508e-493f-a5ad-0a6e385142d3

import Mathlib
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder
import Definitions.hex_4e.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocVan
import Theorems.hex_e8.hex_01.Thm_CrystallineSemistableComparison_Pb_vanishing_of_ladder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ) {a b : ℤ → IdF Φ.A}
    {d : ℕ} (E : Frame Φ d) (r : ℤ) (hQ : Q.Ladder a b r),
    (∀ r', r - d ≤ r' → r' ≤ r → (a r').S E.D ≤ (b r').S E.D) → ∀ j, Subsingleton (CH.H (sq (a r) (b r)) j) :=
  by intro R _ C _ Φ Q a b d E r hQ h; exact vanishing_of_ladder d Q E r hQ h
end CrystallineSemistableComparison.Pb
