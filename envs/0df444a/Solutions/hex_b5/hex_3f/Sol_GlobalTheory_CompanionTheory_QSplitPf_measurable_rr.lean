-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QSplitPf.measurable_rr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:31:09.826546+00:00
-- url     : https://prove2.me/submissions/fbfc7f5e-0cbd-413d-8305-6f1f0e9a486f

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_45.hex_c5.Thm_GlobalTheory_CompanionTheory_QSplitPf_isLocallyConstant_of_rightInv
import Theorems.hex_1d.hex_67.Thm_GlobalTheory_CompanionTheory_QSplitPf_rr_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
namespace GlobalTheory.CompanionTheory.QSplitPf
theorem _root_.solution (Γ' K : Subgroup B) (hKo : IsOpen (K : Set B)) : Measurable (rr Γ' K) := fun s _ =>
  (isLocallyConstant_of_rightInv hKo (fun _ hk y => rr_mul_right Γ' K hk y) s).measurableSet
end GlobalTheory.CompanionTheory.QSplitPf
