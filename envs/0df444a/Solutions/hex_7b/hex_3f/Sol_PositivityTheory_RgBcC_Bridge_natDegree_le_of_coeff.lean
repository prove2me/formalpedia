-- Prove2me | solution 1 for PositivityTheory.RgBcC.Bridge.natDegree_le_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:52.316172+00:00
-- url     : https://prove2.me/submissions/3d254781-f22a-4b97-b4dc-74012b35a329

import Definitions.hex_28.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_EopW
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_40.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorPolyMap
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminorStatement
import Definitions.hex_9d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracedQminorComatrixTruncatedInverseStatement
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonicStatement
import Definitions.hex_ea.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Finset Formalism.REAL
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
namespace PositivityTheory.RgBcC.Bridge
theorem _root_.solution (p : ℂ[X]) (m : ℕ) (h1 : p.natDegree ≤ m + 1) (h2 : p.coeff (m + 1) = 0) :
    p.natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases Nat.lt_or_ge (m + 1) N with h | h
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 h)
  · have e : N = m + 1 := by omega
    subst e; exact h2
end PositivityTheory.RgBcC.Bridge
