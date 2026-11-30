-- Prove2me | solution 1 for GlobalTheory.TensCompare.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:36.696686+00:00
-- url     : https://prove2.me/submissions/99ca1cec-28c3-44ef-bde7-bc93c7de80ab

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SmoothDecompositionForms
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
import Definitions.hex_c7.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CasimirEigenvalueCoefficients
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOnOfSmoothOnH
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_smul
import Theorems.hex_87.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_smul
import Theorems.hex_02.hex_72.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TensCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SmoothDecompositionForms (HRep IsSmoothMap IsSmoothMapInto IsSmoothMapFrom IsSmoothDecomp IsSignedDecomp IsFormRep
  tensSmooth tensAct tensForm pureT contr LieWord Mx Ix)
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.TensCompare
theorem _root_.solution (R : HRep k r) (a : ℂ) {v : R.H} (hv : v ∈ R.smooth) : a • v ∈ R.smooth :=
  Formalism.FourierDecayAlt.P.DDSmoothness.smooth_smul a hv
end GlobalTheory.TensCompare
