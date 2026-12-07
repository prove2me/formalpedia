-- Prove2me | solution 1 for GlobalTheory.CoverDescSpan.IsOrthFr.mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:28:17.681138+00:00
-- url     : https://prove2.me/submissions/fdbdfb53-59c3-4db6-be21-ea7762444aef

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_36.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseCoverFramesDifferByRationalIsometry
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoverDictionaryAdelicElementComponent
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_CongruenceSpanLevel
import Definitions.hex_3e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormLevelInvariantMemSpanBaseForms
import Theorems.hex_e4.hex_54.Thm_GlobalTheory_UnitFrames_unit_frame_eq_orthonormal_mul_triangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDescSpan
open NumberField IsDedekindDomain CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open GlobalTheory.DictMove (Carries)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CoverDescSpan
namespace IsOrthFr
theorem _root_.solution {r : ℕ} {X : Data D.host.E r} {y : Frame X.Ψ r} (h : IsOrthFr X y) : y ∈ X.dom :=
  ((GlobalTheory.UnitFrames.unit_frame_eq_orthonormal_mul_triangular D.host.E r X.p0 X.Ψ X.Gm X.Gm_herm).2.1 y h).1
end IsOrthFr
end GlobalTheory.CoverDescSpan
