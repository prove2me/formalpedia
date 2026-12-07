-- Prove2me | solution 1 for P2M_GlobalTheory_TranslateCoefInversion_symplOH_skew__61cd9a07e29f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:58:49.371487+00:00
-- url     : https://prove2.me/submissions/714ff61b-1926-4a0a-926b-41230ecfc623

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_11.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientSummable
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotient
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionThetaMatrixCoeffRationalTranslat
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.TranslateCoefInversion
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.TranslateCoefInversion
theorem _root_.solution (x y : WO S T) : symplOH S T y x = -symplOH S T x y := by
  obtain ⟨hl, hr, hs, -⟩ := GlobalTheory.OrientedFormLaws.symplOH_laws D S T
  have h := hs (x + y)
  rw [hl, hr, hr, hs, hs, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
end GlobalTheory.TranslateCoefInversion
