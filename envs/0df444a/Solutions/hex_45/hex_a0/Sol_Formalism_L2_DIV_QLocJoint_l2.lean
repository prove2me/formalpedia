-- Prove2me | solution 1 for Formalism.L2.DIV.QLocJoint.l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:17:03.460706+00:00
-- url     : https://prove2.me/submissions/891bcb8d-bfc2-4af6-827e-09231bf0cc15

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_af.hex_35.Thm_Formalism_L2_DIV_QLocVal_l2
import Theorems.hex_44.hex_4f.Thm_Formalism_L2_DIV_QLocTied_l2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
namespace QLocJoint
theorem _root_.solution (hQ : ThmQ) {Tp : TupTied D C nch} {Z : DivX D} (h : QLocJoint Tp Z) : MainNotions.ZetaProductPairs.L2 Z := by
  obtain ⟨T, Pv, hC⟩ := h
  unfold QLocTiedC at hC
  exact hC.2.l2 hQ
end QLocJoint
end Formalism.L2.DIV
