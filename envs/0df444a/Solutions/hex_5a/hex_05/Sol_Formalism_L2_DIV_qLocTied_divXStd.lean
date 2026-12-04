-- Prove2me | solution 1 for Formalism.L2.DIV.qLocTied_divXStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:57:28.90571+00:00
-- url     : https://prove2.me/submissions/3d506320-5f53-4190-8846-268e1869c59f

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_1c.hex_eb.Thm_Formalism_L2_DIV_qLocTied_of_empty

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
theorem _root_.solution (Tp : TupTied D C nch) (n bM hg kap hk PQ) : QLocTied Tp (Examples₂.NZ.divXStd D n bM hg kap hk) PQ :=
  qLocTied_of_empty Tp _ (fun _ => ⟨fun e => Empty.elim e⟩) PQ
end Formalism.L2.DIV
