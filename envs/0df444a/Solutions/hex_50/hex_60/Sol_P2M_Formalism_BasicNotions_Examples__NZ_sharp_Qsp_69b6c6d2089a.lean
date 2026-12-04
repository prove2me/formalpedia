-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sharp_Qsp_69b6c6d2089a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:26.114862+00:00
-- url     : https://prove2.me/submissions/afb6bd97-d774-4537-8c76-ca4d5fc8c983

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_41.hex_ea.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_Usp_80df4f1ce1c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : (RowSide.sharp D).Qsp μ = D.what₂.Qsp μ := by
  unfold RowSide.Qsp Rows.Data.Qsp
  rw [sharp_Usp]; rfl
end Formalism.BasicNotions.Examples₂.NZ
