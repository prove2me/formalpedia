-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sharp_iota_4aa61ebc40d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:18:47.764845+00:00
-- url     : https://prove2.me/submissions/c5e9b75e-0502-435b-8d25-2da8856b5de9

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_e3.hex_ea.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_downTo_6e5d03868e53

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
theorem _root_.solution (μ) : (RowSide.sharp D).iota μ = D.what₂.iota μ := by
  unfold RowSide.iota Rows.Data.iota
  rw [sharp_downTo]; rfl
end Formalism.BasicNotions.Examples₂.NZ
