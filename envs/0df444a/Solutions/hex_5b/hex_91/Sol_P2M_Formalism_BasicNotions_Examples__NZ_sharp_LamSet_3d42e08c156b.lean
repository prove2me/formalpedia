-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sharp_LamSet_3d42e08c156b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:40:17.640301+00:00
-- url     : https://prove2.me/submissions/139ed813-d61d-4636-a47a-be1940c90359

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_50.hex_60.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_Qsp_69b6c6d2089a
import Theorems.hex_f2.hex_47.Thm_P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866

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
theorem _root_.solution (μ) : (RowSide.sharp D).LamSet μ = D.what₂.LamSet μ := by
  unfold RowSide.LamSet Rows.Data.LamSet
  exact Set.image_congr' fun x => starProj_congr (sharp_Qsp D μ) _ _ x
end Formalism.BasicNotions.Examples₂.NZ
