-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.k_le_x_pow_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:52.280476+00:00
-- url     : https://prove2.me/submissions/79ff386a-9a29-4f32-85b0-dfb4318fafc8

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : (D.R.k : ℝ) ≤ L.sc.x ^ (6 : ℝ) := by
  have hk := hS.2.2.1.2
  have he := L.sc.eps_lt
  have he0 := L.sc.eps_pos
  refine hk.trans (Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le ?_)
  unfold Formalism.MainNotions.szTh
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St
