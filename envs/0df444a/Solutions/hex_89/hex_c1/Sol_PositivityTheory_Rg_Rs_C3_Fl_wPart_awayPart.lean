-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.wPart_awayPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:53.15088+00:00
-- url     : https://prove2.me/submissions/f47c87c8-d418-4f84-926d-208a303b0c74

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_1d.hex_e2.Thm_PositivityTheory_Rg_Rs_C3_Fl_wPart_iota
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution (g : GA E N) : wPart N w (awayPart N w g) = 1 := by
  rw [awayPart, map_mul, map_inv, wPart_iota, mul_inv_cancel]
end PositivityTheory.Rg.Rs.C3.Fl
