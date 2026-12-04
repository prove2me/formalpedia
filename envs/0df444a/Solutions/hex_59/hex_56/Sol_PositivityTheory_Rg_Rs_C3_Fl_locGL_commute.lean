-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.locGL_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:35:37.828503+00:00
-- url     : https://prove2.me/submissions/50a77fad-7a93-4ae7-808b-1f25cfd48fef

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_be.hex_3a.Thm_PositivityTheory_Rg_Rs_C3_Fl_glAf_ext
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution {N : ℕ} (w : HeightOneSpectrum (𝓞 E)) (x : GL (Fin N) (Af E)) (g : GL (Fin N) (w.adicCompletion E))
    (hx : GeneralLinearGroup.map (pLoc E w) x = 1) : locGL E N w g * x = x * locGL E N w g := by
  refine glAf_ext fun v => ?_
  rw [map_mul, map_mul]
  by_cases hv : v = w
  · subst hv
    rw [hx, mul_one, one_mul]
  · rw [pLoc_locGL_of_ne hv, one_mul, mul_one]
end PositivityTheory.Rg.Rs.C3.Fl
