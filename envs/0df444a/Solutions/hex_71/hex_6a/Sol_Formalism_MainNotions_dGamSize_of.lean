-- Prove2me | solution 1 for Formalism.MainNotions.dGamSize_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:16:37.041288+00:00
-- url     : https://prove2.me/submissions/18d64aa7-8059-4f32-9a02-af4655096280

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_b9.hex_83.Thm_Formalism_MainNotions_dGamMink_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ) (hC : 0 ≤ C) (hM : MinkLit C) (hc : DGamChoiceF Fm) : DGamSize Fm := by
  obtain ⟨x0, hc⟩ := hc
  refine ⟨4 * C, x0, fun x hx i => ?_⟩
  unfold FactDGam
  intro u
  obtain ⟨Mk, hMk, hdvd, hlog⟩ := dGamMink_of (Fm.D x i) C hC hM (hc x hx i)
  have hle : ((Fm.D x i).mem u).C.DGam ≤ Mk := Nat.le_of_dvd hMk (hdvd u)
  have hpos : 0 < ((Fm.D x i).mem u).C.DGam := Nat.pos_of_dvd_of_pos (hdvd u) hMk
  calc Real.log (((Fm.D x i).mem u).C.DGam : ℝ) ≤ Real.log (Mk : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    _ ≤ _ := hlog
end Formalism.MainNotions
