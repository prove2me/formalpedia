-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.one_le_wj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:48.531203+00:00
-- url     : https://prove2.me/submissions/8ea2ede8-4532-41cf-b0eb-49528307d931

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (hN : NumN_at L) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) : 1 ≤ wj D j τ := by
  obtain ⟨hw2, hb', -, -⟩ := hN
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  by_cases hth : ((D.eTau τ : D.R.Psi) : D.R.GG) ∈ D.host.thickPlaces
  · exact le_trans (one_le_b L.sc) (L.win_thick j h1 h2 τ hth).1
  · by_cases htp : ((D.eTau τ : D.R.Psi) : D.R.GG) ∈ D.host.topPlaces
    · have htp' := htp
      unfold Host.topPlaces at htp'
      obtain ⟨t, ht, htt⟩ := Finset.mem_image.mp htp'
      have h := (L.win_top j h1 h2 τ ⟨t, ht⟩ htt.symm).1
      have h3 := L.bT_ge ⟨t, ht⟩
      have h4 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (by linarith) hx.le
      linarith
    · exact le_trans hw2 (L.win_thin j h1 h2 τ ⟨(D.eTau τ).2, htp, hth⟩).1
end Formalism.MainNotions.Lnk
