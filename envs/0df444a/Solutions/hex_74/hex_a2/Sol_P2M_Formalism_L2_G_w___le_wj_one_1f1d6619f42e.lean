-- Prove2me | solution 1 for P2M_Formalism_L2_G_w___le_wj_one_1f1d6619f42e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:33:46.733516+00:00
-- url     : https://prove2.me/submissions/09a94626-2ba4-45bd-8b8c-ebb543e7009f

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G
namespace Formalism.L2.G
theorem _root_.solution {D : D7} (L : SizeData₂ D) (τ : D.what₂.Tau) : L.sc.w'' D.R.n ≤ wj D 1 τ := by
  have hm : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
  have hle := Formalism.MainNotions.Inhab.scale_w''_le L.sc D.R.n (Formalism.MainNotions.Inhab.ranks_one_le_n D.R)
  by_cases htop : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 htop
    have h1 := (L.win_top 1 le_rfl hm τ ⟨t, ht⟩ hte.symm).1
    have h2 := L.bT_ge ⟨t, ht⟩
    have h3 := Formalism.MainNotions.Inhab.scale_b'_nonneg L.sc
    linarith [hle.1]
  · by_cases hth : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · have h1 := (L.win_thick 1 le_rfl hm τ hth).1
      linarith [hle.2]
    · exact (L.win_thin 1 le_rfl hm τ ⟨(D.eTau τ).2, htop, hth⟩).1
end Formalism.L2.G
