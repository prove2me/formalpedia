-- Prove2me | solution 1 for Formalism.BasicNotions.columnWeight_spread_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:58.553241+00:00
-- url     : https://prove2.me/submissions/069c6cf3-91cf-4a6e-9f54-c599a555c22e

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_54.hex_07.Thm_Formalism_BasicNotions_Scale_a_pos
import Theorems.hex_4a.hex_39.Thm_P2M_Formalism_BasicNotions_Scale_b__le_a_dfe498fada0b
import Theorems.hex_ee.hex_fb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_le_dd78745ba45d
import Theorems.hex_94.hex_97.Thm_P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f
import Theorems.hex_7b.hex_e9.Thm_P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce
import Theorems.hex_d9.hex_f2.Thm_Formalism_BasicNotions_columnWeight_spread_at_top
import Theorems.hex_af.hex_99.Thm_Formalism_BasicNotions_columnWeight_spread_off_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.BasicNotions
theorem _root_.solution (P : ParameterChoice' D L) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    ((((D.fm u).lam 0 τ).w (lamFst D) - ((D.fm u).lam 0 τ).w (lamLst D) : ℤ) : ℝ) ≤ 3 * L.sc.a := by
  by_cases ht : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · obtain ⟨t, htT, hte⟩ := Finset.mem_image.mp ht
    rw [columnWeight_spread_at_top L u τ ⟨t, htT⟩ hte.symm]
    have h1 := L.aT_le' ⟨t, htT⟩
    have h2 := P.bT_le' ⟨t, htT⟩
    have h3 := L.sc.b'_le_a
    push_cast
    linarith [L.sc.a_pos]
  · have h1 := columnWeight_spread_off_top P u τ ht
    have h2 := P.Sc_le
    linarith [L.Sc_pos]
end Formalism.BasicNotions
