-- Prove2me | solution 1 for Formalism.BasicNotions.columnWeight_spread_off_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:25:34.912773+00:00
-- url     : https://prove2.me/submissions/9f042ae4-f205-433b-8be1-f24e75a757bb

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_c7.hex_49.Thm_Formalism_BasicNotions_columnWeight_spread_eq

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
theorem _root_.solution (P : ParameterChoice' D L) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (ht : (D.eTau τ : D.R.GG) ∉ D.host.topPlaces) :
    ((((D.fm u).lam 0 τ).w (lamFst D) - ((D.fm u).lam 0 τ).w (lamLst D) : ℤ) : ℝ) ≤ 3 * L.Sc := by
  have hk := D.R.five_le_k
  have hkR := P.five_le_k
  rw [columnWeight_spread_eq u τ]
  have h1 := P.cloud_place_bound τ (by omega) ht
  have h2 := P.uk_extreme τ (by omega) ht
  have h3 := (L.cloud_v τ ⟨0, by omega⟩).2
  have h4 := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
  rw [h2]
  push_cast at h1 ⊢
  linarith
end Formalism.BasicNotions
