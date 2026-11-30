-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.lam_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:07.469591+00:00
-- url     : https://prove2.me/submissions/d0aa7f82-8d40-43ad-bda8-85ba3f7e2784

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
import Theorems.hex_bf.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_lamCol_real
import Theorems.hex_38.hex_bc.Thm_Formalism_MainNotions_flipTwoThree_lamCol_anti_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (hT : ¬ IsTop D τ) (i : ℕ) (hi : i < D.R.k) :
    0 ≤ ((lamCol D u τ i : ℚ) : ℝ) ∧ ((lamCol D u τ i : ℚ) : ℝ) ≤ 3 * L.Sc := by
  have hkN := five_le_k D.R
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hkN
  have hk1c : ((D.R.k - 1 : ℕ) : ℝ) = (D.R.k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hT' : (D.eTau τ : D.R.GG) ∉ D.host.topPlaces := hT
  constructor
  · refine le_trans ?_ (lamCol_anti_real D u τ i (D.R.k - 1) (by omega) (by omega))
    rw [lamCol_real D u τ (D.R.k - 1) (by omega), D.hcW_last u τ (by omega), P.uk_extreme τ (by omega) hT', hk1c]
    have := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
    push_cast
    linarith
  · refine le_trans (lamCol_anti_real D u τ 0 i (by omega) hi) ?_
    rw [lamCol_real D u τ 0 (by omega), D.hcW_first u τ (by omega)]
    have h1 := P.cloud_place_bound τ (by omega) hT'
    have h2 := (L.cloud_v τ ⟨0, by omega⟩).2
    push_cast at h1 ⊢
    linarith
end Formalism.MainNotions.flipTwoThree
