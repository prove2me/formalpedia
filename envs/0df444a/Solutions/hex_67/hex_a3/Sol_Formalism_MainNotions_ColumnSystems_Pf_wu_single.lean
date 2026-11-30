-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wu_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:22:01.931585+00:00
-- url     : https://prove2.me/submissions/c85fae7a-98f7-4460-a68b-a80840399ee9

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Theorems.hex_19.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_le_finsum_of_nonneg
import Theorems.hex_60.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsChain_anti_last
import Theorems.hex_96.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_sdXi_pos
import Theorems.hex_ce.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_wdim_pos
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) {N r : ℕ} [NeZero r] (LL : ChainLetters (N + 1))
    (ka : Fin (N + 1 + 1) → Fin r → ℤ) (h : IsChain LL ka) :
    wdim (ka (Fin.last (N + 1))) ≤ ∏ i, (sdXi r (LL.deg i) : ℚ) := by
  have h1 := hCD (N + 1) r LL
  unfold chainSum at h1
  have hpos : (0 : ℚ) < ∏ i, (sdXi r (LL.deg i) : ℚ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast sdXi_pos _ _ (Nat.pos_of_ne_zero (NeZero.ne r))
  refine (le_of_eq ?_).trans (le_finsum_of_nonneg _ _ hpos h1 ?_ ka)
  · rw [if_pos ⟨h, fun k => k.elim0⟩]
  · intro x
    split_ifs with hx
    · exact (wdim_pos (IsChain.anti_last hx.1)).le
    · exact le_rfl
end Formalism.MainNotions.ColumnSystems.Pf
