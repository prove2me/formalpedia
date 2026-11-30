-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.r_Dl_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:30.862137+00:00
-- url     : https://prove2.me/submissions/eb60a5c0-e833-4588-862f-dd8ca2b13ad6

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_ea.hex_15.Thm_Formalism_MainNotions_BridgeLemma_r_fvec_mem
import Theorems.hex_f7.hex_4a.Thm_Formalism_MainNotions_BridgeLemma_r_e_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (h : F'.Xplus = F.Xplus) (hr : 0 < r) (l : ℕ)
    (hl : 0 < l) : Dl F F' l = 0 := by
  unfold Dl leadMinorE
  split_ifs with hle
  · refine Matrix.det_eq_zero_of_row_eq_zero (⟨0, hl⟩ : Fin l) (fun b => ?_)
    have e0 : Fin.castLE hle (⟨0, hl⟩ : Fin l) = Fin.castSucc (⟨0, hr⟩ : Fin r) := by ext; rfl
    rw [Matrix.submatrix_apply, e0]
    unfold Zhat brS
    have e1 : F.fvec (Fin.castSucc (⟨0, hr⟩ : Fin r)) = F.e ⟨0, hr⟩ := by
      unfold FlagG.fvec; rw [Fin.snoc_castSucc]
    rw [e1]
    exact r_e_perp F _ (h ▸ r_fvec_mem F' _)
  · rfl
end Formalism.MainNotions.BridgeLemma
