-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_newer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:54:46.779126+00:00
-- url     : https://prove2.me/submissions/e32d4d15-1d77-4482-b8a1-2ad794f817b8

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_73.hex_aa.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_ev_dec
import Theorems.hex_e1.hex_b7.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_ev_mem
import Theorems.hex_85.hex_da.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_get
import Theorems.hex_98.hex_bf.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_Arow_low


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x : ℤ) (l : ℕ) (hl : l < r) (y : ℤ)
    (hy : posOf n' y ∈ F.TT ∧ Even y) (hyx : y < x) (h : Arow F x l < y) : ∃ l' < l, y = Arow F x l' := by
  have hlow := bk_Arow_low F x l
  have hm : y ∈ evensBefore F x := (dv_ev_mem F x y).2 ⟨⟨by omega, hyx⟩, hy⟩
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.1 hm
  have hil : i < l := by
    by_contra hc
    rw [dv_Arow_get hV hn hr x l hl] at h
    rcases Nat.eq_or_lt_of_le (not_lt.1 hc) with e | e
    · subst e; omega
    · have := (List.pairwise_iff_getElem.1 (dv_ev_dec F x)) l i (dv_len hV hn hr x l hl) hi e
      omega
  exact ⟨i, hil, by rw [dv_Arow_get hV hn hr x i (by omega)]; exact hiy.symm⟩
end Formalism.MainNotions.G.symbolGeneratorData
