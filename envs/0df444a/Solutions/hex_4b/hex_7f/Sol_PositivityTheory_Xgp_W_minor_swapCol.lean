-- Prove2me | solution 1 for PositivityTheory.Xgp.W.minor_swapCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:35:24.744519+00:00
-- url     : https://prove2.me/submissions/8532e9a6-867e-4a8b-ba39-0fdf44eeaf16

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_of_card_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W
theorem _root_.solution (A : Matrix (Fin N) (Fin N) R) (I S : Finset (Fin N)) {ca cb : Fin N} (hca : ca ∈ S)
    (hS : ∀ c ∈ S, c ≤ ca) (hcb : ca < cb) :
    minorIJ A I (insert cb (S.erase ca)) = minorIJ (A.updateCol ca fun r => A r cb) I S := by
  have hn : cb ∉ S.erase ca := fun h => absurd (hS _ (Finset.mem_of_mem_erase h)) (not_le.2 hcb)
  have hcard : (insert cb (S.erase ca)).card = S.card := by
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hca]
  by_cases e : I.card = S.card
  · rw [minorIJ_eq_det _ _ _ _ e hcard, minorIJ_eq_det _ _ _ _ e rfl]
    have hf : (fun x => if S.orderEmbOfFin rfl x = ca then cb else S.orderEmbOfFin rfl x) =
        (insert cb (S.erase ca)).orderEmbOfFin hcard := by
      refine Finset.orderEmbOfFin_unique hcard (fun x => ?_) fun x y hxy => ?_
      · split_ifs with h
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, Finset.orderEmbOfFin_mem _ _ _⟩)
      · have h1 := (S.orderEmbOfFin rfl).strictMono hxy
        have h2 := hS _ (Finset.orderEmbOfFin_mem S rfl y)
        split_ifs with h h' h'
        · rw [h, h'] at h1; exact absurd h1 (lt_irrefl _)
        · rw [h] at h1; exact absurd h2 (not_le.2 h1)
        · exact (hS _ (Finset.orderEmbOfFin_mem S rfl x)).trans_lt hcb
        · exact h1
    congr 1
    ext x y
    simp only [submatrix_apply, updateCol_apply, ← hf]
    split_ifs <;> rfl
  · rw [minorIJ_of_card_ne _ e, minorIJ_of_card_ne _ (by rwa [hcard])]
end PositivityTheory.Xgp.W
