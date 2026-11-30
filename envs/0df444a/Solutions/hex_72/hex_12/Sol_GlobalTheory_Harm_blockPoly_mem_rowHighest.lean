-- Prove2me | solution 1 for GlobalTheory.Harm.blockPoly_mem_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:13:00.399907+00:00
-- url     : https://prove2.me/submissions/40bf851b-14d7-477b-b3c3-afa33447202e

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_Harm_rowAdd_blockPoly
import Theorems.hex_53.hex_4d.Thm_GlobalTheory_Harm_blockPoly_isWeightedHomogeneous
import Theorems.hex_51.hex_d6.Thm_GlobalTheory_Harm_isHarmonic_blockPoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
variable {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {P : Poly R T p q κ}
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (col : T → (i : Fin p) → Fin (i.val + 1) → κ)
    (col' : T → (i : Fin q) → Fin (i.val + 1) → κ)
    (h : ∀ t i j a b, c t i ≠ 0 → c' t j ≠ 0 → col t i a ≠ col' t j b) :
    blockPoly R c c' col col' ∈ rowHighest R c c' :=
  mem_rowHighest_of_rowWeight (isHarmonic_blockPoly c c' col col' h)
    (fun w => blockPoly_isWeightedHomogeneous w c c' col col')
    fun t _ _ hr _ => rowAdd_blockPoly t hr _ c c' col col'
end GlobalTheory.Harm
