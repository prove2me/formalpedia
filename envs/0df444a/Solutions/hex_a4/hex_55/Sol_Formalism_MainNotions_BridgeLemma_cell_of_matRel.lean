-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cell_of_matRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:03:03.753279+00:00
-- url     : https://prove2.me/submissions/21ea70c3-018a-41ae-8556-0242f8c0cd1e

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
open Formalism.MainNotions.S Matrix
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h1 : RelevanceUnipotentInvariant) (h2 : ColumnScalingBruhatShape) (h3 : BruhatDecomposition) (h4 : RelevantMonomialConsecutive) (h5 : MonomialMatrixIsPoint)
    {K : Type} [Field K] [StarRing K] {n r : ℕ} (hn : n ≤ r + 1) (Z : Matrix (Fin n) (Fin n) K) (hdet : Z.det ≠ 0)
    (hrel : MatRel Z) : ∃ p : Point K n, IsInCell (fun a b => (-1 : K) ^ (r - b.val) * Z a b) p := by
  obtain ⟨L, U, σ, t, hL, hU, hσ, ht, hZ⟩ := h3 K n Z hdet
  have hm : MatRel (mono σ t) := h1 K n L (mono σ t) U hL hU (hZ ▸ hrel)
  have hc := h4 K n σ t hσ ht hm
  have hε : ∀ b : Fin n, ((-1 : K) ^ (r - b.val)) ≠ 0 := fun b => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  obtain ⟨U', hU', hE⟩ := h2 K n (fun b => (-1 : K) ^ (r - b.val)) L U σ t hε hU
  obtain ⟨p, hp⟩ := h5 K n σ (fun b => (-1 : K) ^ (r - b.val) * t b) hσ (fun b => mul_ne_zero (hε b) (ht b)) (by
    intro c b hcb hv
    obtain ⟨e1, e2⟩ := hc c b hcb hv
    refine ⟨e1, ?_⟩
    have hb : b.val < n := b.isLt
    have e3 : r - c.val = (r - b.val) + 1 := by omega
    rw [e2, e3, pow_succ]
    ring)
  refine ⟨p, L, U', hL, hU', ?_⟩
  rw [hp, ← hE, hZ]
end Formalism.MainNotions.BridgeLemma
