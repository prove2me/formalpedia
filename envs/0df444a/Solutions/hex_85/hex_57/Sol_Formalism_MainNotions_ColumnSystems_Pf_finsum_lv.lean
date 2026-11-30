-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finsum_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:57.284561+00:00
-- url     : https://prove2.me/submissions/44c36786-2174-477d-9b81-1278d449bcad

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Theorems.hex_ab.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Lv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (f : (Fin D.T.t → ℕ) × ℕ → ℕ) :
    (∑ᶠ x : (Fin D.T.t → ℕ) × ℕ, if D.LevelOK x.1 x.2 then f x else 0) = ∑ x ∈ Lv D, f x := by
  rw [finsum_eq_sum_of_support_subset (s := Lv D)]
  · exact Finset.sum_congr rfl fun x hx => if_pos ((mem_Lv D x).1 hx)
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, mem_Lv]
    by_contra h
    exact hx (if_neg h)
end Formalism.MainNotions.ColumnSystems.Pf
