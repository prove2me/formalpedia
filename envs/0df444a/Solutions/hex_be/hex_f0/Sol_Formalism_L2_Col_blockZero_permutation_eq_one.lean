-- Prove2me | solution 1 for Formalism.L2.Col.blockZero_permutation_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:10.167901+00:00
-- url     : https://prove2.me/submissions/fbbfe0e7-3501-47f8-a3bc-b4d2957d1b1f

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_76.hex_59.Thm_Formalism_L2_Col_blockZero_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {r : ℕ} (h : r ≤ n) (bl : List ℕ) (s : Equiv.Perm (Fin n))
    (hfix : ∀ b : Fin n, b.val < r → s b = b) (hM : permGL κ s ∈ blockUT n κ r bl) :
    blk0 n κ h bl ⟨permGL κ s, hM⟩ = 1 := by
  apply Units.ext
  ext i j
  rw [blockZero_val]
  show pM κ s (Fin.castLE h i) (Fin.castLE h j) = (1 : Matrix (Fin r) (Fin r) κ) i j
  rw [pM_apply, hfix _ (show (Fin.castLE h j).val < r from j.2), Matrix.one_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (by rw [hij])]
  · rw [if_neg hij, if_neg (fun hc => hij (Fin.castLE_injective h hc))]
end Formalism.L2.Col
