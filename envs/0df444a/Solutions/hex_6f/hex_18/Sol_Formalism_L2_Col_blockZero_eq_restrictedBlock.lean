-- Prove2me | solution 1 for Formalism.L2.Col.blockZero_eq_restrictedBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:28:29.567632+00:00
-- url     : https://prove2.me/submissions/490875d8-7bb2-4a83-8112-1ec831e4b4ed

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) {M : GL (Fin n) κ} (hM : M ∈ blockUT n κ r bl)
    (hM' : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r)) : blk0 n κ h bl ⟨M, hM⟩ = Formalism.L2.DIV.upperLeftBlock h M := by
  rw [Formalism.L2.DIV.upperLeftBlock, Formalism.L2.DIV.extendOne_of_mem _ hM']
  apply Units.ext
  rfl
end Formalism.L2.Col
