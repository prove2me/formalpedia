-- Prove2me | solution 1 for Formalism.L2.Col.rld_blkDet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:00.520907+00:00
-- url     : https://prove2.me/submissions/916396ca-ee15-448a-a4be-40aa21734159

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Theorems.hex_d6.hex_9b.Thm_Formalism_L2_Col_rld_coarse_eq
import Theorems.hex_15.hex_2a.Thm_Formalism_L2_Col_rld_blockUT_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t) (c : ℕ) {M : GL (Fin n) κ}
    (hM : M ∈ blockUT n κ r (List.replicate s t)) :
    blkDet n κ (coarse r (List.replicate s t)) c ⟨M, hM⟩ = Formalism.L2.DIV.dBlk (Formalism.L2.DIV.blkOf r t) c M := by
  have hM' : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t) := by
    rw [← rld_blockUT_eq ht hn]
    exact hM
  rw [Formalism.L2.DIV.dBlk, Formalism.L2.DIV.extendOne_of_mem _ hM']
  apply Units.ext
  have key : ∀ b : Fin n → ℕ, b = Formalism.L2.DIV.blkOf r t →
      ((M : Matrix (Fin n) (Fin n) κ).toSquareBlock b c).det = ((M : Matrix (Fin n) (Fin n) κ).submatrix
        (Subtype.val : {a : Fin n // Formalism.L2.DIV.blkOf r t a = c} → Fin n) Subtype.val).det := by
    rintro b rfl
    rfl
  exact key _ (rld_coarse_eq ht hn)
end Formalism.L2.Col
