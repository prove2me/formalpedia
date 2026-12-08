-- Prove2me | solution 1 for Formalism.L2.Col.sl_ocbM_ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:38:48.412487+00:00
-- url     : https://prove2.me/submissions/5c35518d-5e13-4492-84a0-2c266276057e

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_00.hex_ad.Thm_Formalism_L2_Col_sl_insEquiv_of_val
import Theorems.hex_a9.hex_8c.Thm_Formalism_L2_Col_insGL_val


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
variable {κ : Type} [CommRing κ] {N c k N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c)
namespace Formalism.L2.Col
theorem _root_.solution (M : GL (Fin N) κ) (p p' : ℕ) (hp : p < N) (hp' : p' < N) :
    ocbM (insGL κ N c k N' hk hN' M) (if p < k then p else p + c) (if p' < k then p' else p' + c) = ocbM M p p' := by
  have b1 : (if p < k then p else p + c) < N' := by split_ifs <;> omega
  have b2 : (if p' < k then p' else p' + c) < N' := by split_ifs <;> omega
  unfold ocbM
  rw [dif_pos ⟨b1, b2⟩, dif_pos ⟨hp, hp'⟩, insGL_val, sl_insEquiv_of_val hk hN' ⟨p, hp⟩ _ rfl,
    sl_insEquiv_of_val hk hN' ⟨p', hp'⟩ _ rfl, Matrix.fromBlocks_apply₁₁]
end Formalism.L2.Col
