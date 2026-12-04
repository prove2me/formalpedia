-- Prove2me | solution 1 for Formalism.L2.Col.colLevSym_mid_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:57:56.731085+00:00
-- url     : https://prove2.me/submissions/dfc27b33-3279-48ca-9a44-d9ac0f1d284d

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_60.hex_5b.Thm_Formalism_L2_Col_insGL_map_eq_extMon
import Theorems.hex_3a.hex_38.Thm_P2M_Formalism_L2_Col_mem_HJsym_iff_InJSym__ad02dbb1c15e
import Theorems.hex_c0.hex_d2.Thm_Formalism_L2_Col_colLevSym_mid_H
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
import Theorems.hex_46.hex_2c.Thm_Formalism_L2_Col_t_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} (h0 : j ≠ 0) (h1 : j + 1 < R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k')
    (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    M ∈ (colLevSym Ch j w).H ↔
      Formalism.L2.Forms.InJSym R.k R.rS R.t false (Formalism.L2.Forms.extMon k' (R.N j) R.k (R.m - 1 - j) (colK_le_N R j)
        ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e)) := by
  rw [colLevSym_mid_H Ch h0 h1 w, Subgroup.mem_comap,
    mem_HJsym_iff_InJSym' e (r_eq_sym R) (t_pos R) (by rw [← Y_eq_X_add (by omega)]; omega) _, insGL_map_eq_extMon]
end Formalism.L2.Col
