-- Prove2me | solution 1 for Formalism.L2.Col.colLevS_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:31.658228+00:00
-- url     : https://prove2.me/submissions/fbffe656-d03d-4c6a-87f6-fc390d64ea94

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_70.hex_e4.Thm_Formalism_L2_Col_gll_N
import Theorems.hex_1a.hex_93.Thm_Formalism_L2_Col_gll_t_pos
import Theorems.hex_f9.hex_48.Thm_Formalism_L2_Col_gll_Nm
import Theorems.hex_23.hex_2c.Thm_Formalism_L2_Col_colLevS_of_lt
import Theorems.hex_99.hex_79.Thm_Formalism_L2_Col_colLevS_top_H
import Theorems.hex_af.hex_c9.Thm_Formalism_L2_Col_glm_InJ_false
import Theorems.hex_89.hex_a0.Thm_Formalism_L2_Col_glm_InJ_map
import Theorems.hex_a2.hex_f4.Thm_Formalism_L2_Col_glm_InJ_true
import Theorems.hex_63.hex_ff.Thm_Formalism_L2_Col_glm_fixCol_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} (hj : j ≤ R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k')
    (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    M ∈ (colLevS Ch j w).H ↔
      InJ (aOf R j) R.t (fcOf R j) (decide (j = R.m)) ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
  rw [glm_InJ_map]
  have ht := gll_t_pos R
  by_cases h1 : j + 1 < R.m
  · have ha : aOf R j = R.k + j := if_pos (by omega)
    have hf : fcOf R j = R.N j := if_neg (by omega)
    have hd : decide (j = R.m) = false := decide_eq_false (by omega)
    rw [ha, hf, hd, glm_InJ_false (j := j) ht (by rw [gll_N]; omega), glm_fixCol_top le_rfl, inf_top_eq, colLevS_of_lt Ch h1]
    unfold colLev
    rw [if_pos (by omega)]
  · by_cases h2 : j + 1 = R.m
    · have ha : aOf R j = R.k + j := if_pos (by omega)
      have hf : fcOf R j = R.k := if_pos (by omega)
      have hd : decide (j = R.m) = false := decide_eq_false (by omega)
      rw [ha, hf, hd, glm_InJ_false (j := j) ht (by rw [gll_N]; omega)]
      unfold colLevS
      rw [if_neg h1, if_pos h2]
    · have hjm : j = R.m := by omega
      subst hjm
      have ha : aOf R R.m = R.r := if_neg (by omega)
      have hf : fcOf R R.m = R.k := if_pos (by omega)
      have hd : decide (R.m = R.m) = true := decide_eq_true rfl
      rw [ha, hf, hd, glm_InJ_true (j := R.m) ht (gll_Nm R), colLevS_top_H Ch le_rfl]
      rfl
end Formalism.L2.Col
