-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.detGram_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:22.315682+00:00
-- url     : https://prove2.me/submissions/3d22ad1a-2522-4881-919a-b7746a7d4bd8

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_17.hex_04.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDensB
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Theorems.hex_eb.hex_0b.Thm_ReciprocityTheory_AnForm_P_detGram_line
import Theorems.hex_11.hex_67.Thm_ReciprocityTheory_AnForm_P_contDiff_detGram
import Theorems.hex_69.hex_7b.Thm_ReciprocityTheory_AnForm_P_bracket_eq
import Theorems.hex_44.hex_96.Thm_ReciprocityTheory_AnForm_P_sW_I
import Theorems.hex_89.hex_45.Thm_ReciprocityTheory_AnForm_P_sW_pairs
import Theorems.hex_88.hex_41.Thm_ReciprocityTheory_AnForm_P_coeff2_Gm
import Theorems.hex_cd.hex_2d.Thm_ReciprocityTheory_AnForm_P_deriv2_re_eval_zero
import Theorems.hex_63.hex_9f.Thm_ReciprocityTheory_AnForm_P_levi_eq_lines


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : DetGramLeviStatement := by
  intro N hd hd0 m hm w
  have hC := contDiff_detGram N hd m hm
  have hl : ∀ v, (fun s : ℝ => detGram N hd m hm (s • v)) =
      fun s : ℝ => ((Gm N hd m hm v).det.eval (s : ℂ)).re := fun v => funext (detGram_line N hd m hm v)
  rw [levi_eq_lines hC, hl, hl, deriv2_re_eval_zero, deriv2_re_eval_zero, coeff2_Gm N hd hd0 m hm,
    coeff2_Gm N hd hd0 m hm, bracket_eq, bracket_eq, sW_I, ← sW_pairs, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring
end ReciprocityTheory.AnForm.P
