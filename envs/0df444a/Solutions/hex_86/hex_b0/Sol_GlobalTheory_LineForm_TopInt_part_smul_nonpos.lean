-- Prove2me | solution 1 for GlobalTheory.LineForm.TopInt.part_smul_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:46.077629+00:00
-- url     : https://prove2.me/submissions/3c807304-7aa0-4098-86f5-21b88fdee94b

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Theorems.hex_fd.hex_1c.Thm_GlobalTheory_LineForm_TopInt_reDens_smul
import Theorems.hex_f5.hex_3a.Thm_GlobalTheory_LineForm_TopInt_part_eq
import Theorems.hex_29.hex_75.Thm_GlobalTheory_LineForm_TopInt_good_lin
import Theorems.hex_88.hex_f3.Thm_GlobalTheory_LineForm_TopInt_G_smul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal
open GlobalTheory.CxForm GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.TopInt
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M]
variable [BorelSpace M] [SecondCountableTopology M]
namespace GlobalTheory.LineForm.TopInt
theorem _root_.solution {α : A.Fld} (hα : A.IsForm α) {t : ℝ} (ht : t ≤ 0) (ε : ℤˣ) :
    A.part ((t : ℂ) • α) ε = ENNReal.ofReal (-t) • A.part α (-ε) := by
  rw [part_eq A ((t : ℂ) • α) ε (fun i v => (-t) * ((((-ε : ℤˣ) : ℤ) : ℝ) * A.reDens α i v))
      fun i v => by rw [reDens_smul, Units.val_neg, Int.cast_neg]; ring,
    part_eq A α (-ε) (fun i v => (((-ε : ℤˣ) : ℤ) : ℝ) * A.reDens α i v) fun _ _ => rfl,
    G_smul A (good_lin A hα _) (neg_nonneg.2 ht)]
end GlobalTheory.LineForm.TopInt
