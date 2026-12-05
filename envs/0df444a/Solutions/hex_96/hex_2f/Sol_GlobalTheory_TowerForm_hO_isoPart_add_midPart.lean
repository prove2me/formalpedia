-- Prove2me | solution 1 for GlobalTheory.TowerForm.hO_isoPart_add_midPart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:41.651255+00:00
-- url     : https://prove2.me/submissions/b4cc704e-c55f-43e7-8550-41cfbcb0a6ac

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_6e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePart
import Theorems.hex_14.hex_69.Thm_GlobalTheory_TowerForm_coef_iso_iso
import Theorems.hex_78.hex_24.Thm_GlobalTheory_TowerForm_coef_iso_mid
import Theorems.hex_04.hex_26.Thm_GlobalTheory_TowerForm_coef_mid_iso
import Theorems.hex_f2.hex_74.Thm_GlobalTheory_TowerForm_coef_mid_mid
import Theorems.hex_13.hex_9c.Thm_GlobalTheory_TowerForm_hO_add_left
import Theorems.hex_8f.hex_b5.Thm_GlobalTheory_TowerForm_hO_add_right
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_TowerForm_hO_eq_trace
import Theorems.hex_b5.hex_00.Thm_GlobalTheory_TowerForm_hO_mul_mul
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_TowerForm_trace_swap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TowerForm
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
variable {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
  {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E}
theorem solution (hs : IsIsoSplit V V' C B) (y y' : Mx D W.rank r) (x x' : WO V' W) :
    hO V W (isoPart V W C y + midPart V V' W B x) (isoPart V W C y' + midPart V V' W B x') = hO V' W x x' := by
  rw [hO_add_left, hO_add_right, hO_add_right]
  unfold isoPart midPart
  rw [hO_mul_mul, hO_mul_mul, hO_mul_mul, hO_mul_mul, coef_iso_iso hs, coef_iso_mid hs, coef_mid_iso hs,
    coef_mid_mid hs]
  simp only [Matrix.map_zero, map_zero, Matrix.mul_zero, Matrix.trace_zero, zero_add]
  rw [hO_eq_trace, trace_swap]
