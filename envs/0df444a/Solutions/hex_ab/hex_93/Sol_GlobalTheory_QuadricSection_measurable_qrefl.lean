-- Prove2me | solution 1 for GlobalTheory.QuadricSection.measurable_qrefl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:01.706971+00:00
-- url     : https://prove2.me/submissions/9eb7eda9-c8ba-45bb-be86-979e6942ad2c

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory GlobalTheory.QuadricSection
variable {n : Type} [Fintype n] [DecidableEq n]
open MeasureTheory Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.QuadricSection
namespace _root_.GlobalTheory.QuadricSection
theorem _root_.solution (J : Matrix n n ℂ) (x : n → ℂ) (i j : n) :
    Measurable fun y => _root_.GlobalTheory.QuadricSection.qrefl J x y i j := by
  have hd : Continuous fun y : n → ℂ => x - y := by fun_prop
  have hcoef : Measurable fun y => _root_.GlobalTheory.QuadricSection.coef J x y := by
    refine Continuous.measurable ?_
    unfold _root_.GlobalTheory.QuadricSection.coef
    exact (continuous_star.comp hd).dotProduct continuous_const
  have hvec : Continuous fun y : n → ℂ => vecMulVec (x - y) (star (x - y) ᵥ* J) i j := by
    simp only [vecMulVec_apply]
    refine ((continuous_apply i).comp hd).mul ?_
    exact (continuous_apply j).comp ((continuous_star.comp hd).matrix_vecMul continuous_const)
  simp only [_root_.GlobalTheory.QuadricSection.qrefl, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.sub (hcoef.inv.mul hvec.measurable)
end _root_.GlobalTheory.QuadricSection
end GlobalTheory.QuadricSection
