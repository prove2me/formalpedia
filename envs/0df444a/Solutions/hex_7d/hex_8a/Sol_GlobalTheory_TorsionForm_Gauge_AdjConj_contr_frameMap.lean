-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.contr_frameMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:01:14.6608+00:00
-- url     : https://prove2.me/submissions/7a0fa331-e064-47d0-93df-781283023eb1

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
import Theorems.hex_e1.hex_34.Thm_GlobalTheory_T_frameMap_contraction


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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
namespace GlobalTheory.TorsionForm.Gauge.AdjConj
theorem _root_.solution {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) (c : Fin g)
    (w : Ext (n + n + g)) :
    contr (dzb n c) (frameMap n D w) = ∑ d, star (D⁻¹ c d) • frameMap n D (contr (dzb n d) w) := by
  have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hD)
  simp only [GlobalTheory.T.frameMap_contraction n _ hD, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e' : ∀ a, star ((1 : Matrix (Fin g) (Fin g) ℂ) c a) = (1 : Matrix (Fin g) (Fin g) ℂ) c a :=
    fun a => by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : ∀ a, ∑ d, star (D⁻¹ c d) * star (D d a) = if c = a then 1 else 0 := by
    intro a
    rw [← Matrix.one_apply, ← e', ← hinv, Matrix.mul_apply, star_sum]
    simp only [star_mul']
  simp only [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end GlobalTheory.TorsionForm.Gauge.AdjConj
