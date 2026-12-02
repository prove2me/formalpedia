-- Prove2me | solution 1 for HKOT23.BHH.integral_matrix_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:52.192214+00:00
-- url     : https://prove2.me/submissions/c5e293ae-0d9e-45d5-afe7-2e8e3f60a949

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem solution {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (F : Ω → Matrix I I ℂ)
    (hF : ∀ i j,Integrable (fun x => F x i j) μ) (A B : Matrix I I ℂ) :
    (Matrix.of fun i j => ∫ x,(A*F x*B) i j ∂μ)=
      A*(Matrix.of fun i j => ∫ x,F x i j ∂μ)*B := by
  classical
  ext i j
  simp only [Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => ((hF l k).const_mul (A i l)).mul_const (B k j)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => ((hF l k).const_mul (A i l)).mul_const (B k j))]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_mul_const,integral_const_mul]
