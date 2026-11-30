-- Prove2me | solution 1 for HcInf.norm_det_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:33:58.828311+00:00
-- url     : https://prove2.me/submissions/27fdc0cf-48f7-4991-8219-b13543e30a88

import Definitions.hex_cd.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousAdelicGL2Det
import Definitions.hex_8b.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHua

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P Q : ℕ}
local notation "Mat" => Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ
namespace HcInf
theorem _root_.solution (h : UpqT P Q) : ‖(UpqT.mat h).det‖ = 1 := by
  have hg : HcS.UG.cT (starRingEnd ℂ) (UpqT.mat h) * HcS.UG.Jpq P Q * UpqT.mat h = HcS.UG.Jpq P Q := h.2
  have hd := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul] at hd
  have hcT : (HcS.UG.cT (starRingEnd ℂ) (UpqT.mat h)).det = starRingEnd ℂ (UpqT.mat h).det := by
    unfold HcS.UG.cT
    rw [Matrix.det_transpose]
    exact (RingHom.map_det _ _).symm
  have hJ : (HcS.UG.Jpq P Q).det ≠ 0 := by
    unfold HcS.UG.Jpq
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [hcT] at hd
  have h1 : starRingEnd ℂ (UpqT.mat h).det * (UpqT.mat h).det = 1 := by
    have h0 : (starRingEnd ℂ (UpqT.mat h).det * (UpqT.mat h).det - 1) * (HcS.UG.Jpq P Q).det = 0 := by
      linear_combination hd
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd h0 hJ
  have h3 : ‖(UpqT.mat h).det‖ ^ 2 = 1 := by
    have h2 := Complex.normSq_eq_conj_mul_self (z := (UpqT.mat h).det)
    rw [h1] at h2
    have h' : Complex.normSq (UpqT.mat h).det = 1 := by exact_mod_cast h2
    rwa [Complex.normSq_eq_norm_sq] at h'
  have h5 := norm_nonneg (UpqT.mat h).det
  exact le_antisymm (by nlinarith) (by nlinarith)
end HcInf
