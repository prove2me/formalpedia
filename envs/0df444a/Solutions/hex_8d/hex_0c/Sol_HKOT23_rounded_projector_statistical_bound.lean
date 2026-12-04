-- Prove2me | solution 1 for HKOT23.rounded_projector_statistical_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T10:07:34.943156+00:00
-- url     : https://prove2.me/submissions/a36298ce-797b-43fa-a73d-55bc18d8341d

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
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
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_be.hex_62.Thm_HKOT23_source_statistical_bound
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hSamples : 16*145920*(204*(d:ℝ))/r^2 ≤ (m:ℝ)) (hm : 0 < m)
    (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hR : ∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r/((d:ℝ)+1)) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
    (∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
    (HKOT23.measuredBatchLaw m μ u).real
      {x | 2*r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        ((((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1)‖} ≤ 1/(d:ℝ)^100 := by
  classical
  intro p lam hTPE
  letI : IsProbabilityMeasure (HKOT23.measuredPairLaw μ u) := HKOT23.measuredPairLaw_probability μ u hu
  letI : IsProbabilityMeasure (HKOT23.measuredBatchLaw m μ u) := by unfold HKOT23.measuredBatchLaw; infer_instance
  have ht := HKOT23.source_statistical_bound hd H μ u hu m r hr hr1 hSamples hTPE
  apply (measureReal_mono (μ := HKOT23.measuredBatchLaw m μ u) ?_).trans ht
  intro x hx
  let s : ℝ := ((d:ℝ)+1)/(m:ℝ)
  let A := s • (∑ t, R (x t).1 (x t).2) - 1
  let L := linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)
  let B := Matrix.vecMulVec u.ofLp (star u.ofLp)
  change 2*r < ‖B-A‖ at hx
  change r < ‖B-L‖
  have hdpos : 0 < (d:ℝ)+1 := by positivity
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ s := (div_pos hdpos hmpos).le
  have he : L-A = s • (∑ t : Fin m, (columnProjector (x t).1.val (x t).2 - R (x t).1 (x t).2)) := by
    change (s • (∑ t, columnProjector (x t).1.val (x t).2) - 1) -
      (s • (∑ t, R (x t).1 (x t).2) - 1) = _
    rw [Finset.sum_sub_distrib,smul_sub]
    abel
  have hnorm : ‖L-A‖ ≤ r := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    calc
      _ ≤ s * ∑ t : Fin m, ‖columnProjector (x t).1.val (x t).2 - R (x t).1 (x t).2‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs
      _ ≤ s * ∑ _ : Fin m, r/((d:ℝ)+1) := by
        apply mul_le_mul_of_nonneg_left _ hs
        exact Finset.sum_le_sum (fun t _ => by rw [norm_sub_rev]; exact hR _ _)
      _ = r := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [s]
        field_simp
  have htri := norm_sub_le_norm_sub_add_norm_sub B L A
  linarith
