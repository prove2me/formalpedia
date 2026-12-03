-- Prove2me | solution 1 for HKOT23.source_statistical_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:31:12.439562+00:00
-- url     : https://prove2.me/submissions/8920954d-20e2-4ab4-92c3-402d995b7fcc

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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_5e.hex_73.Thm_HKOT23_source_logarithmic_order
import Theorems.hex_2b.hex_87.Thm_HKOT23_tpe_actual_tail_of_parameters
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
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
    (hSamples : 16*145920*(204*(d:ℝ))/r^2 ≤ (m:ℝ)) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
    (∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤ 1/(d:ℝ)^100 := by
  let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
  let N := 204*d
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hNpos : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hs : 16*145920*(N:ℝ)/r^2 ≤ (m:ℝ) := by simpa [N] using hSamples
  have hmR : 0 < (m:ℝ) := (div_pos (by positivity) (pow_pos hr 2)).trans_le hs
  have hprod := (div_le_iff₀ (pow_pos hr 2)).mp hs
  have hsmallR : r^2 ≤ 1 := by nlinarith
  have hmr : (m:ℝ)*r^2 ≤ m := mul_le_of_le_one_right hmR.le hsmallR
  have hsamples : 145920*(N:ℝ) ≤ (m:ℝ) := by linarith
  have hmN : (N:ℝ) ≤ m := by linarith
  have hmNnat : N ≤ m := by exact_mod_cast hmN
  have hN : d+1 ≤ N := by dsimp [N]; omega
  have hm : d+1 ≤ m := hN.trans hmNnat
  have hscale : 145920*(N:ℝ)/(m:ℝ) ≤ r^2/16 := by
    apply (div_le_iff₀ hmR).mpr
    nlinarith
  have horder := HKOT23.source_logarithmic_order d hd
  change 0 < p ∧ p ≤ N ∧ _ at horder
  dsimp only
  intro hTPE
  exact HKOT23.tpe_actual_tail_of_parameters hd H μ u hu m N p hm hN horder.2.1 horder.1
    hsamples (1/(d:ℝ)^100) r (by positivity) hr horder.2.2 hscale _ le_rfl hTPE
