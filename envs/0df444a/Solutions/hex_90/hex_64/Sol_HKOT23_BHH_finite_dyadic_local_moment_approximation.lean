-- Prove2me | solution 1 for HKOT23.BHH.finite_dyadic_local_moment_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:27:58.273136+00:00
-- url     : https://prove2.me/submissions/16acb0ed-28c1-4cd1-8e93-f5c2b8773b63

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_57.Thm_HKOT23_BHH_dyadic_seed_gap_budget
import Theorems.hex_98.hex_03.Thm_HKOT23_BHH_finite_local_moment_approximation
import Theorems.hex_a0.hex_82.Thm_HKOT23_BHH_finite_uniform_average_approximation
import Theorems.hex_5d.hex_58.Thm_HKOT23_tpeMomentMatrix_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)







end HKOT23.GKKT

namespace HKOT23



/-- Each actual unitary moment operator has norm one. -/
theorem unitaryMomentMap_norm {d : ℕ} (hd : 0 < d) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ‖unitaryMomentMap d k U‖=1 := by
  let i : Fin d := ⟨0,hd⟩
  letI : Nonempty (MomentIndex d k) := ⟨((i,i),((fun _ => i),(fun _ => i)))⟩
  rw [unitaryMomentMap,Matrix.l2_opNorm_toEuclideanCLM]
  exact CStarRing.norm_of_mem_unitary (tpeMomentMatrix_unitary U.val U.property)

end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {d : ℕ} (hd : 0 < d) (t : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2*(t+1)^(2*d^2)+1 ∧
      ∃ gates : Fin N → Matrix.unitaryGroup (Fin d) ℂ,
        let s := ⌈Real.log (4*(N:ℝ)/eps)/Real.log 2⌉₊
        ∃ sample : QAlgorithms.Qubits s → Fin N,
          ∀ k : Fin t, ‖(1/((2^s:ℕ):ℝ)) •
              (∑ r : QAlgorithms.Qubits s, HKOT23.unitaryMomentMap d k (gates (sample r)))-
            HKOT23.averagedMoment d k μ‖ < eps := by
  classical
  obtain ⟨N,hN,hcard,gates,w,hw,hsum,hmodel⟩ :=
    HKOT23.BHH.finite_local_moment_approximation d t μ (eps/2) (by positivity)
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let T := fun i : Fin N => fun k : Fin t => HKOT23.unitaryMomentMap d k (gates i)
  have hT (i : Fin N) : ‖T i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro k
    exact (HKOT23.unitaryMomentMap_norm hd k (gates i)).le
  let s := ⌈Real.log (4*(N:ℝ)/eps)/Real.log 2⌉₊
  have hbudget : 4*(N:ℝ) ≤ ((2^s:ℕ):ℝ)*eps := HKOT23.BHH.dyadic_seed_gap_budget N hN eps heps
  obtain ⟨sample,hs⟩ := HKOT23.BHH.finite_uniform_average_approximation w hw hsum T hT (2^s) (by positivity)
  have he : (∑ r : QAlgorithms.Qubits s, T (sample (QAlgorithms.bitsEquivFin s r)))=
      ∑ r : Fin (2^s), T (sample r) :=
    (QAlgorithms.bitsEquivFin s).sum_comp (fun r => T (sample r))
  have hround : 2*(N:ℝ)/((2^s:ℕ):ℝ) ≤ eps/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ((2^s:ℕ):ℝ))).mpr
    linarith
  have hs' : ‖(1/((2^s:ℕ):ℝ)) • (∑ r : Fin (2^s), T (sample r))-∑ i, w i • T i‖ ≤ eps/2 :=
    hs.trans (by simpa only [Fintype.card_fin] using hround)
  refine ⟨N,hN,hcard,gates,fun r => sample (QAlgorithms.bitsEquivFin s r),?_⟩
  intro k
  have hp := (norm_le_pi_norm ((1/((2^s:ℕ):ℝ)) • (∑ r : Fin (2^s), T (sample r))-
    ∑ i, w i • T i) k).trans hs'
  have hm := hmodel k
  have htri : ‖(1/((2^s:ℕ):ℝ)) • (∑ r : Fin (2^s), HKOT23.unitaryMomentMap d k (gates (sample r)))-
      HKOT23.averagedMoment d k μ‖ ≤
      ‖(1/((2^s:ℕ):ℝ)) • (∑ r : Fin (2^s), HKOT23.unitaryMomentMap d k (gates (sample r)))-
        ∑ i, w i • HKOT23.unitaryMomentMap d k (gates i)‖+
      ‖(∑ i, w i • HKOT23.unitaryMomentMap d k (gates i))-HKOT23.averagedMoment d k μ‖ := by
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hfinal : ‖(1/((2^s:ℕ):ℝ)) • (∑ r : Fin (2^s), HKOT23.unitaryMomentMap d k (gates (sample r)))-
      HKOT23.averagedMoment d k μ‖ < eps := by
    simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,T] at hp
    linarith
  have heK := congrFun he k
  simp only [Finset.sum_apply,T] at heK
  dsimp only [s] at heK hfinal ⊢
  simpa only [heK] using hfinal
