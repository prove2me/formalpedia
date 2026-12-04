-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.psd_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:34.152619+00:00
-- url     : https://prove2.me/submissions/2da1bab8-94eb-44c3-8e9f-0e58dd53d0ad

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_8e.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBL_swap3
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4e.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBA_psd_iff_qf
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {α N : Type} [Fintype N] {Y : Finset α} (A : N → α → α → ℂ) (θ : N → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hθ : ∀ n, 0 ≤ θ n) (hA : ∀ n, TB.PSDOn Y (A n)) :
    TB.PSDOn Y (fun p q => (M : ℂ) * ∑ n, (θ n : ℂ) * A n p q) := by
  rw [PBA.psd_iff_qf]
  refine ⟨fun a ha b hb => ?_, fun c => ?_⟩
  · rw [map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, ((PBA.psd_iff_qf Y (A n)).1 (hA n)).1 a ha b hb]
  · have e : PBA.qf Y (fun p q => (M : ℂ) * ∑ n, (θ n : ℂ) * A n p q) c =
        (M : ℂ) * ∑ n, (θ n : ℂ) * PBA.qf Y (A n) c := by
      unfold PBA.qf
      have e' : ∀ x y, conj (c x) * ((M : ℂ) * ∑ n, (θ n : ℂ) * A n x y) * c y =
          ∑ n, (M : ℂ) * ((θ n : ℂ) * (conj (c x) * A n x y * c y)) := by
        intro x y
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ => by ring
      simp_rw [e']
      rw [swap3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [e, Complex.re_ofReal_mul, Complex.re_sum]
    refine mul_nonneg hM (Finset.sum_nonneg fun n _ => ?_)
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (hθ n) (((PBA.psd_iff_qf Y (A n)).1 (hA n)).2 c)
end Formalism.FourierDecayAlt.P.PBL
