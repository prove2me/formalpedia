-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StationaryPhaseModel.E_ph_sym
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:45:58.556626+00:00
-- url     : https://prove2.me/submissions/de92f868-3d9c-45ff-a5cc-5c2748a789aa

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_25.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussianHessianIntegral
import Definitions.hex_42.hex_37.Def_Lemmata_GeneralBFactSecondBisForm_Goal1
import Definitions.hex_47.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StationaryPhaseModel
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_04.hex_a8.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm
import Theorems.hex_d6.hex_af.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_E_hess_le
import Theorems.hex_3e.hex_de.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_E_ph_fderiv
import Theorems.hex_8f.hex_53.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_E_dphi_sym
import Theorems.hex_da.hex_d8.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_E_wt_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G MeasureTheory Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StationaryPhaseModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Formalism.FourierDecayAlt.P.StationaryPhaseModel
theorem _root_.solution {φ : E → ℝ} {N : ℕ} (hN : 1 ≤ N) (hφ : ContDiff ℝ (N + 1 : ℕ) φ) {r Γ σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hc : fderiv ℝ φ 0 = 0)
    (hb : ∀ x ∈ Metric.closedBall (0 : E) r, ∀ i : ℕ, i ≤ N + 1 → ‖iteratedFDeriv ℝ i φ x‖ ≤ Γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Sym (Metric.closedBall (0 : E) r) (wt σ) 1 N (Γ + Γ * (r + 1) ^ N)
      (fderiv ℝ (fun y => quad φ y + s * E_P φ y)) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by exact_mod_cast (by omega : 2 ≤ N + 1))
  rw [E_ph_fderiv hφ2]
  have h1 := Sym.const_smul (1 - s)
    (Sym.clm (A := Metric.closedBall (0 : E) r) (N := N) (fderiv ℝ (fderiv ℝ φ) 0) hσ)
  have h2 := Sym.const_smul s (E_dphi_sym hN hφ hr hσ hσ1 hc hb)
  have hB := E_hess_le (by omega : 2 ≤ N + 1) hr hb
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hB
  refine Sym.mono (fun x _ => E_wt_pos hσ x) (h1.add h2) le_rfl ?_
  have a1 : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have a2 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have p : 0 ≤ Γ * (r + 1) ^ N := by positivity
  have e1 : |1 - s| * ‖fderiv ℝ (fderiv ℝ φ) 0‖ ≤ 1 * Γ := mul_le_mul a1 hB (norm_nonneg _) zero_le_one
  have e2 : |s| * (Γ * (r + 1) ^ N) ≤ 1 * (Γ * (r + 1) ^ N) := mul_le_mul_of_nonneg_right a2 p
  linarith
end Formalism.FourierDecayAlt.P.StationaryPhaseModel
