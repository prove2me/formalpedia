-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.fd_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:37.48034+00:00
-- url     : https://prove2.me/submissions/4cf58c9f-93ec-4061-8f8b-53253c80a9ba

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_dc.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_gg
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) (q : Qp 0 τ) (e : E 0) :
    fderiv ℝ (ext (phiS (τ := τ) hφ).1) q.1 e =
      ((LE.ld 1 φ (Gf τ q.1) / Gf τ q.1 : ℝ) : ℂ) * fderiv ℝ (ext (gg : S τ).1) q.1 e := by
  have hG : HasFDerivAt (Gf τ) (fderiv ℝ (Gf τ) q.1) q.1 := (Gf_smooth.differentiable (by simp [sm]) q.1).hasFDerivAt
  have hψ : HasDerivAt (fun u => φ (Real.exp u)) (LE.ld 1 φ (Gf τ q.1)) (Real.log (Gf τ q.1)) := by
    rw [LE.ld, iteratedDeriv_one]
    exact ((hφ.differentiable (by simp)) _).hasDerivAt
  have h1 := (hψ.comp _ (Real.hasDerivAt_log (Gf_pos q).ne')).comp_hasFDerivAt q.1 hG
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp q.1 h1
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp q.1 hG
  have e1 : ext (phiS (τ := τ) hφ).1 =ᶠ[nhds q.1]
      (Complex.ofRealCLM ∘ ((fun u => φ (Real.exp u)) ∘ Real.log) ∘ Gf τ) := by
    filter_upwards [(Qset_open 0 τ).mem_nhds q.2] with y hy
    rw [ext_of_mem _ hy]
    simp [phiS, Real.exp_log (Gf_pos ⟨y, hy⟩)]
  have e2 : ext (gg : S τ).1 =ᶠ[nhds q.1] (Complex.ofRealCLM ∘ Gf τ) := by
    filter_upwards [(Qset_open 0 τ).mem_nhds q.2] with y hy
    rw [ext_of_mem _ hy]
    have := ev_gg (τ := τ) ⟨y, hy⟩
    rw [Complex.mul_conj] at this
    show ev gg ⟨y, hy⟩ = _
    rw [this]; simp [Gf]
  rw [e1.fderiv_eq, e2.fderiv_eq, h2.fderiv, h3.fderiv]
  simp [div_eq_mul_inv]
end Formalism.FourierDecayAlt.P.MAx2.J0
