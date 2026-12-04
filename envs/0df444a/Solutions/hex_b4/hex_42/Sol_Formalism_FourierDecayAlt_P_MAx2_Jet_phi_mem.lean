-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:53:48.232069+00:00
-- url     : https://prove2.me/submissions/5ed685f3-3ec9-4837-8f31-65f9034383c3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_b5.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_psi_smooth
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) (n : ℕ) :
    (fun x : Qp P.r P.TT => ((LE.ld n φ (Gq P x) : ℝ) : ℂ)) ∈ smSub P.r P.TT := by
  have h1 : ContDiffOn ℝ sm (fun x => Real.log (Gr P x)) (Qset P.r P.TT) :=
    (Gr_smooth P).contDiffOn.log fun x hx => (Gq_pos P ⟨x, hx⟩).ne'
  have h2 : ContDiffOn ℝ sm
      (fun x => ((iteratedDeriv n (fun u => φ (Real.exp u)) (Real.log (Gr P x)) : ℝ) : ℂ)) (Qset P.r P.TT) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((psi_smooth hφ n).comp_contDiffOn h1)
  exact h2.congr fun x hx => by rw [ext_of_mem _ hx]; rfl
end Formalism.FourierDecayAlt.P.MAx2.Jet
