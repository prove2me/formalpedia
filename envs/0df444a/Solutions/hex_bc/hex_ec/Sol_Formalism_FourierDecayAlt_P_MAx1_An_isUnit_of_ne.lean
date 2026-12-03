-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.isUnit_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:56.871684+00:00
-- url     : https://prove2.me/submissions/e30d4f9b-2935-4374-bf30-85be3032a267

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (f : SmQ r TT) (h : ∀ q, (f : Qp r TT → ℂ) q ≠ 0) : IsUnit f := by
  have hs : ContDiffOn ℝ sm (fun x => (ext (f : Qp r TT → ℂ) x)⁻¹) (Qset r TT) :=
    (f.2 : ContDiffOn ℝ sm (ext (f : Qp r TT → ℂ)) (Qset r TT)).inv fun x hx => by
      rw [ext_of_mem _ hx]; exact h _
  let g : SmQ r TT := ⟨fun q => ((f : Qp r TT → ℂ) q)⁻¹, hs.congr fun x hx => by simp [ext, hx]⟩
  have h1 : f * g = 1 := by
    apply Subtype.ext; funext q
    show (f : Qp r TT → ℂ) q * ((f : Qp r TT → ℂ) q)⁻¹ = 1
    exact mul_inv_cancel₀ (h q)
  exact ⟨⟨f, g, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
end Formalism.FourierDecayAlt.P.MAx1.An
