-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.ev_zero_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:02.044239+00:00
-- url     : https://prove2.me/submissions/09b7c2c4-0dcb-4295-8e58-d833e7e9b319

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution {h : S τ} {ε : ℝ} (hε : 0 < ε) (h0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ ε → ev h q = 0)
    {x : E 0} (hx : x ∉ Qset 0 τ) : ext h.1 =ᶠ[nhds x] fun _ => 0 := by
  have hx' : Complex.normSq x.2 - τ < ε := by
    have : ¬ τ < Complex.normSq x.2 := fun h' => hx ⟨fun l => l.elim0, h'⟩
    linarith [not_lt.1 this]
  have ho : IsOpen {y : E 0 | Complex.normSq y.2 - τ < ε} :=
    isOpen_lt ((Complex.continuous_normSq.comp continuous_snd).sub continuous_const) continuous_const
  filter_upwards [ho.mem_nhds hx'] with y hy
  by_cases hy' : y ∈ Qset 0 τ
  · rw [ext_of_mem _ hy']; exact h0 ⟨y, hy'⟩ (le_of_lt hy)
  · simp [ext, hy']
end Formalism.FourierDecayAlt.P.MAx2.R2
