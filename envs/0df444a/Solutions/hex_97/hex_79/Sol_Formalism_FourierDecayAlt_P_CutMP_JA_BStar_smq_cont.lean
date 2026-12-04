-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.smq_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:22:25.811001+00:00
-- url     : https://prove2.me/submissions/d503bc00-94b7-495e-8f24-a92344e816d8

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (f : SmQ P.r P.TT) : Continuous (f : Qp P.r P.TT → ℂ) := by
  have h := (f.2 : ContDiffOn ℝ sm (ext (f : Qp P.r P.TT → ℂ)) (Qset P.r P.TT)).continuousOn
  have e : (f : Qp P.r P.TT → ℂ) = ext (f : Qp P.r P.TT → ℂ) ∘ Subtype.val :=
    funext fun q => (ext_of_mem _ q.2).symm
  rw [e, continuous_iff_continuousAt]
  intro q
  exact (h.continuousAt ((Qset_open _ _).mem_nhds q.2)).comp continuous_subtype_val.continuousAt
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
