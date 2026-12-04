-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.rdV_kr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:20:38.663191+00:00
-- url     : https://prove2.me/submissions/df470211-c903-4da4-9410-95031f0d8836

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_27.hex_11.Thm_Formalism_FourierDecayAlt_P_PBG_kr_rightEq
import Theorems.hex_c3.hex_50.Thm_Formalism_FourierDecayAlt_Q_QRR_dag_smul
import Theorems.hex_6f.hex_2c.Thm_Formalism_FourierDecayAlt_Q_QRR_exp_mem_nlev
import Theorems.hex_04.hex_d1.Thm_Formalism_FourierDecayAlt_Q_QRR_hasDerivAt_psi
import Theorems.hex_ac.hex_1a.Thm_Formalism_FourierDecayAlt_Q_QRR_pat_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.Q.QRR
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x : B.Mat k r) (l : Fin r)
    (X : B.Mat k r) (hX : Pat k r l X) (hS : dag k r X = -X) :
    RdV X (Kr Bs F) x = (ell k r Bs.z' X - star (ell k r Bs.z' X)) • Kr Bs F x := by
  unfold RdV
  have hfun : (fun t : ℝ => Kr Bs F (x * NormedSpace.exp ((t : ℂ) • X))) =
      fun t : ℝ => psi k r Bs.z' cStd (NormedSpace.exp ((t : ℂ) • X)) • Kr Bs F x := by
    funext t
    apply kr_rightEq
    apply (exp_mem_nlev (pat_smul _ hX) _).1
    rw [dag_smul, hS, Complex.star_def, Complex.conj_ofReal, smul_neg]
  rw [hfun]
  exact ((hasDerivAt_psi Bs.z' Bs.z'_mem X).smul_const (Kr Bs F x)).deriv
end Formalism.FourierDecayAlt.P.PBG
