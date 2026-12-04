-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.cd_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:26:27.765008+00:00
-- url     : https://prove2.me/submissions/2e4d10d0-c266-4077-88e7-95128b5f06a7

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_32.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_cd_lin
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_left__13aa38a1a87a
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {k r : ℕ} (g : E → Fin (2 * r + k + 1) → ℂ) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (c : ℝ) x, g (c • x) = (c : ℂ) • g x) (v : Fin (2 * r + k + 1) → ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => herm (Hpk k r) (g x) v) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => star (herm (Hpk k r) (g x) v)) := by
  refine ⟨cd_lin _ (fun x y => by rw [hadd, P.Qx8.herm_add_left']) (fun c x => by rw [hsmul, P.Qx8.herm_smul_left']),
    cd_lin _ (fun x y => by rw [hadd, P.Qx8.herm_add_left', star_add])
      (fun c x => by rw [hsmul, P.Qx8.herm_smul_left', star_mul', Complex.star_def, Complex.conj_ofReal])⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
