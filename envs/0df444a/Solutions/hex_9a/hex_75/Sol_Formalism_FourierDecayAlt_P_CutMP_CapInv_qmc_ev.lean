-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapInv.qmc_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:59:39.138243+00:00
-- url     : https://prove2.me/submissions/6d23fd15-50cb-425d-8ed0-7229847fe8b7

import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Definitions.hex_40.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAInv
import Theorems.hex_7a.hex_1e.Thm_Formalism_FourierDecayAlt_P_JFxB_top_apply
import Theorems.hex_8b.hex_fd.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HA
import Theorems.hex_ff.hex_ac.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HC
import Theorems.hex_00.hex_a8.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HL
import Theorems.hex_b0.hex_5a.Thm_Formalism_FourierDecayAlt_P_JFxE_EH_HS
import Theorems.hex_4f.hex_62.Thm_Formalism_FourierDecayAlt_P_JFxE_EHc_HL
import Theorems.hex_f0.hex_ef.Thm_Formalism_FourierDecayAlt_P_JFxE_EHc_change
import Theorems.hex_40.hex_88.Thm_Formalism_FourierDecayAlt_P_JFxE_bridge_qminor
import Theorems.hex_e7.hex_5c.Thm_Formalism_FourierDecayAlt_P_JFxE_ev_Tm_Ead
import Theorems.hex_82.hex_63.Thm_Formalism_FourierDecayAlt_P_JFxE_rep_Ead
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapInv
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB Formalism.FourierDecayAlt.P.JFxE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.CapInv
theorem _root_.solution {y : Mat k r} (hy : y ∈ GV k r) (f : Mat k r → E) {t : ℕ} (hf : CkOn ((t : ℕ) : ℕ∞) (GV k r) f)
    (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ) : ∀ g ∈ GV k r,
      qminorOp (EHc k r y) a b u f g = ev (Q.EH k r) (qminor (Ead (Lf k r E) y⁻¹ y) a b u) f g := by
  intro g hg
  have hT' : ∀ v c d (φ : Mat k r → E), CkOn 1 (GV k r) φ → ∀ g ∈ GV k r,
      ev (Q.EH k r) (Tm (Ead (Lf k r E) y⁻¹ y) v c d) φ g = Top (EHc k r y) v c d φ g := by
    intro v c d φ hφ g hg
    rw [ev_Tm_Ead, Formalism.FourierDecayAlt.P.JFxB.top_apply, EHc_change hy c d φ hφ g hg]
  exact (bridge_qminor (Q.EH k r) EH_HC EH_HL EH_HA EH_HS (rep_Ead y⁻¹ y) (EHc k r y) (EHc_HL hy) hT' a b u f hf
    g hg).symm
end Formalism.FourierDecayAlt.P.CutMP.CapInv
