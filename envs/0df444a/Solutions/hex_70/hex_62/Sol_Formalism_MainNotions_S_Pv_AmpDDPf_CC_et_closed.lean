-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.et_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:59:41.479895+00:00
-- url     : https://prove2.me/submissions/ce731878-7ad1-49ac-a502-8fcd1950b70f

import Definitions.hex_ca.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_FlagStabClosed
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_31.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_ClosedExistsOfCompact
import Theorems.hex_71.hex_be.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_at_compact
import Theorems.hex_74.hex_ad.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_closed_exists_of_compact
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_5a.hex_a3.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_sgS_closed
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_cd.hex_d7.Thm_PI_WUN_continuous_of
import Theorems.hex_16.hex_25.Thm_PI_continuous_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.C2
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hz : StdZ k r z)
    {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : γ ∈ UH (Hpk k r)) (T : ℝ) :
    IsClosed (ET (k := k) (r := r) z z' γ T) := by
  have hcont : Continuous (fun p : Mt k r × Mt k r =>
      Hpk k r * (Matrix.of p.1)ᴴ * Hpk k r * Matrix.of p.2) :=
    ((continuous_const.matrix_mul (PI.WUN.continuous_of.comp continuous_fst).matrix_conjTranspose).matrix_mul
      continuous_const).matrix_mul (PI.WUN.continuous_of.comp continuous_snd)
  exact closed_exists_of_compact (at_compact hγ T) _ hcont (sgS_closed z z' hz γ)
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
