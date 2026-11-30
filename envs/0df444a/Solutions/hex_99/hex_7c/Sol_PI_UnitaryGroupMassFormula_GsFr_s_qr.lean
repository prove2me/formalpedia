-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_qr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:39.097312+00:00
-- url     : https://prove2.me/submissions/4afa42bc-9999-4501-8736-bbf442ac23df

import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_64.hex_af.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mulVec
import Theorems.hex_76.hex_ee.Thm_PI_UnitaryGroupMassFormula_GsFr_s_star
import Theorems.hex_f1.hex_5e.Thm_PI_UnitaryGroupMassFormula_GsFr_sm_iff
import Theorems.hex_48.hex_84.Thm_PI_UnitaryGroupMassFormula_GsFr_sv_iff
import Theorems.hex_d6.hex_91.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) {u : E → Fin m → ℂ} {c : E → ℂ} (hu : Sm u s) (hc : Sm c s)
    (hc0 : ∀ x ∈ s, c x ≠ 0) : Sm (fun x => qr H (u x) (c x)) s := by
  have hci : Sm (fun x => (c x)⁻¹) s := hc.inv hc0
  have hsu : Sm (fun x => star (u x)) s := sv_iff.2 fun l => by simpa using s_star (sv_iff.1 hu l)
  have hw : Sm (fun x => star (u x) ᵥ* H) s := by
    simp_rw [← Matrix.mulVec_transpose]; exact s_mulVec contDiffOn_const hsu
  refine sm_iff.2 fun i j => ?_
  simp only [qr, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact contDiffOn_const.sub (hci.mul ((sv_iff.1 hu i).mul (sv_iff.1 hw j)))
end PI.UnitaryGroupMassFormula.GsFr
