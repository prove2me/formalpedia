-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_Am
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:52.392655+00:00
-- url     : https://prove2.me/submissions/82b27709-e989-4e0f-b367-846bb6f715c5

import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Theorems.hex_03.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_s_msmul
import Theorems.hex_e3.hex_69.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Rk
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_13.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Zhat
import Theorems.hex_ce.hex_85.Thm_PI_UnitaryGroupMassFormula_GsFr_s_adj
import Theorems.hex_b2.hex_f7.Thm_PI_UnitaryGroupMassFormula_GsFr_s_det
import Theorems.hex_3c.hex_1a.Thm_PI_UnitaryGroupMassFormula_GsFr_s_herm
import Theorems.hex_2f.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mmul
import Theorems.hex_ea.hex_73.Thm_PI_UnitaryGroupMassFormula_GsFr_s_ofReal
import Theorems.hex_19.hex_2c.Thm_PI_UnitaryGroupMassFormula_GsFr_s_omW
import Theorems.hex_de.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_s_re
import Theorems.hex_d5.hex_91.Thm_PI_UnitaryGroupMassFormula_GsFr_s_smul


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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (z z' nu : Fin (2 * r + k + 1) → ℂ)
    {Y : E → B.Mat k r} (hY : Sm Y s) (hd : ∀ x ∈ s, (Zhat k r z z' (Y x)).det ≠ 0)
    (hn : ∀ x ∈ s, 0 < (herm (Hpk k r) (omW k r z z' (Y x)) (omW k r z z' (Y x))).re) :
    Sm (fun x => Am k r z z' nu (Y x)) s := by
  have hdi : Sm (fun x => -((Zhat k r z z' (Y x)).det)⁻¹) s := ((s_det (s_Zhat z z' hY)).inv hd).neg
  have hL : Sm (fun x => Lm k r z z' (Y x)) s := by
    unfold Lm
    exact contDiffOn_const.add (ContDiffOn.sum fun c _ => ContDiffOn.sum fun a _ =>
      s_msmul (hdi.mul (s_adj (s_Zhat z z' hY) c a)) (s_mmul contDiffOn_const hY))
  have hP : Sm (fun x => Phi k r z z' (Y x)) s := by
    unfold Phi
    exact s_mmul (s_mmul contDiffOn_const hY) hL
  have hf : Sm (fun x => (herm (Hpk k r) (omW k r z z' (Y x)) (omW k r z z' (Y x))).re) s :=
    s_re (s_herm _ (s_omW z z' hY) (s_omW z z' hY))
  have hN : Sm (fun x => ((Real.sqrt (herm (Hpk k r) (omW k r z z' (Y x)) (omW k r z z' (Y x))).re)⁻¹ : ℝ)) s :=
    (hf.sqrt fun x hx => (hn x hx).ne').inv fun x hx => (Real.sqrt_pos.2 (hn x hx)).ne'
  have he : Sm (fun x => ev k r z z' (Y x)) s := by
    unfold ev nz
    exact s_smul (s_ofReal hN) (s_omW z z' hY)
  unfold Am
  exact (contDiffOn_const.add (s_mmul hP contDiffOn_const)).add (s_mmul (s_Rk he nu) contDiffOn_const)
end PI.UnitaryGroupMassFormula.GsFr
