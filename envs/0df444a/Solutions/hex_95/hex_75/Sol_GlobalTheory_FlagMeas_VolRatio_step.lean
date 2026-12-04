-- Prove2me | solution 1 for GlobalTheory.FlagMeas.VolRatio.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:55.749752+00:00
-- url     : https://prove2.me/submissions/91836d31-04b0-4514-bb5d-1a8d2a97d629

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_29.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitary
import Definitions.hex_95.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianVolumeDependsOnlyOnFieldSignatureStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioRankFactorStatement
import Definitions.hex_01.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermVolumeRatioSameKindOfVolumeRatioInduction
import Theorems.hex_c7.hex_ca.Thm_GlobalTheory_FlagMeas_VolRatio_rankFac_nonneg
import Theorems.hex_b6.hex_16.Thm_GlobalTheory_FlagMeas_VolRatio_volU_pos
import Theorems.hex_ed.hex_7b.Thm_GlobalTheory_FlagMeas_VolRatio_ennreal_volume_ratio_step_cancel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_88.hex_e2.Thm_GlobalTheory_T_autInst_degree_rootDiscriminant_rank
import Theorems.hex_c3.hex_2c.Thm_GlobalTheory_T_mass_ratio_rank_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.VolRatio
namespace GlobalTheory.FlagMeas.VolRatio
theorem _root_.solution (hstep : VolumeStep) (I : AutInst) (P Q : ℕ) (h : HasSig I P Q) (h3 : 3 ≤ P + Q) (s : Bool)
    (hs : if s then 1 ≤ P else 1 ≤ Q) :
    ∃ I' : AutInst, SameField I I' ∧ HasSig I' (if s then P - 1 else P) (if s then Q else Q - 1) ∧
      ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure]
        (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure],
        IsGaugeAll I c → IsGaugeAll I' c' →
        gaugeVol I c μf = gaugeVol I' c' μf' * ENNReal.ofReal (rankFac I.E (P + Q)) := by
  obtain ⟨hf, -, -, -, -, hpq⟩ := GlobalTheory.T.autInst_degree_rootDiscriminant_rank I
  have hn := hpq P Q h
  obtain ⟨I', e, x, A, he, hn', -, -, -, hsig, hv⟩ := hstep I P Q h (by omega) s hs
  refine ⟨I', ⟨e, he⟩, hsig, ?_⟩
  intro c μf _ _ c' μf' _ _ hc hc'
  have hR := GlobalTheory.T.mass_ratio_rank_factor I.E I.n (by omega)
  rw [hf, show I.n - 1 = I'.n by omega] at hR
  rw [hn]
  exact ennreal_volume_ratio_step_cancel _ _ _ _ _ _ (rankFac_nonneg _) (pow_pos (volU_pos _) _) (pow_pos (volU_pos _) _) hR
    (hv c μf c' μf' hc hc')
end GlobalTheory.FlagMeas.VolRatio
