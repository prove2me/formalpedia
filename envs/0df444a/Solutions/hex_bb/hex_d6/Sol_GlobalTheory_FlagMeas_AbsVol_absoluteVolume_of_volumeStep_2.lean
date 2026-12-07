-- Prove2me | solution 2 for GlobalTheory.FlagMeas.AbsVol.absoluteVolume_of_volumeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:22.186343+00:00
-- url     : https://prove2.me/submissions/034df0b1-a411-4762-8283-c8c52eaa845b

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_e5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement
import Definitions.hex_e8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermVolumeRatioSameKindOfVolumeRatioInductionStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBoundStatement
import Definitions.hex_e3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefiniteStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_68.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsoluteHermitianVolumeBoundArithStatement
import Definitions.hex_07.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermAbsoluteVolumeBoundOfVolumeRatioInduction
import Theorems.hex_8d.hex_1e.Thm_GlobalTheory_FlagMeas_AbsVol_fDeg_congr
import Theorems.hex_fa.hex_db.Thm_GlobalTheory_FlagMeas_AbsVol_vInv_congr
import Theorems.hex_ef.hex_e1.Thm_GlobalTheory_FlagMeas_AbsVol_volU_nonneg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c6.hex_77.Thm_GlobalTheory_FlagMeas_VolRatio_fDeg_congr
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_FlagMeas_VolRatio_vInv_congr
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_63.Thm_GlobalTheory_T_absolute_hermitian_volume_bound_arith
import Theorems.hex_88.hex_e2.Thm_GlobalTheory_T_autInst_degree_rootDiscriminant_rank
import Theorems.hex_80.hex_08.Thm_GlobalTheory_T_exists_sigmaFinite_haar_finiteAdelicUnitary
import Theorems.hex_1a.hex_ca.Thm_GlobalTheory_T_hermVolumeRatioSameKind_of_volumeRatioInduction
import Theorems.hex_ae.hex_d5.Thm_GlobalTheory_T_rank_two_definite_unimodular_hermitian_class_bound
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_T_riemannianHaarGauge_exists_pos_unique
import Theorems.hex_c4.hex_30.Thm_GlobalTheory_T_unitaryGaugeVolume_le_classNumber_definite
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.AbsVol
namespace GlobalTheory.FlagMeas.AbsVol
theorem _root_.solution : VolumeStep → AbsoluteVolume := by
  intro hstep I p q hsig hq hn X hX hrd hfrd c μf _ _ hc
  obtain ⟨hf, hv, -, -, -, hpq⟩ := GlobalTheory.T.autInst_degree_rootDiscriminant_rank I
  have hpq' := hpq p q hsig
  have hp : 2 ≤ p := by
    by_contra h
    have h1 : 7 ≤ q := by omega
    have h2 : 7 * q ≤ q ^ 2 := by nlinarith
    omega
  obtain ⟨⟨I₀, hsame, hsig₀⟩, hrat⟩ :=
    GlobalTheory.T.hermVolumeRatioSameKind_of_volumeRatioInduction hstep I p q 2 0 hsig hp (Nat.zero_le _) le_rfl
  obtain ⟨μ₀, hH, hS⟩ := GlobalTheory.T.exists_sigmaFinite_haar_finiteAdelicUnitary I₀
  choose c₀ _ hc₀ _ using fun v : InfinitePlace I₀.F => GlobalTheory.T.riemannianHaarGauge_exists_pos_unique I₀.n (I₀.ε v)
  have hg₀ : IsGaugeAll I₀ c₀ := hc₀
  have hE := hrat I₀ hsame hsig₀ c μf c₀ μ₀ hc hg₀
  have hD := GlobalTheory.T.unitaryGaugeVolume_le_classNumber_definite I₀ 2 hsig₀ c₀ μ₀ hg₀
  have hV := GlobalTheory.T.rank_two_definite_unimodular_hermitian_class_bound I₀.E I₀.cm.cmUnram
  obtain ⟨e, -⟩ := hsame
  obtain ⟨hf₀, -, -, -, -, -⟩ := GlobalTheory.T.autInst_degree_rootDiscriminant_rank I₀
  rw [← hf₀, fDeg_congr e] at hD
  rw [fDeg_congr e, vInv_congr e] at hV
  have hA := GlobalTheory.T.absolute_hermitian_volume_bound_arith I.E I.cm.cmUnram I.n X hn hX (hv ▸ hrd) (by rw [hf, hv]; exact hfrd)
  have hv0 : 0 ≤ 2 * Formalism.HermitianLatticesTheory.vInv I.E := by
    unfold Formalism.HermitianLatticesTheory.vInv
    positivity
  have hv1 : 1 ≤ 2 * Formalism.HermitianLatticesTheory.vInv I.E := hv ▸ (GlobalTheory.T.autInst_degree_rootDiscriminant_rank I).2.2.1
  have hlog : 0 ≤ Real.log (2 * Formalism.HermitianLatticesTheory.vInv I.E) := Real.log_nonneg hv1
  have hU : 0 ≤ volU 2 ^ Formalism.HermitianLatticesTheory.fDeg I.E := pow_nonneg (volU_nonneg 2) _
  rw [hE, hpq', ← hf]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hA)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hU]
  gcongr
  exact hD.trans (by gcongr)
end GlobalTheory.FlagMeas.AbsVol
