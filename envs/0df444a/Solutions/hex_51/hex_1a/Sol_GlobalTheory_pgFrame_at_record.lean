-- Prove2me | solution 1 for GlobalTheory.pgFrame_at_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:14.90424+00:00
-- url     : https://prove2.me/submissions/654dea32-0bc9-456e-94a6-868a1b95255f

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_a0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PgFrameAtRecord
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_d7.hex_ba.Thm_Formalism_L2_SG_Pf_SzHypFam_midVolumeChain_of_standingHypotheses
import Theorems.hex_17.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_tcritLow
import Theorems.hex_3d.hex_4e.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_tframe
import Theorems.hex_37.hex_a1.Thm_Formalism_MainNotions_BridgeLemma_critical_level_lower_bound
import Theorems.hex_75.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_degree_ratio_formula_statement
import Theorems.hex_f1.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_mass_ratio_of_siegel_cm_unramified
import Theorems.hex_06.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_mass_two_bound_single_holds
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_28.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_tfFacts_of
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.HermitianLatticesTheory.SiegelMassRatio → Formalism.L2.SG.Pf.SzHypFD.DsigHC → ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ), Ties D → Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → 40 ≤ Cl → Cu * large₂.sc.L ≤ (D.R.m : ℝ) - 1 → C0 * Real.exp 8 ≤ D.R.k → LocalBesselAndTopKernel.FamilyMidVolume D → Formalism.L2.SG.RowsConc.TFrameAt D ∧ UnitaryVolumeMass.cTvA D ∧ UnitaryVolumeMass.cTvD D 1 ∧ ∀ w τ, (D.R.k : ℝ) ^ (3 * D.R.rS) ≤ gg D ^ (-(D.R.m : ℝ)) * Tcrit D w τ := by
  intro hSM hDs D large₂ C' Cl Cg cb Cu cT CT C0 hT h h40 hCu hk hR
  haveI : Fact Formalism.L2.SG.Pf.SzHypFD.DsigHC := ⟨hDs⟩
  have hyp : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT := ⟨h.2.1, h.1, h.2.2⟩
  have hL := Formalism.MainNotions.BridgeLemma.one_le_L large₂
  have hg : LocalBesselAndTopKernel.MidVolumeChain D large₂ (1 / 3) 0 :=
    Formalism.L2.SG.Pf.SzHypFam.midVolumeChain_of_standingHypotheses hT h.1 (by nlinarith) (by norm_num) le_rfl
  have hD : UnitaryVolumeMass.cTvD D 1 :=
    Formalism.MainNotions.BridgeLemma.critical_level_lower_bound (C3' := 1) h40 (by norm_num) le_rfl hyp hg
  have hA : UnitaryVolumeMass.cTvA D :=
    Formalism.MainNotions.BridgeLemma.degree_ratio_formula_statement D large₂ C0 C' Cl Cg cb Cu cT CT
      (Formalism.MainNotions.BridgeLemma.mass_ratio_of_siegel_cm_unramified hSM D) (Formalism.MainNotions.BridgeLemma.mass_two_bound_single_holds D) hR hyp
  have F := Formalism.MainNotions.BridgeLemma.tfFacts_of h
  have hm : 2 * (1 : ℝ) ≤ D.R.m := by have := D.R.two_le_m; norm_num; exact_mod_cast this
  exact ⟨fun w => F.tframe (by linarith) hm hCu hA hD hk w, hA, hD,
    fun w τ => F.tcritLow (by linarith) hm hCu hD w τ⟩
end GlobalTheory
