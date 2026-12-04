-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsCountBase.countBase_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:12:18.239502+00:00
-- url     : https://prove2.me/submissions/2e24eaca-91d2-4920-b1de-b0bc54f07813

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsCountBase
import Theorems.hex_98.hex_e2.Thm_Formalism_L2_SG_Pf_AllRowsCountBase_countBase_of
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_ae.hex_57.Thm_Formalism_MainNotions_S_count_parameters_of_hyp
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_76.hex_fa.Thm_Formalism_MainNotions_S_four_r_lt_g_of_bounds
import Theorems.hex_4c.hex_06.Thm_Formalism_MainNotions_S_r_le_two_k
import Theorems.hex_79.hex_34.Thm_Formalism_MainNotions_S_two_le_scb
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsCountBase
open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsCountBase
theorem _root_.solution (hT : AutTie D X.B X.pl) {L : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT : ℝ} {n0 : ℕ}
    {A C cb7 : ℝ} (hC : 0 ≤ C) (hcb : 0 < cb7) (hA : 2 * Cg ≤ A) (hn0 : (n0 : ℝ) ≤ D.R.k) (hCl2 : 2 ≤ Cl)
    (hCl3 : 2 * C ≤ Cl) (hll : Real.log L.sc.L ≤ cb7 * D.R.k) (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) :
    CountBase X n0 A C cb7 := by
  have hp := count_parameters_of_hyp L C0 C' Cl Cg cb Cu cT CT n0 A C cb7 hC hcb hA hn0 hCl2 hCl3 hll hh
  refine countBase_of X hT hp ?_
  obtain ⟨-, hH, -⟩ := hh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ContinuousCyclotomicCharacter₂, -⟩ := hH
  have hk5 := Formalism.MainNotions.S.five_le_k (D := D)
  have hb2 := Formalism.MainNotions.S.two_le_scb L
  have h5 : (4 : ℝ) * D.R.r < D.host.g 1 := Formalism.MainNotions.S.four_r_lt_g_of_bounds hk5 (by linarith only [hb2]) Formalism.MainNotions.S.r_le_two_k ContinuousCyclotomicCharacter₂
  exact_mod_cast h5
end Formalism.L2.SG.Pf.AllRowsCountBase
