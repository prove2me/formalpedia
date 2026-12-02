-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.expS_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:08:10.485459+00:00
-- url     : https://prove2.me/submissions/e2bca1b8-60ec-42dc-98ff-82937863642d

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul
import Theorems.hex_09.hex_7e.Thm_Formalism_IndefR_Tow_OrbStPf_exp_mem_UH
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution {G X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieG G) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.QuantumDeterminants.UH G := by
  have h := CCRuleCW.lie_smul G X hX t
  rw [Complex.coe_smul] at h
  exact CCRuleCW.exp_mem_UH G (t • X) h
end Formalism.IndefR.Tow.SobPf
