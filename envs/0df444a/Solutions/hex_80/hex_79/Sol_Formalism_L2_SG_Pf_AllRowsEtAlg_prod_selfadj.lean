-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtAlg.prod_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:14.831597+00:00
-- url     : https://prove2.me/submissions/9ac762b1-eb62-4fef-ac20-e034a3021f86

import Mathlib
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Theorems.hex_cd.hex_e3.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_Ehat_selfadj
import Theorems.hex_05.hex_81.Thm_Formalism_L2_SG_Pf_AllRowsES_ES_central
import Theorems.hex_15.hex_72.Thm_Formalism_L2_SG_Pf_AllRowsES_ES_selfadj
import Theorems.hex_cf.hex_ad.Thm_Formalism_L2_SG_Pf_AllRowsGA_conjA_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtAlg
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsEtAlg
theorem _root_.solution (S : Set (Tup2 D)) : conjA (Ehat hS * ES S) = Ehat hS * ES S := by
  rw [conjA_mul, ES_selfadj, Ehat_selfadj hS, ES_central]
end Formalism.L2.SG.Pf.AllRowsEtAlg
