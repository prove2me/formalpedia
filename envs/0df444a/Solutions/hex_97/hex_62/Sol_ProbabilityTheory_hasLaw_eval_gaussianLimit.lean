-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_eval_gaussianLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:59.49862+00:00
-- url     : https://prove2.me/submissions/842ffc02-9c76-4344-bd4d-7ea615950190

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Theorems.hex_df.hex_b6.Thm_ProbabilityTheory_hasLaw_eval_gaussianProjectiveFamily
import Theorems.hex_fe.hex_3a.Thm_ProbabilityTheory_hasLaw_restrict_gaussianLimit


  
                                                     
                                                                   
                     
  

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]
theorem solution {t : ℝ≥0} :
    HasLaw (fun x ↦ x t) (gaussianReal 0 t) gaussianLimit :=
  hasLaw_eval_gaussianProjectiveFamily (⟨t, by simp⟩ : ({t} : Finset ℝ≥0)) |>.comp
    hasLaw_restrict_gaussianLimit
