-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_fAlpha_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:22.588596+00:00
-- url     : https://prove2.me/submissions/31bb1891-047c-4ae2-9430-2c3947b93a13

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_68.hex_d5.Thm_PriorAgnosticAgg_binRegret_fAlpha_family_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((101/4000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) (1/5) 1 (by norm_num [IsStatePair]) (3/5) (15/62) 1
    (15/62) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_family_ge α hα)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I hI.1
