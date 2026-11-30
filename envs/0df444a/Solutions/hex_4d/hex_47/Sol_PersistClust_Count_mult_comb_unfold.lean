-- Prove2me | solution 1 for PersistClust.Count.mult_comb_unfold
-- status  : ACCEPTED   (prove)
-- author  : @fabianroll
-- created : 2026-10-12T18:40:38.959968+00:00
-- url     : https://prove2.me/submissions/e818a61b-e0b3-4da3-aeb6-415e9f559a0c

import Mathlib
import Definitions.hex_f5.hex_26.Def_PersistClust_Count_Setting
import Definitions.hex_ad.hex_41.Def_PersistClust_Count_Diagram
import Definitions.hex_c8.hex_37.Def_PersistClust_Count_FiltrationLaw
import Definitions.hex_2b.hex_57.Def_PersistClust_Count_MatchingCensus

open PersistClust.Count
open scoped ENNReal



theorem solution {ι : Type*} {stage : ℝ → Set ι} {J : ℝ → ι → ι → Prop}
    (hLaw : FiltrationLaw stage J) {b d : ℝ} (hbd : d < b) :
    mult (rankFn stage J) ((b : EReal), (d : EReal)) =
      ⨅ (η : ℝ) (_ : η ∈ Set.Ioo (0 : ℝ) ((b - d) / 2)), t3_comb stage J b d η := by
  unfold mult t3_comb
  rw [if_pos ⟨EReal.coe_ne_bot b, EReal.coe_ne_top b⟩,
      if_neg (EReal.coe_ne_bot d), if_pos (EReal.coe_lt_coe_iff.mpr hbd)]
  simp only [EReal.toReal_coe]
