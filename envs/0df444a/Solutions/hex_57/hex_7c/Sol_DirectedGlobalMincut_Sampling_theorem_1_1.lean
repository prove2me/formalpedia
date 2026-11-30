-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:25:11.67036+00:00
-- url     : https://prove2.me/submissions/2041f0e8-7dbb-4b04-be92-9dffa63eb185
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_27.hex_02.Thm_DirectedGlobalMincut_Sampling_maximum_flow_external
import Theorems.hex_55.hex_da.Thm_DirectedGlobalMincut_Sampling_oracle_reduction
import Theorems.hex_ac.hex_9e.Thm_DirectedGlobalMincut_Sampling_solver_substitution

open DirectedGlobalMincut.Sampling

theorem solution : FullMincutTarget := by
  obtain ⟨S, hS⟩ := maximum_flow_external
  refine ⟨S, hS, ?_⟩
  intro b a hb ha
  obtain ⟨P, K, k, width, exponent, hK, hP⟩ := oracle_reduction b a hb ha
  obtain ⟨K0, width', hK0, hcorr, hwork⟩ :=
    solver_substitution S hS b a hb ha P K k width exponent hK hP
  exact ⟨P, K, K0, k, width', exponent, hK, hK0, hcorr, hwork⟩
