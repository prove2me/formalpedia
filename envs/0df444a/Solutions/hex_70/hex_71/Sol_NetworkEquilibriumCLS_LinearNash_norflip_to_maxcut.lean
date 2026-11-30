-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.norflip_to_maxcut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:43:10.596686+00:00
-- url     : https://prove2.me/submissions/4d47bf56-4245-4eff-9f7e-2cd34f91ab47

import Theorems.hex_41.hex_ba.Thm_NetworkEquilibriumCLS_LinearNash_Diss_semantic
import Theorems.hex_27.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_Diss_compile_sound
import Theorems.hex_eb.hex_54.Thm_NetworkEquilibriumCLS_LinearNash_Diss_dissNet_WF
import Theorems.hex_94.hex_7c.Thm_NetworkEquilibriumCLS_LinearNash_Diss_encoder_poly
import Theorems.hex_a1.hex_fe.Thm_NetworkEquilibriumCLS_LinearNash_Diss_decoder_poly
import Theorems.hex_b1.hex_85.Thm_NetworkEquilibriumCLS_LinearNash_encCut_inj

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem solution : SearchReduces norFlipSearch maxcutSearch := by
  obtain ⟨f, hf, hfD⟩ := encoder_poly
  obtain ⟨g, hg, hgD⟩ := decoder_poly
  refine ⟨f, g, hf, hg, ?_⟩
  rintro s ⟨D, hW, hS, rfl⟩
  refine ⟨⟨_, _, (hfD D hW).symm⟩, ?_⟩
  rintro t ⟨n', w', henc, b', rfl, hloc⟩
  rw [hfD D hW] at henc
  obtain ⟨hn, hw⟩ := encCut_inj w' (dissNet D).compileW henc
  subst hn
  have hw' := eq_of_heq hw
  subst hw'
  refine ⟨D, hW, hS, rfl, ?_⟩
  rw [hgD D hW b']
  exact semantic D hW hS _ (compile_sound (dissNet D) (dissNet_WF D hW) b' hloc)
