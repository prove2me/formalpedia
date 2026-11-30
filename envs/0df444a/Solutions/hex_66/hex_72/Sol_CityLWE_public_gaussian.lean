-- Prove2me | solution 1 for CityLWE.public_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-27T20:19:08.763112+00:00
-- url     : https://prove2.me/submissions/12ee2ca4-4055-4151-93be-1a9c66be4e6a

import Definitions.hex_5d.hex_fd.Def_CityLWE_SearchExperiment

open CityLWE PPSLattice

theorem solution (q n m : ℕ) (w : ℝ) :
    (joint q n m (dGaussZq q w)).map Prod.snd = lweSample q n m w true := by
  simp [joint, lweSample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl
