-- Prove2me | solution 1 for MixedEFM.ef1_envyFreeable_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:12:56.322381+00:00
-- url     : https://prove2.me/submissions/b26f51df-1184-4771-ad6b-c84f7a0e07bc

import Theorems.hex_df.hex_21.Thm_MixedEFM_RatInstance_selector_of_core
import Theorems.hex_af.hex_05.Thm_MixedEFM_PolyAlg_core_alg
import Theorems.hex_c1.hex_c1.Thm_MixedEFM_ef1_envyFreeable_exists

open MixedEFM

theorem solution : RatInstance.HasPolytimeSelector
    (fun I A => Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A) := by
  obtain ⟨alg, hpoly, hcorr⟩ := MixedEFM.PolyAlg.core_alg
  exact RatInstance.selector_of_core _ alg hpoly hcorr (fun I hn _ => by
    have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
    exact ef1_envyFreeable_exists I.toModel)
