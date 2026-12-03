-- Prove2me | solution 1 for MarketplaceLeakage.Communication.etaStar_tendsto_one
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:37.72504+00:00
-- url     : https://prove2.me/submissions/7df82cc2-ecf1-4037-a7ba-cf160678e341

import Definitions.hex_20.hex_1a.Def_MarketplaceLeakage_Communication_etaStar

open Filter Topology MarketplaceLeakage.Communication

set_option autoImplicit false

theorem solution {v c : ℝ} (hc : 0 < c) (hcv : c < v) :
    Tendsto (fun q => etaStar q v c) (𝓝[<] 1) (𝓝 1) ∧
      ∀ᶠ q in 𝓝[<] (1 : ℝ), c < q * v := by
  have hne : v - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hcv)
  have hvalue : etaStar 1 v c = 1 := by
    norm_num [etaStar, hne]
  have hcontinuous : ContinuousAt (fun q => etaStar q v c) 1 := by
    unfold etaStar
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hne
  constructor
  · simpa only [hvalue] using hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun q : ℝ => q * v) (𝓝[<] 1) (𝓝 v) := by
      have hmul : ContinuousAt (fun q : ℝ => q * v) 1 :=
        continuousAt_id.mul continuousAt_const
      simpa using (hmul.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
    exact hlim.eventually (eventually_gt_nhds hcv)
