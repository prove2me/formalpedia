-- Prove2me | solution 1 for tendsto_bot_of_strictMonoOn_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:38:09.204987+00:00
-- url     : https://prove2.me/submissions/d205645d-c540-4eb6-aa0f-79dff0e52bb7

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono

set_option autoImplicit true
open Set Filter Topology
theorem _root_.solution {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictMonoOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[>] p) (𝓝 q) := by
  have hne : (Ioo p v).Nonempty := nonempty_Ioo.2 hpv
  have hqw : q < w := nonempty_Ioo.1 (himg ▸ hne.image f)
  have hbdd : BddBelow (f '' Ioo p v) := himg ▸ bddBelow_Ioo
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_right hne hm.monotoneOn hbdd
  rwa [himg, csInf_Ioo hqw] at h
