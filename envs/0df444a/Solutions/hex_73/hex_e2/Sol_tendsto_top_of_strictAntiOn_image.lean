-- Prove2me | solution 1 for tendsto_top_of_strictAntiOn_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:23:54.918193+00:00
-- url     : https://prove2.me/submissions/fc2469dd-e6af-415c-aca5-38a83e623d19

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore

set_option autoImplicit true
open Set Filter Topology
theorem _root_.solution {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictAntiOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[<] v) (𝓝 q) := by
  have hne : (Ioo p v).Nonempty := nonempty_Ioo.2 hpv
  have hqw : q < w := nonempty_Ioo.1 (himg ▸ hne.image f)
  have hbdd : BddBelow (f '' Ioo p v) := himg ▸ bddBelow_Ioo
  have h := AntitoneOn.tendsto_nhdsWithin_Ioo_left hne hm.antitoneOn hbdd
  rwa [himg, csInf_Ioo hqw] at h
