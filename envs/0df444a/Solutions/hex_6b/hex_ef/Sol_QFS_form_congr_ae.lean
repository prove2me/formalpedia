-- Prove2me | solution 1 for QFS.form_congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @wamlart
-- created : 2026-09-06T04:29:00.242601+00:00
-- url     : https://prove2.me/submissions/0650e34b-6a64-4fe9-9f6c-d5b8dd0ffb89




import Definitions.hex_36.hex_b6.Def_QFS_Translate
import Definitions.hex_ba.hex_0d.Def_QFS_Defs
import Definitions.hex_58.hex_7f.Def_QFS_ConeGap
import Definitions.hex_a6.hex_47.Def_QFS_RefCones
import Definitions.hex_4f.hex_29.Def_QFS_Section4
import Definitions.hex_60.hex_2d.Def_QFS_Cubes
import Definitions.hex_88.hex_c9.Def_QFS_Section3
import Definitions.hex_bb.hex_3b.Def_QFS_Section5
import Definitions.hex_a0.hex_7a.Def_QFS_Section1
import Definitions.hex_6c.hex_30.Def_QFS_ThinCones
import Definitions.hex_c9.hex_cb.Def_QFS_Section3Kernel
import Definitions.hex_32.hex_8c.Def_QFS_LebesgueDiff
import Definitions.hex_a8.hex_5b.Def_QFS_LebesgueDiff2
import Definitions.hex_ab.hex_00.Def_QFS_Renormalization
import Definitions.hex_ad.hex_eb.Def_QFS_FirstJump
import Definitions.hex_2e.hex_c2.Def_QFS_Assembly
import Definitions.hex_19.hex_ee.Def_QFS_PathAssembly
import Definitions.hex_3c.hex_cc.Def_QFS_BlockPaths
import Definitions.hex_ee.hex_45.Def_QFS_Section6
import Definitions.hex_cc.hex_cc.Def_QFS_Rescaling
import Definitions.hex_c2.hex_5e.Def_QFS_Section32
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open QFS

variable {d : ℕ}


set_option autoImplicit false

theorem solution {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ᵐ x ∂(volume.restrict Ω), f x = g x) : form Ω k f = form Ω k g := by
  have hmeas : volume.restrict (Ω ×ˢ Ω)
      = (volume.restrict Ω).prod (volume.restrict Ω) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [form, form, hmeas]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ p ∂((volume.restrict Ω).prod (volume.restrict Ω)), f p.1 = g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hfg
  have h2 : ∀ᵐ p ∂((volume.restrict Ω).prod (volume.restrict Ω)), f p.2 = g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hfg
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]
#print axioms solution
