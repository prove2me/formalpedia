-- Prove2me | solution 1 for Erdos910.Rudin.Plane.Section.inRun
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:56.029953+00:00
-- url     : https://prove2.me/submissions/61e8b2e7-a85b-46b0-8cb1-ebe82f5d518b

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (U : Section Q) {x x' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1))
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) :
    InRun (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      x x' := by
  have hL : U.j + 1 < (stage U.k).L := U.j_lt
  have hi : (1 : ℝ) ≤ U.i := by exact_mod_cast U.one_le_i
  have hm : U.j < (stage U.k).m ∨ (stage U.k).m < U.i := by
    by_contra hc
    push Not at hc
    have := U.nobad _ hc.2 hc.1
    rcases mid_bad U.k with h | h | h
    · exact this.1 h
    · exact this.2.1 h
    · exact this.2.2 h
  rcases hm with hm | hm
  · have : (U.j : ℝ) + 1 ≤ (stage U.k).m := by exact_mod_cast hm
    exact Or.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩
  · have h1 : ((stage U.k).m : ℝ) + 1 ≤ U.i := by exact_mod_cast hm
    have h2 : (U.j : ℝ) + 2 ≤ (stage U.k).L := by exact_mod_cast hL
    exact Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩
