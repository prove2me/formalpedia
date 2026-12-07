-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_prefix_agreement_on_alive_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:07.435162+00:00
-- url     : https://prove2.me/submissions/378ce7f9-03d7-439d-9d1e-200998aa8546

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (t : Time)
    (hFin : Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤)
    (hLive : Clock.inverse (Clock.reciprocal X.path w) (t : Mass) < Levy.firstStrictNegative X.path w) :
    (fun s : {s : Time // s ≤ t} =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
        (s.1 : Mass)).toNNReal w)) =
    (fun s : {s : Time // s ≤ t} => lampertiForward X (fun _ => ⊤) w s.1) := by
  funext s
  let σ := fun q : Time => Clock.inverse (Clock.reciprocal X.path w) (q : Mass)
  let τ := Levy.firstStrictNegative X.path w
  have hle : σ s.1 ≤ σ t := sInf_le_sInf
    (fun _ hs => ⟨hs.1, (ENNReal.coe_le_coe.mpr s.2).trans_lt hs.2⟩)
  have hfin : σ s.1 ≠ ⊤ := ne_top_of_le_ne_top hFin hle
  have hlive : σ s.1 < τ := hle.trans_lt hLive
  change _ = (if (⊤ : Mass) ≠ ⊤ ∧ ⊤ ≤ σ s.1 then (⊤ : Mass)
    else if τ ≠ ⊤ ∧ τ ≤ σ s.1 then 0
    else if σ s.1 = ⊤ then ⊤
    else ENNReal.ofReal (X.path (σ s.1).toNNReal w))
  have hnot : ¬ (τ ≠ ⊤ ∧ τ ≤ σ s.1) := fun h => hlive.not_ge h.2
  simp only [ne_eq, not_true_eq_false, false_and, if_false]
  rw [if_neg hnot, if_neg hfin]
