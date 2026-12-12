-- Prove2me | solution 1 for ExPostPrivacy.anytime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:31:02.973474+00:00
-- url     : https://prove2.me/submissions/98023775-fc9a-4b61-a05f-c00d4f695057
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_19.hex_6c.Thm_ExPostPrivacy_positive_moment_boundary
import Theorems.hex_13.hex_b3.Thm_ExPostPrivacy_moment
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem swap_bnr {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    (c : Y → ℝ) (u : ℝ) (h : BNR P Q c u) : BNR Q P c u := by
  obtain ⟨m,t,μ,s,k,a,b,f,j,hm,hk,hu,hd,hf,hj,hi,hp,hq,hc⟩ := h
  refine ⟨m,t,μ,s,k,b,a,f,j,hm,hk,hu,?_,hf,hj,hi,hq,hp,hc⟩
  rwa [← neg_sub a b, show square (-(a-b)) = square (a-b) by simp only [square, Pi.neg_apply, neg_sq]]


theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (γ β : ℝ) (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∀ n h, ∃ u, BNR ((P.rule n h).law x)
      ((P.rule n h).law x') (c.val n h) u) :
    ∀ x x', adj x x' →
      (∀ m, front P A m x ≪ front P A m x' ∧ front P A m x' ≪ front P A m x) ∧
      interLaw P A x (crossing P A x x' c γ β) ≤ ENNReal.ofReal β ∧
      interLaw P A x' (crossing P A x' x c γ β) ≤ ENNReal.ofReal β := by
  have oneWay (i j : X) (hs' : ∀ n h, ∃ u, BNR ((P.rule n h).law i)
      ((P.rule n h).law j) (c.val n h) u) :
      (∀ m, front P A m i ≪ front P A m j) ∧
      interLaw P A i (crossing P A i j c γ β) ≤ ENNReal.ofReal β := by
    apply positive_moment_boundary P A i j c γ β hg hb hb'
    intro n h
    obtain ⟨u,hu⟩ := hs' n h
    have hm : Measurable (c.val n h) :=
      (c.meas n).comp (measurable_const.prodMk measurable_id)
    have ht := moment _ _ _ hm u hu 1 zero_lt_one
    exact ⟨ht.1,ht.2.1, fun r hr => (moment _ _ _ hm u hu r hr).2.2.2⟩
  intro x x' hx
  have h := oneWay x x' (hs x x' hx)
  have h' := oneWay x' x (by
    intro n l
    obtain ⟨u,hu⟩ := hs x x' hx n l
    exact ⟨u,swap_bnr _ _ _ _ hu⟩)
  exact ⟨fun m => ⟨h.1 m,h'.1 m⟩, h.2, h'.2⟩
