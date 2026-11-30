-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.compoundPoissonIndistinguishable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:06:37.592645+00:00
-- url     : https://prove2.me/submissions/6bf7bb61-c377-4979-a3eb-60613a4b8f2f

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

/-- The same-space compound Poisson representation survives an indistinguishable modification of the sample path. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : NNReal → Ω → ℝ) (h : ∀ᵐ w ∂P, ∀ t, X t w = Y t w) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X ↔
      Kyprianou.Ch06.IsCompoundPoissonProcess P Y := by
  have transfer (U V : NNReal → Ω → ℝ) (he : ∀ᵐ w ∂P, ∀ t, U t w = V t w)
      (hc : Kyprianou.Ch06.IsCompoundPoissonProcess P U) :
      Kyprianou.Ch06.IsCompoundPoissonProcess P V := by
    rcases hc with hz | ⟨r,N,Z,hr,hn,hz,hlaw,hsum,hrest⟩
    · left
      filter_upwards [he,hz] with w hw h0
      intro t
      exact (hw t).symm.trans (h0 t)
    · right
      refine ⟨r,N,Z,hr,hn,hz,hlaw,?_,hrest⟩
      filter_upwards [he,hsum] with w hw hs
      intro t
      exact (hw t).symm.trans (hs t)
  exact ⟨transfer X Y h,transfer Y X (h.mono fun w hw t => (hw t).symm)⟩
