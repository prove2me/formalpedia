-- Prove2me | solution 1 for FracPSG.Abstract.theorem_5_2_i
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:31:08.364166+00:00
-- url     : https://prove2.me/submissions/3c525a46-e5c5-4e31-bad1-1514528f2c63

import Theorems.hex_96.hex_0e.Thm_FracPSG_Abstract_theorem_5_2
import Mathlib
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Definitions.hex_f5.hex_95.Def_FracPSG_Abstract_Basic

open Filter Topology
namespace FracPSG.Abstract

open NonconvexSplitting.Shared NonconvexSplitting.ADMMKL

/-- Theorem 5.2(i) (Boţ–Dao–Li, arXiv:2003.04124v2, p. 15): under (H1)–(H4), with `(zₙ)` bounded and
`h` constant on the set `Ω` of cluster points and having the KL property at each point of `Ω`,
`∑_{n ≥ 0} Δₙ < +∞`. -/
theorem _root_.solution {P : ℕ} {h : EuclideanSpace ℝ (Fin P) → EReal}
    {z : ℕ → EuclideanSpace ℝ (Fin P)} {α β ε : ℕ → ℝ} {Δ : ℤ → ℝ} {ilo ihi : ℤ}
    {lam : ℤ → ℝ}
    (hset : AbstractSetting h α β ε Δ ilo ihi lam)
    (hH1 : H1 h z α Δ) (hH2 : H2 h z β ε Δ ilo ihi lam) (hH3 : H3 h z) (hH4 : H4 α β ε)
    (hbdd : Bornology.IsBounded (Set.range z))
    (hconst : ∀ z₁ ∈ clusterSet z, ∀ z₂ ∈ clusterSet z, h z₁ = h z₂)
    (hKL : ∀ zbar ∈ clusterSet z, HasKLProperty h zbar) :
    Summable (fun n : ℕ => Δ n) := by
  exact (_root_.FracPSG.Abstract.theorem_5_2 (x := z) hset hH1 hH2 hH3 hH4 hbdd hconst hKL).1

end FracPSG.Abstract

