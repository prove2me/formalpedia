-- Prove2me | solution 1 for SYK.CLT.annealedFreeEnergy_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:09.605143+00:00
-- url     : https://prove2.me/submissions/76fe7485-7ce3-4e79-a35d-d2a2e69946ae

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
namespace SYK.CLT
theorem _root_.solution {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) :=
  hFE.pressure_limit.tendsto_at (Set.mem_univ β)
end SYK.CLT
