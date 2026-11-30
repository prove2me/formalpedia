-- Prove2me | solution 1 for SYK.CLT.integral_Y_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:53.558122+00:00
-- url     : https://prove2.me/submissions/b2b54f30-c67a-4ffc-8540-33074d59fc51

module
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Theorems.hex_7e.hex_02.Thm_SYK_CLT_Setting_integral_Y


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g)
      ∂gaussianCouplings (InteractionIndex (S.N n) q)) = 1 := by
  let ι := InteractionIndex (S.N n) q
  have h := S.integral_Y β n
  change (∫ g, S.Y β n g ∂((gaussianCouplings ι).map
    (MeasurableEquiv.toLp 2 (ι → ℝ)))) = 1 at h
  rw [integral_map_equiv (MeasurableEquiv.toLp 2 (ι → ℝ)) (S.Y β n)] at h
  exact h
end SYK.CLT
