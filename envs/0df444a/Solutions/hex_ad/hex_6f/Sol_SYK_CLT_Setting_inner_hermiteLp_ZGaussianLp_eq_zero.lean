-- Prove2me | solution 1 for SYK.CLT.Setting.inner_hermiteLp_ZGaussianLp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:56.193769+00:00
-- url     : https://prove2.me/submissions/78589a5e-926d-4efd-bc21-b323afe87937

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_80.hex_11.Thm_SYK_CLT_Setting_integral_Z_mul_hermite_eq_zero_pi

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (hα : IsOddMultiIndex α) :
    ⟪hermiteLp α, S.ZGaussianLp β n⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have ha := (hermiteMulti_memLp_two α).coeFn_toLp
  have hb := (S.ZGaussian_memLp β n).coeFn_toLp
  have h : (∫ g : InteractionIndex (S.N n) q → ℝ,
      ⟪(hermiteLp α) g, (S.ZGaussianLp β n) g⟫_ℝ
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      ∫ g, S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
    apply integral_congr_ae
    filter_upwards [ha, hb] with g ha' hb'
    change (S.ZGaussianLp β n) g * (hermiteLp α) g = _
    rw [show (hermiteLp α) g = hermiteMulti α g from ha',
      show (S.ZGaussianLp β n) g = S.Z β n (WithLp.toLp 2 g) from hb']
  rw [h]
  exact S.integral_Z_mul_hermite_eq_zero_pi β n α hα
end Setting
end SYK.CLT
