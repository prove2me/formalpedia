-- Prove2me | solution 1 for FixedNumerator.corollary_2_3_coupled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:49:25.723605+00:00
-- url     : https://prove2.me/submissions/d92d2e9a-4763-4709-af79-a7972faf1404

module
public import Definitions.hex_c7.hex_21.Def_FixedNumerator
public import Definitions.hex_50.hex_69.Def_FixedNumerator_Solution
public import Theorems.hex_ff.hex_b0.Thm_FixedNumerator_QuarticData_truncSum_coupled


set_option autoImplicit true
@[expose] public section
public section
open Complex Finset Filter Asymptotics Topology
open scoped ContDiff
noncomputable section
open FixedNumerator
namespace FixedNumerator
theorem _root_.solution (D : QuarticData) (W : GaussianInt → ℂ) (hW1 : W 1 = 1)
    (hW : ∀ a b, W (a * b) = W a * W b) (π γ μ' β : GaussianInt) (hπ : Prime π)
    (hπp : IsPrimary π) (hπγ : IsCoprime π γ) (hβ : IsPrimary β) (hμ' : IsCoprime μ' π)
    (X : ℕ) :
    truncSum D W μ' β γ X = truncSum D W μ' β (π * γ) X +
        (-1 : ℂ) ^ C (π * β) π * D.g μ' π * W π *
          truncSum D W (π ^ 2 * μ') (π * β) (π * γ) (X / π.norm.toNat) ∧
      truncSum D W (π ^ 2 * μ') (π * β) γ X = truncSum D W (π ^ 2 * μ') (π * β) (π * γ) X +
        (-1 : ℂ) ^ C β (π ^ 3) * D.g (π ^ 2 * μ') (π ^ 3) * W π ^ 3 *
          truncSum D W μ' β (π * γ) (X / π.norm.toNat ^ 3) :=
  D.truncSum_coupled W hW1 hW β hπ hπp hπγ hβ hμ' X
end FixedNumerator
