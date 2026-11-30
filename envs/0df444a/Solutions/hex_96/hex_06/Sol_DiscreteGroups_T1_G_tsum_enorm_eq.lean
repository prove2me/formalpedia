-- Prove2me | solution 1 for DiscreteGroups.T1.G.tsum_enorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:37.393999+00:00
-- url     : https://prove2.me/submissions/2d621e0a-171e-47b0-9b1a-5f3410ec5e3e

import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
set_option linter.unusedSimpArgs false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution (hb : KerBasic) {φ : X.G → ℂ} (hφ : Tst φ) (x y : X.G) :
    ∑' γ : X.Γ, ‖φ (x⁻¹ * (γ : X.G) * y)‖ₑ = ‖ker X.Γ (fun w => ((‖φ w‖ : ℝ) : ℂ)) x y‖ₑ := by
  have hfin := (hb X φ hφ).1 x y
  set s := hfin.toFinset
  have hs : (Function.support fun γ : X.Γ => ‖φ (x⁻¹ * (γ : X.G) * y)‖ₑ) ⊆ s := by
    intro γ hγ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    simpa using hγ
  have hs' : (Function.support fun γ : X.Γ => ((‖φ (x⁻¹ * (γ : X.G) * y)‖ : ℝ) : ℂ)) ⊆ s := by
    intro γ hγ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    simpa using hγ
  rw [tsum_eq_sum' hs]
  unfold ker
  rw [finsum_eq_sum_of_support_subset _ hs', ← Complex.ofReal_sum, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp [ofReal_norm]
end DiscreteGroups.T1.G
