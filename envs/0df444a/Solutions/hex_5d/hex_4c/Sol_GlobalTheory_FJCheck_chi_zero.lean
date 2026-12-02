-- Prove2me | solution 1 for GlobalTheory.FJCheck.chi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:34:14.295543+00:00
-- url     : https://prove2.me/submissions/89c272b0-4af5-421f-b969-24544420f800

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FJCheck
open ReciprocityTheory.ChartRestriction.G.FD NumberField MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.FJCheck
theorem _root_.solution {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) : X.χ 0 γ = 1 := by
  obtain ⟨n, hn, h⟩ := X.χ_fin 0
  have h0 : X.χ 0 γ ≠ 0 := fun e => by
    have := h γ hγ
    rw [e, zero_pow hn.ne'] at this
    exact zero_ne_one this
  have := X.χ_add 0 0 γ hγ
  rw [add_zero] at this
  exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact this)).symm
end GlobalTheory.FJCheck
