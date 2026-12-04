-- Prove2me | solution 1 for GlobalTheory.ZerosNearOne.density_and_regions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:33:13.214781+00:00
-- url     : https://prove2.me/submissions/386734bc-af3f-422f-8340-8406ed3ea055

import Mathlib
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_d2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReLtOneOfZero
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NeOneOfIsPrimitive
import Definitions.hex_9a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InRegionMono
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DensityAndRegions
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_LandauPageRegion_main
import Theorems.hex_65.hex_59.Thm_GlobalTheory_LogDerivZeros_main
import Theorems.hex_52.hex_55.Thm_GlobalTheory_RealZeroNearOne_main
import Theorems.hex_60.hex_11.Thm_GlobalTheory_ZeroDensityMult_zero_density_mult
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_ZeroFreeHalf_main
import Theorems.hex_76.hex_30.Thm_GlobalTheory_ZetaWide_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open GlobalTheory GlobalTheory.ZerosNearOne
namespace GlobalTheory.ZerosNearOne
theorem _root_.solution : ∃ C1 c : ℝ, 0 < C1 ∧ 0 < c ∧
    (∀ Q : ℝ, 3 ≤ Q → ∀ T : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ), (∀ p ∈ T, ((p.1 + 1 : ℕ) : ℝ) ≤ Q ∧ p.2.1.IsPrimitive ∧ LFunction p.2.1 p.2.2 = 0 ∧ 1 - 1 / 400 ≤ p.2.2.re ∧ |p.2.2.im| ≤ Q) → ((∑ p ∈ T, analyticOrderNatAt (LFunction p.2.1) p.2.2 : ℕ) : ℝ) ≤ C1 * Q ^ ((1 : ℝ) / 4)) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → 3 ≤ N → ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 - c / Real.log (max (N : ℝ) (N * |ρ.im|)) ≤ ρ.re → IsRealChar χ ∧ ρ.im = 0 ∧ analyticOrderNatAt (LFunction χ) ρ = 1 ∧ ∀ ρ' : ℂ, LFunction χ ρ' = 0 → 1 - c / Real.log (max (N : ℝ) (N * |ρ'.im|)) ≤ ρ'.re → ρ' = ρ) ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3)) := by
  obtain ⟨C, hC, H⟩ := GlobalTheory.ZeroDensityMult.zero_density_mult
  obtain ⟨c, hc, H2, H3⟩ := GlobalTheory.ZeroFreeHalf.main GlobalTheory.LandauPageRegion.main
  exact ⟨C, c, hC, hc, H, H2, H3⟩
end GlobalTheory.ZerosNearOne
