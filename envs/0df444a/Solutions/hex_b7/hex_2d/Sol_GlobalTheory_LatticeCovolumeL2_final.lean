-- Prove2me | solution 1 for GlobalTheory.LatticeCovolumeL2.final
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:13:04.040115+00:00
-- url     : https://prove2.me/submissions/8f773514-935d-48aa-9cd4-5aea60ff6548

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LatticeCovolumeL2
namespace GlobalTheory.LatticeCovolumeL2
theorem _root_.solution {g s : ℕ} (hs : s ≤ g) {dY dO D : ℝ} (hY : 0 < dY) (hD : 0 < D) {ι : Type} [Fintype ι] (u : ι → ℝ)
    (hu : ∀ i, 0 < u i) (h : dO = D * (∏ i, (u i / 2)) ^ 2 * dY) :
    (Real.sqrt (2 ^ g * dY))⁻¹ = (Real.sqrt (2 ^ (g - s) * dO))⁻¹ *
      (Real.sqrt D * ((Real.sqrt (2 ^ s))⁻¹ * ∏ _i : ι, (2 : ℝ)⁻¹)) * ∏ i, u i := by
  have hp : 0 < ∏ i, (u i / 2) := Finset.prod_pos fun i _ => half_pos (hu i)
  have e : (∏ _i : ι, (2 : ℝ)⁻¹) * ∏ i, u i = ∏ i, (u i / 2) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left, h, pow_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, e]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul hD.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
  have := Real.sqrt_pos.2 hY
  have := Real.sqrt_pos.2 hD
  have : 0 < Real.sqrt (2 ^ s) := by positivity
  have : 0 < Real.sqrt (2 ^ m) := by positivity
  field_simp
end GlobalTheory.LatticeCovolumeL2
