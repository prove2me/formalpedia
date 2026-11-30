-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.psTrunc_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:12.382134+00:00
-- url     : https://prove2.me/submissions/778156af-516b-4cba-8620-cdbb83820c98

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {k : Type} [CommRing k]
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution {σ : Type} [Fintype σ] [DecidableEq σ] (p : ℕ) (hp : p ≠ 0) (V : MvPowerSeries σ k)
    (hV : MvPowerSeries.constantCoeff V = 0) :
    psTrunc p (MvPowerSeries.expand p hp V) =
      ∑ j, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single j 1) V) * MvPolynomial.X j ^ p := by
  ext e
  have hR : MvPolynomial.coeff e
      (∑ j, MvPolynomial.C (MvPowerSeries.coeff (Finsupp.single j 1) V) * MvPolynomial.X j ^ p : MvPolynomial σ k) =
      ∑ j, if Finsupp.single j p = e then MvPowerSeries.coeff (Finsupp.single j 1) V else 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [hR]
  by_cases hs : ∃ j, Finsupp.single j p = e
  · obtain ⟨j, rfl⟩ := hs
    rw [GermFun.coeff_psTrunc _ _ _ (by simp), Finset.sum_eq_single j, if_pos rfl]
    · have : Finsupp.single j p = p • Finsupp.single j 1 := by simp
      rw [this, MvPowerSeries.coeff_expand_smul]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb ((Finsupp.single_left_inj hp).1 h)
    · simp
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun h => hs ⟨j, h⟩]
    by_cases hd : e.degree ≤ p
    · rw [GermFun.coeff_psTrunc _ _ _ hd]
      by_cases hdv : ∀ i, p ∣ e i
      · choose c hc using hdv
        let e' : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm c
        have he : e = p • e' := by ext i; simp [e', hc]
        have hdeg : e'.degree ≤ 1 := by
          rw [he, map_nsmul, smul_eq_mul] at hd
          by_contra hh
          have : p * 2 ≤ p * e'.degree := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [he, MvPowerSeries.coeff_expand_smul]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
        · rw [(Finsupp.degree_eq_zero_iff _).1 h0]
          simpa using hV
        · exfalso
          have h1' : e' ∈ {d : σ →₀ ℕ | d.degree = 1} := h1
          rw [← Finsupp.range_single_one] at h1'
          obtain ⟨j, hj⟩ := h1'
          exact hs ⟨j, by rw [he, ← hj]; simp⟩
      · push Not at hdv
        obtain ⟨i, hi⟩ := hdv
        exact MvPowerSeries.coeff_expand_of_not_dvd _ _ _ hi
    · rw [psTrunc, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      rintro rfl
      apply hd
      have := (Finset.mem_filter.1 hb).2
      simpa [Finsupp.degree_apply, Finsupp.sum] using this
end PositivityTheory.HtPt.Ce
