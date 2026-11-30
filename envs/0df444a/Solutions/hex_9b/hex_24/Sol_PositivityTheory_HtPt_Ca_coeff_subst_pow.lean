-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.coeff_subst_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:26.000381+00:00
-- url     : https://prove2.me/submissions/9182e650-c0ec-467f-a84f-5d8f968c208f

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {σ : Type} [Fintype σ] (w : σ → ℕ) (hw : ∀ s, 1 ≤ w s) (f : MvPowerSeries σ R)
    (D E : σ →₀ ℕ) (h : ∀ t, E t = w t * D t) :
    coeff E (subst (fun s => (X s : MvPowerSeries σ R) ^ w s) f) = coeff D f := by
  classical
  have key : ∀ (S : Finset σ) (g : σ → ℕ),
      ∏ s ∈ S, (X s : MvPowerSeries σ R) ^ g s = monomial (∑ s ∈ S, Finsupp.single s (g s)) 1 := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  have hs : HasSubst (fun s => (X s : MvPowerSeries σ R) ^ w s) :=
    hasSubst_of_constantCoeff_zero (fun s => by
      simp [zero_pow (show w s ≠ 0 by have := hw s; omega)])
  have hp : ∀ D' : σ →₀ ℕ, (D'.prod fun s e => ((X s : MvPowerSeries σ R) ^ w s) ^ e) =
      monomial (∑ s ∈ D'.support, Finsupp.single s (w s * D' s)) 1 := by
    intro D'
    rw [Finsupp.prod, ← key]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← pow_mul]
  have hpt : ∀ (D' : σ →₀ ℕ) t, (∑ s ∈ D'.support, Finsupp.single s (w s * D' s)) t = w t * D' t := by
    intro D' t
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with ht
    · rfl
    · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]
  have hev : ∀ D' : σ →₀ ℕ, E = (∑ s ∈ D'.support, Finsupp.single s (w s * D' s)) ↔ D' = D := by
    intro D'
    constructor
    · intro h'
      ext t
      have := hpt D' t
      rw [← h', h t] at this
      exact (Nat.eq_of_mul_eq_mul_left (hw t) this).symm
    · rintro rfl
      ext t
      rw [hpt, h]
  rw [coeff_subst hs, finsum_eq_single _ D]
  · rw [hp, coeff_monomial, if_pos ((hev D).mpr rfl), smul_eq_mul, mul_one]
  · intro D' hD'
    rw [hp, coeff_monomial, if_neg, smul_zero]
    intro h'
    exact hD' ((hev D').mp h')
end PositivityTheory.HtPt.Ca
