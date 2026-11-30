-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.locLen_quot_prime_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:56.475838+00:00
-- url     : https://prove2.me/submissions/c73d78a1-944b-48d7-a0f9-883dbe60bdc5

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {R : Type*} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {P : Ideal R} (p : PrimeSpectrum R) {s : R} (hsP : s ∈ P)
    (hs : s ∉ p.asIdeal) : locLen (R ⧸ P) p = 0 := by
  unfold locLen
  rw [Module.length_eq_zero_iff]
  have hz : ∀ z : LocalizedModule p.asIdeal.primeCompl (R ⧸ P), z = 0 := by
    intro z
    refine LocalizedModule.induction_on (fun m t => ?_) z
    rw [← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
    refine ⟨⟨s, hs⟩, ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hm : (s : R) • (Submodule.Quotient.mk r : R ⧸ P) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact P.mul_mem_right r hsP
    rw [smul_zero, smul_zero, Submonoid.smul_def, Submonoid.smul_def, smul_comm]
    change (t : R) • (s : R) • (Submodule.Quotient.mk r : R ⧸ P) = 0
    rw [hm, smul_zero]
  exact ⟨fun a b => by rw [hz a, hz b]⟩
end ReciprocityTheory.ChartRestriction.G.AI.I1
