-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.not_both_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:22:52.157383+00:00
-- url     : https://prove2.me/submissions/43426bb7-c5c4-4ec5-95aa-fb7f6c9ba59b

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
theorem _root_.solution {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : (a : 𝓞 K) ∈ la.asIdeal) (hb : (b : 𝓞 K) ∈ la.asIdeal) : False := by
  have hg := Nat.gcd_eq_gcd_ab a b
  have h1 : ((Nat.gcd a b : ℕ) : ℤ) = 1 := by rw [hab]; rfl
  have e : (1 : 𝓞 K) = (a : 𝓞 K) * ((Nat.gcdA a b : ℤ) : 𝓞 K) + (b : 𝓞 K) * ((Nat.gcdB a b : ℤ) : 𝓞 K) := by
    have : ((1 : ℤ) : 𝓞 K) = (((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b : ℤ) : 𝓞 K) := by
      rw [← hg, h1]
    push_cast at this
    exact this
  have hone : (1 : 𝓞 K) ∈ la.asIdeal := by
    rw [e]
    exact la.asIdeal.add_mem (la.asIdeal.mul_mem_right _ ha) (la.asIdeal.mul_mem_right _ hb)
  exact la.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hone)
end ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
