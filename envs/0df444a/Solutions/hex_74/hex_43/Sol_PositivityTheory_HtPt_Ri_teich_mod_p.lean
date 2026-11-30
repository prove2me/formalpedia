-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.teich_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:51:07.021389+00:00
-- url     : https://prove2.me/submissions/82fcb6db-1b81-4e40-8204-530dfe85909d

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj
import Theorems.hex_48.hex_aa.Thm_PositivityTheory_HtPt_Ri_alg_mem_pInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hv : v.Integers R) {t : C} (ht : t ^ p = t) (n : ℕ)
    (h : v (t - n) < 1) : t - n ∈ pInt (C := C) R p := by
  obtain ⟨μ, hμ⟩ := hv.exists_of_le_one h.le
  have ht' : (μ + n) ^ p = μ + n := hv.hom_inj (by
    rw [map_pow, map_add, hμ, map_natCast, sub_add_cancel, ht])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out μ (n : R)
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ (n : ℤ) ^ p - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
  have hk' : (n : R) ^ p - n = p * (k : R) := by exact_mod_cast congrArg (Int.cast : ℤ → R) hk
  have hu : IsUnit (1 - μ ^ (p - 1)) := by
    rw [hv.isUnit_iff_valuation_eq_one, map_sub, map_one]
    apply v.map_one_sub_of_lt
    rw [map_pow, map_pow, hμ]
    exact pow_lt_one₀ (by positivity) h (by have := hp.out.two_le; omega)
  have e : μ ^ p = μ * μ ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
  rw [← hμ]
  apply alg_mem_pInt
  rw [← Ideal.mul_unit_mem_iff_mem _ hu]
  refine Ideal.mem_span_singleton'.2 ⟨k + μ * n * r, ?_⟩
  linear_combination ht' - hr - hk' - e
end PositivityTheory.HtPt.Ri
