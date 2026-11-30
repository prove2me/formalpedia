-- Prove2me | solution 1 for Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.subst_sub_subst_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:51:27.827836+00:00
-- url     : https://prove2.me/submissions/cfc9902b-52ee-426e-ad50-bf7648bd862a

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Theorems.hex_33.hex_dc.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_coeff_pow_mul_lt
import Theorems.hex_da.hex_73.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_trunc_decomp
import Theorems.hex_6d.hex_41.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_algHom_coe
import Theorems.hex_85.hex_78.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_coeff_qn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open PowerSeries
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
private theorem natDegree_trunc_lt_of_pos (a : PowerSeries O) {N : ℕ} (hN : 0 < N) :
    (trunc N a).natDegree < N := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  first
  | exact PowerSeries.natDegree_trunc_lt a N'
  | exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [PowerSeries.coeff_trunc, if_neg (by omega)])
private theorem coeff_algHom_eq_sum_range_of_lt (σ : PowerSeries O →ₐ[O] PowerSeries O)
    (hσ : constantCoeff (σ X) = 0) (a : PowerSeries O) {m N : ℕ} (hN : m < N) :
    coeff m (σ a) = ∑ n ∈ Finset.range N, coeff n a * coeff m (σ X ^ n) := by
  obtain ⟨b, hb⟩ := trunc_decomp a N
  have hdeg := natDegree_trunc_lt_of_pos a (lt_of_le_of_lt (Nat.zero_le m) hN)
  rw [show σ a = σ ((trunc N a : PowerSeries O) + X ^ N * b) from congrArg σ hb, map_add, map_mul,
    map_pow, algHom_coe, map_add,
    coeff_pow_mul_lt hσ hN, add_zero,
    Polynomial.aeval_eq_sum_range' hdeg, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  first
  | rw [map_smul, smul_eq_mul, PowerSeries.coeff_trunc, if_pos hi]
  | rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_trunc, if_pos hi]
  | simp [PowerSeries.coeff_trunc, hi]
private theorem hasSubst_of_constantCoeff_eq_zero_level_letter_cocycles {Y : PowerSeries O}
    (hY : constantCoeff Y = 0) : PowerSeries.HasSubst Y := by
  first
  | exact PowerSeries.HasSubst.of_constantCoeff_zero' hY
  | exact PowerSeries.HasSubst.of_constantCoeff_zero hY
  | exact ⟨1, by rw [pow_one]; exact hY⟩
private theorem coeff_subst_eq_sum_range_of_lt {Y : PowerSeries O} (hY : constantCoeff Y = 0)
    (a : PowerSeries O) {m N : ℕ} (hN : m < N) :
    coeff m (a.subst Y) = ∑ n ∈ Finset.range N, coeff n a * coeff m (Y ^ n) := by
  have hs := hasSubst_of_constantCoeff_eq_zero_level_letter_cocycles hY
  let σ : PowerSeries O →ₐ[O] PowerSeries O := PowerSeries.substAlgHom hs
  have h1 : ∀ f : PowerSeries O, σ f = f.subst Y := fun f => by
    first
    | rfl
    | simp [σ, PowerSeries.coe_substAlgHom]
  have h2 : σ X = Y := by
    rw [h1]
    first
    | exact PowerSeries.subst_X hs
    | simp [hs]
  have h3 := coeff_algHom_eq_sum_range_of_lt σ (by rw [h2]; exact hY) a hN
  rw [h2, h1] at h3
  exact h3
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
end
end

set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
theorem _root_.solution {Y Z : PowerSeries O} (hY : constantCoeff Y = 0)
    (hZ : constantCoeff Z = 0) (a : PowerSeries O) : (Y - Z) ∣ a.subst Y - a.subst Z := by
  classical
  have hYZ : ∀ n, (Y - Z) * qn Y Z n = Y ^ n - Z ^ n := fun n => by
    unfold qn
    rw [mul_comm]
    first
    | exact geom_sum₂_mul Y Z n
    | exact (Commute.all Y Z).geom_sum₂_mul n
  have stab : ∀ q M, q + 2 ≤ M →
      ∑ n ∈ Finset.range M, coeff n a * coeff q (qn Y Z n) =
        ∑ n ∈ Finset.range (q + 2), coeff n a * coeff q (qn Y Z n) := by
    intro q M hM
    symm
    refine Finset.sum_subset (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega) fun n _ hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [coeff_qn hY hZ (by omega), mul_zero]
  refine ⟨PowerSeries.mk fun q =>
    ∑ n ∈ Finset.range (q + 2), coeff n a * coeff q (qn Y Z n), ?_⟩
  ext m
  symm
  have hm : m < m + 2 := by omega
  rw [map_sub, PowerSeries.coeff_mul, coeff_subst_eq_sum_range_of_lt hY a hm,
    coeff_subst_eq_sum_range_of_lt hZ a hm, ← Finset.sum_sub_distrib]
  have h1 : ∀ n, coeff n a * coeff m (Y ^ n) - coeff n a * coeff m (Z ^ n) =
      ∑ p ∈ Finset.antidiagonal m, coeff p.1 (Y - Z) * (coeff n a * coeff p.2 (qn Y Z n)) := by
    intro n
    have e := congrArg (coeff m) (hYZ n)
    rw [map_sub, PowerSeries.coeff_mul] at e
    rw [← mul_sub, ← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.sum_congr rfl fun n _ => h1 n]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [PowerSeries.coeff_mk, ← Finset.mul_sum,
    stab p.2 (m + 2) (by rw [Finset.mem_antidiagonal] at hp; omega)]
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
