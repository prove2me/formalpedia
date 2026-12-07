-- Prove2me | solution 1 for AGProxGap.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:32:28.186335+00:00
-- url     : https://prove2.me/submissions/d2114aaa-3676-4042-894e-6cbaecbdead5

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_73.hex_a4.Def_AGProxGap_curve
import Definitions.hex_18.hex_1b.Def_AGProxGap_interDist

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve
open Classical

universe u v

namespace AG38Aux
open AGProxGap Polynomial

variable {Fq : Type u} [Field Fq]

/-- The difference polynomial at coordinate `i`. -/
noncomputable def dpoly {n ℓ : ℕ} (u c : Fin (ℓ + 1) → Fin n → Fq) (i : Fin n) : Fq[X] :=
  ∑ j : Fin (ℓ + 1), C (u j i - c j i) * X ^ (j : ℕ)

lemma curve_apply {n ℓ : ℕ} (u : Fin (ℓ + 1) → Fin n → Fq) (z : Fq) (i : Fin n) :
    curve u z i = ∑ j : Fin (ℓ + 1), z ^ (j : ℕ) * u j i := by
  simp [curve, Finset.sum_apply]

lemma eval_dpoly {n ℓ : ℕ} (u c : Fin (ℓ + 1) → Fin n → Fq) (i : Fin n) (z : Fq) :
    (dpoly u c i).eval z = curve u z i - curve c z i := by
  rw [curve_apply, curve_apply, ← Finset.sum_sub_distrib]
  simp only [dpoly, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dpoly_ne {n ℓ : ℕ} (u c : Fin (ℓ + 1) → Fin n → Fq) (i : Fin n) (j0 : Fin (ℓ + 1))
    (h : u j0 i ≠ c j0 i) : dpoly u c i ≠ 0 := by
  intro h0
  have := congrArg (fun p => p.coeff (j0 : ℕ)) h0
  simp only [dpoly, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j0] at this
  · simp at this
    exact h (sub_eq_zero.1 this)
  · intro j _ hj
    rw [if_neg]
    intro hv; exact hj (Fin.ext hv.symm)
  · intro hj; exact absurd (Finset.mem_univ _) hj

lemma dpoly_deg {n ℓ : ℕ} (u c : Fin (ℓ + 1) → Fin n → Fq) (i : Fin n) :
    (dpoly u c i).natDegree ≤ ℓ := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma count_zero {n ℓ a : ℕ} (u c : Fin (ℓ + 1) → Fin n → Fq) (i : Fin n) (j0 : Fin (ℓ + 1))
    (h : u j0 i ≠ c j0 i) (z : Fin a → Fq) (hz : Function.Injective z) :
    (Finset.univ.filter fun h : Fin a => curve u (z h) i = curve c (z h) i).card ≤ ℓ := by
  have hp := dpoly_ne u c i j0 h
  calc (Finset.univ.filter fun h : Fin a => curve u (z h) i = curve c (z h) i).card
      ≤ (dpoly u c i).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn z ?_ (hz.injOn)
        intro h hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_dpoly]
        exact sub_eq_zero.2 hh
    _ ≤ (dpoly u c i).roots.card := Multiset.toFinset_card_le _
    _ ≤ (dpoly u c i).natDegree := card_roots' _
    _ ≤ ℓ := dpoly_deg u c i

theorem main [Fintype Fq] {n ℓ : ℕ} (e a : ℕ)
    (ha : ℓ + 1 ≤ a) (u c : Fin (ℓ + 1) → Fin n → Fq) (z : Fin a → Fq)
    (hz : Function.Injective z) (hclose : ∀ h, hammingDist (curve u (z h)) (curve c (z h)) ≤ e) :
    (interDist u c : ℝ) ≤ (a : ℝ) / ((a : ℝ) - ℓ) * e := by
  have hkey : interDist u c * (a - ℓ) ≤ a * e := by
    calc interDist u c * (a - ℓ)
        = ∑ i : Fin n, (if (fun j => u j i) ≠ (fun j => c j i) then (a - ℓ) else 0) := by
          unfold interDist hammingDist
          rw [Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ i : Fin n, (Finset.univ.filter fun h : Fin a =>
            curve u (z h) i ≠ curve c (z h) i).card := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hi
            have h1 := count_zero u c i j0 hj0 z hz
            have h2 : (Finset.univ.filter fun h : Fin a => curve u (z h) i = curve c (z h) i).card +
                (Finset.univ.filter fun h : Fin a => curve u (z h) i ≠ curve c (z h) i).card = a := by
              rw [← Finset.card_union_of_disjoint]
              · have hU : (Finset.univ.filter fun h : Fin a => curve u (z h) i = curve c (z h) i) ∪
                    (Finset.univ.filter fun h : Fin a => curve u (z h) i ≠ curve c (z h) i) =
                    Finset.univ := by
                  ext h; simp [Classical.em]
                rw [hU]; simp
              · rw [Finset.disjoint_left]
                intro h h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact h2 h1
            omega
          · exact Nat.zero_le _
      _ = ∑ h : Fin a, hammingDist (curve u (z h)) (curve c (z h)) := by
          simp only [hammingDist, Finset.card_filter]
          rw [Finset.sum_comm]
      _ ≤ ∑ _h : Fin a, e := Finset.sum_le_sum fun h _ => hclose h
      _ = a * e := by simp
  have hpos : (0 : ℝ) < (a : ℝ) - ℓ := by
    have : (ℓ : ℝ) + 1 ≤ a := by exact_mod_cast ha
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have : ((interDist u c * (a - ℓ) : ℕ) : ℝ) ≤ ((a * e : ℕ) : ℝ) := by exact_mod_cast hkey
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at this
  exact this

end AG38Aux

open AGProxGap in
theorem solution {Fq : Type u} [Field Fq] [Fintype Fq] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e a : ℕ)
    (ha : ℓ + 1 ≤ a) (u c : Fin (ℓ + 1) → Fin n → Fq) (z : Fin a → Fq)
    (hz : Function.Injective z) (hclose : ∀ h, hammingDist (curve u (z h)) (curve c (z h)) ≤ e) :
    (interDist u c : ℝ) ≤ (a : ℝ) / ((a : ℝ) - ℓ) * e :=
  AG38Aux.main e a ha u c z hz hclose

