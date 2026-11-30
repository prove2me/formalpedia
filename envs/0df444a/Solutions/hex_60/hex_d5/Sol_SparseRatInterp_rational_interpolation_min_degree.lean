-- Prove2me | solution 1 for SparseRatInterp.rational_interpolation_min_degree
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T15:20:23.326642+00:00
-- url     : https://prove2.me/submissions/83751f36-48af-42d5-9d8b-131fe52b657d

import Mathlib
open MvPolynomial

section -- SparseGridRational


namespace SparseRatInterp

open MvPolynomial

theorem rational_grid_cross_eq {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g p q : MvPolynomial σ K) (hg : g ≠ 0)
    (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d)
    (hdp : p.totalDegree ≤ d) (hdq : q.totalDegree ≤ d)
    (fit : ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
      eval x p = (eval x f / eval x g) * eval x q) : p * g = f * q := by
  let H := (p * g - f * q) * g
  have hpg : (p * g).totalDegree ≤ 2 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hfq : (f * q).totalDegree ≤ 2 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hsub : (p * g - f * q).totalDegree ≤ 2 * d :=
    (totalDegree_sub _ _).trans (max_le hpg hfq)
  have hdeg : H.totalDegree ≤ 3 * d :=
    (totalDegree_mul _ _).trans (by omega)
  have hzero : H = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset H S
    · intro i
      exact ((degreeOf_le_totalDegree H i).trans hdeg).trans_lt (hS i)
    · intro x hx
      simp only [H, map_mul, map_sub]
      by_cases hd : eval x g = 0
      · simp [hd]
      · have hfit := fit x hx hd
        have hcross : eval x p * eval x g = eval x f * eval x q := by
          apply (eq_div_iff hd).mp
          exact hfit.trans (div_mul_eq_mul_div _ _ _)
        rw [hcross, sub_self, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg)

/-- The linear interpolation constraints always admit the input pair. Any
nonzero bounded-degree solution has nonzero second component and represents
the same rational function. Points where the real denominator vanishes are
left out of the constraints. -/
theorem rational_grid_all_nonzero_solutions {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g : MvPolynomial σ K) (hg : g ≠ 0) (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    let Valid := fun a b : MvPolynomial σ K => a.totalDegree ≤ d ∧ b.totalDegree ≤ d ∧
      ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b
    Valid f g ∧
      ∀ a b, Valid a b → (a,b) ≠ (0,0) → b ≠ 0 ∧ a * g = f * b := by
  dsimp only
  refine ⟨⟨hdf, hdg, fun x _ h => by field_simp⟩, ?_⟩
  intro a b ⟨hda, hdb, hfit⟩ hnonzero
  have hcross := rational_grid_cross_eq d S hS f g a b hg hdf hdg hda hdb hfit
  refine ⟨?_, hcross⟩
  intro hb
  subst b
  have hz : a * g = 0 := by simpa using hcross
  have ha := (mul_eq_zero.mp hz).resolve_right hg
  exact hnonzero (by simp [ha])

end SparseRatInterp

#print axioms SparseRatInterp.rational_grid_all_nonzero_solutions

end

section -- SparseGridMinimal


namespace SparseRatInterp

open MvPolynomial

/-- A degree-bounded interpolant whose denominator has minimum degree
is already reduced. No computation of a multivariate gcd is necessary. -/
theorem rational_grid_minimal_denominator {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g p q : MvPolynomial σ K) (hg : g ≠ 0)
    (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d)
    (hdp : p.totalDegree ≤ d) (hdq : q.totalDegree ≤ d)
    (hnz : (p,q) ≠ (0,0))
    (fit : ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
      eval x p = (eval x f / eval x g) * eval x q)
    (minimal : ∀ a b : MvPolynomial σ K, a.totalDegree ≤ d → b.totalDegree ≤ d →
      (a,b) ≠ (0,0) →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b) →
      q.totalDegree ≤ b.totalDegree) :
    q ≠ 0 ∧ p * g = f * q ∧ IsRelPrime p q := by
  obtain ⟨hq, hcross⟩ :=
    (rational_grid_all_nonzero_solutions d S hS f g hg hdf hdg).2 p q ⟨hdp, hdq, fit⟩ hnz
  refine ⟨hq, hcross, ?_⟩
  intro u hp hqu
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hqu
  have hu : u ≠ 0 := fun h => hq (by rw [hb, h, zero_mul])
  have hb₀ : b ≠ 0 := fun h => hq (by rw [hb, h, mul_zero])
  have hab : a * g = f * b := by
    apply mul_left_cancel₀ hu
    calc
      u * (a * g) = p * g := by rw [ha, mul_assoc]
      _ = f * q := hcross
      _ = u * (f * b) := by rw [hb]; ring
  have hda : a.totalDegree ≤ d := by
    by_cases ha₀ : a = 0
    · simp [ha₀]
    · rw [ha, totalDegree_mul_of_isDomain hu ha₀] at hdp
      omega
  have hdegrees : q.totalDegree = u.totalDegree + b.totalDegree := by
    rw [hb, totalDegree_mul_of_isDomain hu hb₀]
  have hdb : b.totalDegree ≤ d := by omega
  have hm := minimal a b hda hdb (fun h => hb₀ (congrArg Prod.snd h)) (by
    intro x _ hx
    have h := congrArg (eval x) hab
    simp only [map_mul] at h
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hx).2 h)
  have hzero : u.totalDegree = 0 := by omega
  have hr := totalDegree_eq_zero_iff_eq_C.mp hzero
  exact isUnit_iff_eq_C_of_isReduced.mpr
    ⟨_, isUnit_iff_ne_zero.mpr (fun hz => hu (hr.trans (by simp [hz]))), hr⟩

end SparseRatInterp

end

namespace SparseRatInterp

theorem _root_.solution {K σ : Type*} [Field K] [Finite σ]
    (d : ℕ) (S : σ → Finset K) (hS : ∀ i, 3 * d < (S i).card)
    (f g p q : MvPolynomial σ K) (hg : g ≠ 0)
    (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d)
    (hdp : p.totalDegree ≤ d) (hdq : q.totalDegree ≤ d)
    (hnz : (p,q) ≠ (0,0))
    (fit : ∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
      eval x p = (eval x f / eval x g) * eval x q)
    (minimal : ∀ a b : MvPolynomial σ K, a.totalDegree ≤ d → b.totalDegree ≤ d →
      (a,b) ≠ (0,0) →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → eval x g ≠ 0 →
        eval x a = (eval x f / eval x g) * eval x b) →
      q.totalDegree ≤ b.totalDegree) :
    q ≠ 0 ∧ p * g = f * q ∧ IsRelPrime p q := rational_grid_minimal_denominator d S hS f g p q hg hdf hdg hdp hdq hnz fit minimal

end SparseRatInterp
