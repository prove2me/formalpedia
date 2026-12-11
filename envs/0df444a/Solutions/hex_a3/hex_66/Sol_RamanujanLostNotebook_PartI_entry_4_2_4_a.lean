-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_4_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:39.342168+00:00
-- url     : https://prove2.me/submissions/f3790fc2-049d-42b2-a17a-8b29a46fce2f

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_f`

Title: Sign of u coefficients in residue 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.32).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

def r4uLow {R : Type*} [CommSemiring R] (d : ℕ)
    (f g : PowerSeries R) : Prop :=
  ∀ j ≤ d, f.coeff j = g.coeff j

theorem r4uLow_mul {R : Type*} [CommSemiring R] {d : ℕ}
    {f g u v : PowerSeries R} (h : r4uLow d f g) (h' : r4uLow d u v) :
    r4uLow d (f*u) (g*v) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

theorem r4uLow_prod {R : Type*} [CommSemiring R] (d : ℕ)
    (s : Finset ℕ) (f g : ℕ → PowerSeries R)
    (h : ∀ i ∈ s, r4uLow d (f i) (g i)) :
    r4uLow d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r4uLow]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact r4uLow_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def r4uStable {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ i, r4uLow i (f i) 1

def r4uProd {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun d => (∏ i ∈ Finset.range d, f i).coeff d)

theorem r4uProd_coeff {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4uStable f) (d N : ℕ) (hN : d ≤ N) :
    (r4uProd f).coeff d = (∏ i ∈ Finset.range N, f i).coeff d := by
  simp only [r4uProd, PowerSeries.coeff_mk]
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, ih]
    let p : PowerSeries R := ∏ i ∈ Finset.range N, f i
    have hh : r4uLow N (p * f N) (p * 1) :=
      r4uLow_mul (fun _ _ => rfl) (hf N)
    simpa only [mul_one, p] using (hh d hN).symm

theorem r4uProd_low {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4uStable f) (N : ℕ) :
    r4uLow N (r4uProd f) (∏ i ∈ Finset.range N, f i) :=
  fun d hd => r4uProd_coeff f hf d N hd

theorem r4uProd_mul {R : Type*} [CommSemiring R]
    (f g : ℕ → PowerSeries R) (hf : r4uStable f) (hg : r4uStable g) :
    r4uProd (fun i => f i * g i) = r4uProd f * r4uProd g := by
  ext d
  simp only [r4uProd, PowerSeries.coeff_mk, Finset.prod_mul_distrib]
  exact (r4uLow_mul (r4uProd_low f hf d) (r4uProd_low g hg d) d le_rfl).symm

theorem r4uProd_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : ℕ → PowerSeries R) :
    PowerSeries.map f (r4uProd u) = r4uProd (fun i => PowerSeries.map f (u i)) := by
  ext d
  simp only [PowerSeries.coeff_map, r4uProd, PowerSeries.coeff_mk, ← map_prod]

def r4uNeg (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then 1 - X^(i+1) else 1

def r4uGeom (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)
    else 1

theorem r4uNeg_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4uStable (r4uNeg R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · simp [r4uNeg, h, PowerSeries.coeff_X_pow, show j ≠ i+1 by omega]
  · simp [r4uNeg, h]

theorem r4uGeom_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4uStable (r4uGeom R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · rw [r4uGeom, if_pos h, PowerSeries.coeff_expand]
    by_cases hz : j = 0
    · simp [hz]
    · have hn : ¬ (i+1) ∣ j := by
        intro hh
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hh
        omega
      simp [hn, PowerSeries.coeff_one, hz]
  · simp [r4uGeom, h]

def r4uP (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4uProd (r4uNeg R s)

def r4uG (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4uProd (r4uGeom R s)

theorem r4uPG (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4uP R s * r4uG R s = 1 := by
  classical
  rw [r4uP, r4uG, ← r4uProd_mul _ _ (r4uNeg_stable R s) (r4uGeom_stable R s)]
  have h : (fun i => r4uNeg R s i * r4uGeom R s i) = fun _ => (1 : PowerSeries R) := by
    funext i
    by_cases hi : s (i+1)
    · have hh := congrArg (PowerSeries.expand (i+1) (Nat.succ_ne_zero i))
          (PowerSeries.mk_one_mul_one_sub_eq_one R)
      rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at hh
      simpa [r4uNeg, r4uGeom, hi, mul_comm] using hh
    · simp [r4uNeg, r4uGeom, hi]
  rw [h]
  ext d
  simp [r4uProd]

theorem r4uP_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4uP R s) = r4uP S s := by
  classical
  rw [r4uP, r4uP, r4uProd_map]
  congr 1
  funext i
  by_cases h : s (i+1) <;> simp [r4uNeg, h]

theorem r4uG_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4uG R s) = r4uG S s := by
  classical
  rw [r4uG, r4uG, r4uProd_map]
  congr 1
  funext i
  ext d
  by_cases h : s (i+1)
  · simp [r4uGeom, h, PowerSeries.coeff_expand, apply_ite f]
  · simp [r4uGeom, h]

theorem r4uP_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4uP R (fun k => s k ∨ t k) = r4uP R s * r4uP R t := by
  classical
  rw [r4uP, r4uP, r4uP, ← r4uProd_mul _ _ (r4uNeg_stable R s) (r4uNeg_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4uNeg, hs, ht]

theorem r4uP_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4uP R s = r4uP R t := by
  classical
  unfold r4uP
  congr 1
  funext i
  simp [r4uNeg, h _ (by omega : 0 < i+1)]

theorem r4uG_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4uG R s = r4uG R t := by
  classical
  unfold r4uG
  congr 1
  funext i
  simp [r4uGeom, h _ (by omega : 0 < i+1)]

theorem r4uP_G_complement (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4uP R s * r4uG R (fun _ => True) = r4uG R (fun k => ¬ s k) := by
  have h := r4uP_union R s (fun k => ¬ s k) (fun k _ hk => hk.2 hk.1)
  have hall : r4uP R (fun k => s k ∨ ¬ s k) = r4uP R (fun _ => True) :=
    r4uP_congr R (fun k _ => iff_true_intro (Classical.em (s k)))
  rw [hall] at h
  calc
    _ = (r4uP R s * r4uG R (fun _ => True)) *
        (r4uP R (fun k => ¬ s k) * r4uG R (fun k => ¬ s k)) := by rw [r4uPG, mul_one]
    _ = (r4uP R s * r4uP R (fun k => ¬ s k)) *
        r4uG R (fun _ => True) * r4uG R (fun k => ¬ s k) := by ring
    _ = _ := by rw [← h, r4uPG, one_mul]

theorem r4uGeom_nonneg (s : ℕ → Prop) (i d : ℕ) :
    0 ≤ (r4uGeom ℤ s i).coeff d := by
  classical
  by_cases h : s (i+1)
  · simp only [r4uGeom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> norm_num
  · simp only [r4uGeom, if_neg h, PowerSeries.coeff_one]
    split_ifs <;> norm_num

theorem r4uGeom_zero (s : ℕ → Prop) (i : ℕ) :
    (r4uGeom ℤ s i).coeff 0 = 1 := by
  classical
  by_cases h : s (i+1) <;> simp [r4uGeom, h, PowerSeries.coeff_expand]

theorem r4uGeom_partial_nonneg (s : ℕ → Prop) (N d : ℕ) :
    0 ≤ (∏ i ∈ Finset.range N, r4uGeom ℤ s i).coeff d := by
  induction N generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (ih x.1) (r4uGeom_nonneg s N x.2))

theorem r4uG_nonneg (s : ℕ → Prop) (d : ℕ) : 0 ≤ (r4uG ℤ s).coeff d :=
  by simpa [r4uG, r4uProd] using r4uGeom_partial_nonneg s d d

theorem r4uGeom_partial_mono (s : ℕ → Prop) (N d : ℕ) :
    (∏ i ∈ Finset.range N, r4uGeom ℤ s i).coeff d ≤
      (∏ i ∈ Finset.range (N+1), r4uGeom ℤ s i).coeff d := by
  rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
  have hd0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  have hh := Finset.single_le_sum
    (f := fun x : ℕ × ℕ => (∏ i ∈ Finset.range N, r4uGeom ℤ s i).coeff x.1 *
      (r4uGeom ℤ s N).coeff x.2)
    (fun x _ => mul_nonneg (r4uGeom_partial_nonneg s N x.1) (r4uGeom_nonneg s N x.2))
    hd0
  simpa [r4uGeom_zero] using hh

theorem r4uG_pos (s : ℕ → Prop) (hs : s 1) (d : ℕ) : 1 ≤ (r4uG ℤ s).coeff d := by
  classical
  have h : ∀ N, 1 ≤ N → 1 ≤ (∏ i ∈ Finset.range N, r4uGeom ℤ s i).coeff d := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [r4uGeom, hs, PowerSeries.coeff_expand]
    | succ N hN ih => exact ih.trans (r4uGeom_partial_mono s N d)
  rw [r4uG, r4uProd_coeff _ (r4uGeom_stable ℤ s) d (d+1) (by omega)]
  exact h (d+1) (by omega)

/- Analytic realization of the stabilized denominator products. -/
def r4uAfac (s : ℕ → Prop) (q : ℂ) (i : ℕ) : ℂ := by
  classical
  exact if s (i+1) then 1-q^(i+1) else 1

def r4uA (s : ℕ → Prop) (q : ℂ) : ℂ := ∏' i : ℕ, r4uAfac s q i

theorem r4uA_multipliable (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (r4uAfac s q) := by
  classical
  let u : ℕ → ℂ := fun i => if s (i+1) then -(q^(i+1)) else 0
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
  have hsum : Summable (fun i => ‖u i‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    by_cases hi : s (i+1)
    · simp [u, hi, norm_pow, pow_succ, mul_comm]
    · simp only [u, if_neg hi, norm_zero]
      positivity
  have hprod := multipliable_one_add_of_summable hsum
  apply hprod.congr
  intro i
  by_cases hi : s (i+1) <;> simp [r4uAfac, u, hi, sub_eq_add_neg]

theorem r4uA_union (s t : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4uA (fun k => s k ∨ t k) q = r4uA s q * r4uA t q := by
  classical
  unfold r4uA
  rw [← (r4uA_multipliable s q hq).tprod_mul (r4uA_multipliable t q hq)]
  apply tprod_congr
  intro i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4uAfac, hs, ht]

def r4uEval (p : PowerSeries ℂ) (q z : ℂ) : Prop :=
  HasSum (fun d : ℕ => p.coeff d * q^d) z

theorem r4uEval_mul {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4uEval p q z) (hr : r4uEval r q w) : r4uEval (p*r) q (z*w) :=
  RNotes.PartIII.Chapter06.Entry_6_4_3_Period.hasSum_coeff_mul643 p r q z w hp hr

theorem r4uEval_sub {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4uEval p q z) (hr : r4uEval r q w) : r4uEval (p-r) q (z-w) := by
  unfold r4uEval at hp hr ⊢
  refine (hp.sub hr).congr_fun ?_
  intro i
  simp [sub_mul]

theorem r4uEval_expand (p : PowerSeries ℂ) (q z : ℂ) (h : r4uEval p (q^5) z) :
    r4uEval (PowerSeries.expand 5 (by norm_num) p) q z := by
  let e : ℕ → ℕ := fun i => 5*i
  have he : Function.Injective e := by intro i j hij; dsimp [e] at hij; omega
  let f : ℕ → ℂ := fun i => p.coeff i * (q^5)^i
  have hf : HasSum f z := h
  have hs : HasSum (Function.extend e f 0) z := (hasSum_extend_zero he).2 hf
  unfold r4uEval
  apply hs.congr_fun
  intro i
  rw [PowerSeries.coeff_expand]
  by_cases hi : 5 ∣ i
  · obtain ⟨k,rfl⟩ := hi
    rw [if_pos (dvd_mul_right 5 k), Nat.mul_div_cancel_left _ (by decide : 0 < 5),
      show 5*k = e k by rfl, he.extend_apply]
    simp [f, e, pow_mul]
  · rw [if_neg hi, zero_mul]
    have hnr : i ∉ Set.range e := by
      rintro ⟨k,rfl⟩
      exact hi (dvd_mul_right 5 k)
    rw [Function.extend_apply' _ _ _ hnr] <;> rfl

theorem r4uEval_unique (p r : PowerSeries ℂ) (f : ℂ → ℂ)
    (hp : ∀ q, ‖q‖ < (1/16 : ℝ) → r4uEval p q (f q))
    (hr : ∀ q, ‖q‖ < (1/16 : ℝ) → r4uEval r q (f q)) : p = r := by
  let ρ : NNReal := ⟨(1/32 : ℝ), by norm_num⟩
  have hρ : (ρ : ℝ) < (1/16 : ℝ) := by
    change (1/32 : ℝ) < 1/16
    norm_num
  have hρpos : 0 < ρ := by
    change (0 : ℝ) < 1/32
    norm_num
  have habs : ‖((ρ : ℝ) : ℂ)‖ = (ρ : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.coe_nonneg]
  have aux (u : PowerSeries ℂ) (hu : ∀ q, ‖q‖ < (1/16 : ℝ) → r4uEval u q (f q)) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun d => u.coeff d))
        0 (ρ : ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hρpos, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h : HasSum (fun d : ℕ => u.coeff d * ((ρ : ℝ) : ℂ)^d)
          (f ((ρ : ℝ) : ℂ)) := hu _ (by rw [habs]; exact hρ)
      have hn : Summable (fun d : ℕ => ‖u.coeff d * ((ρ : ℝ) : ℂ)^d‖) :=
        summable_norm_iff.mpr h.summable
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, habs] using hn
    · intro y hy
      have hy' : ‖y‖ < (ρ : ℝ) := by
        simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
      simpa only [r4uEval, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
        using hu y (hy'.trans hρ)
  have hh := (aux p hp).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (aux r hr).hasFPowerSeriesAt
  apply PowerSeries.ext
  intro d
  have h := congrArg (fun v : FormalMultilinearSeries ℂ ℂ ℂ => v.coeff d) hh
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h

open RNotesQseries.Pending.JTPFormalPSPentagonal

theorem r4uP_partial_bound (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4uNeg ℂ s i).coeff d‖ ≤ (8 : ℝ)^N := by
  classical
  induction N generalizing d with
  | zero => by_cases hd : d=0 <;> simp [hd]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := norm_coeff_mul_apFactorPS_complex_le
          (∏ i ∈ Finset.range N, r4uNeg ℂ s i) ((8 : ℝ)^N)
          (by positivity) ih d (N+1) 0 0
      calc
        _ ≤ 2 * (8 : ℝ)^N := by simpa [r4uNeg, h, apFactorPS] using hh
        _ ≤ (8 : ℝ)^(N+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) N]
    · simp only [r4uNeg, if_neg h, mul_one]
      exact (ih d).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by omega))

theorem r4uP_partial_bound_uniform (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4uNeg ℂ s i).coeff d‖ ≤ (8 : ℝ)^(d+1) := by
  by_cases h : N ≤ d+1
  · exact (r4uP_partial_bound s N d).trans (pow_le_pow_right₀ (by norm_num) h)
  · have hh := r4uProd_coeff (r4uNeg ℂ s) (r4uNeg_stable ℂ s) d N (by omega)
    have hh' := r4uProd_coeff (r4uNeg ℂ s) (r4uNeg_stable ℂ s) d (d+1) (by omega)
    rw [← hh, hh']
    exact r4uP_partial_bound s (d+1) d

theorem r4uP_partial_eval (s : ℕ → Prop) (q : ℂ) (N : ℕ) :
    r4uEval (∏ i ∈ Finset.range N, r4uNeg ℂ s i) q (∏ i ∈ Finset.range N, r4uAfac s q i) := by
  classical
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    unfold r4uEval
    apply (hasSum_ite_eq 0 (1 : ℂ)).congr_fun
    intro d
    by_cases hd : d = 0 <;> simp [PowerSeries.coeff_one, hd]
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := hasSum_coeff_mul_apFactorPS_complex
          (∏ i ∈ Finset.range N, r4uNeg ℂ s i) q
          (∏ i ∈ Finset.range N, r4uAfac s q i) (N+1) 0 0 ih
      simpa [r4uEval, r4uNeg, r4uAfac, h, apFactorPS] using hh
    · simpa [r4uNeg, r4uAfac, h] using ih

theorem r4uP_eval (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < (1/16 : ℝ)) :
    r4uEval (r4uP ℂ s) q (r4uA s q) := by
  let f : ℕ → ℕ → ℂ := fun N d => (∏ i ∈ Finset.range N, r4uNeg ℂ s i).coeff d*q^d
  let g : ℕ → ℂ := fun d => (r4uP ℂ s).coeff d*q^d
  let bound : ℕ → ℝ := fun d => (8 : ℝ)^(d+1)*‖q‖^d
  have hb : Summable bound := summable_pentagonalProduct_bound_of_norm_lt_one_sixteenth hq
  have hab : ∀ d, Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    intro d
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨d, ?_⟩
    intro N hN
    dsimp [f,g,r4uP]
    rw [r4uProd_coeff _ (r4uNeg_stable ℂ s) d N hN]
  have hbound : ∀ᶠ N in atTop, ∀ d, ‖f N d‖ ≤ bound d :=
    Filter.Eventually.of_forall fun N d => by
      dsimp [f,bound]
      rw [norm_mul,norm_pow]
      gcongr
      exact r4uP_partial_bound_uniform s N d
  have ht := tendsto_tsum_of_dominated_convergence hb hab hbound
  have hfinite : ∀ N, (∑' d, f N d) = ∏ i ∈ Finset.range N, r4uAfac s q i :=
    fun N => (r4uP_partial_eval s q N).tsum_eq
  have ha : Tendsto (fun N => ∑' d, f N d) atTop (𝓝 (r4uA s q)) :=
    Filter.Tendsto.congr (fun N => (hfinite N).symm)
      (r4uA_multipliable s q (by linarith : ‖q‖ < 1)).tendsto_prod_tprod_nat
  have heq := tendsto_nhds_unique ht ha
  have hg : Summable g := by
    apply hb.of_norm_bounded
    intro d
    dsimp [g,bound,r4uP]
    rw [r4uProd_coeff _ (r4uNeg_stable ℂ s) d d le_rfl, norm_mul, norm_pow]
    gcongr
    exact r4uP_partial_bound_uniform s d d
  simpa only [r4uEval, ← heq, g] using hg.hasSum

def r4uAP (a m k : ℕ) : Prop := ∃ i : ℕ, k = a+m*i
def r4uTriple (a b m k : ℕ) : Prop := r4uAP a m k ∨ r4uAP b m k ∨ r4uAP m m k

theorem r4uA_ap (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (q : ℂ) :
    r4uA (r4uAP a m) q = RNotes.qPochhammerInfinity (q^a) (q^m) := by
  classical
  let e : ℕ → ℕ := fun i => a-1+m*i
  have he : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have hh : Function.mulSupport (r4uAfac (r4uAP a m) q) ⊆ Set.range e := by
    intro i hi
    have h : r4uAP a m (i+1) := by
      by_contra h
      exact hi (by simp [r4uAfac,h])
    rcases h with ⟨j,hj⟩
    exact ⟨j,by dsimp [e]; omega⟩
  rw [r4uA, ← he.tprod_eq hh, RNotes.qPochhammerInfinity]
  apply tprod_congr
  intro i
  have hidx : e i+1 = a+m*i := by dsimp [e]; omega
  have hmem : r4uAP a m (e i+1) := ⟨i,hidx⟩
  rw [r4uAfac, if_pos hmem, hidx] <;>
    simp [RNotes.qPochhammerFactor,pow_add,pow_mul]

theorem r4uAP_mod (a m k : ℕ) (ha : 0 < a) (hm : a ≤ m) (hk : 0 < k) :
    r4uAP a m k ↔ k % m = a % m := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨i,rfl⟩
    simp [Nat.add_mod]
  · intro h
    have hdiv := Nat.mod_add_div k m
    by_cases ham : a=m
    · subst a
      rw [Nat.mod_self] at h
      have hq : 0 < k/m := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [h,hz,mul_zero,zero_add] at hdiv
        exact (ne_of_gt hk) hdiv.symm
      refine ⟨k/m-1, ?_⟩
      have hh : k/m = (k/m-1)+1 :=
        (Nat.sub_add_cancel (Nat.succ_le_of_lt hq)).symm
      calc
        k = m*(k/m) := by rw [h, zero_add] at hdiv; exact hdiv.symm
        _ = m+m*(k/m-1) := by
          calc
            m*(k/m) = m*((k/m-1)+1) :=
              congrArg (fun x : ℕ => m*x) hh
            _ = _ := by ring
    · have ha' : a < m := by omega
      rw [Nat.mod_eq_of_lt ha'] at h
      rw [h] at hdiv
      exact ⟨k/m, hdiv.symm⟩

theorem r4uTriple_disjoint (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a < m) (hb' : b < m) (hab : a ≠ b) :
    (∀ k, 0 < k → ¬ (r4uAP a m k ∧ (r4uAP b m k ∨ r4uAP m m k))) ∧
    (∀ k, 0 < k → ¬ (r4uAP b m k ∧ r4uAP m m k)) := by
  constructor
  · intro k hk h
    rw [r4uAP_mod a m k ha ha'.le hk, Nat.mod_eq_of_lt ha'] at h
    rcases h with ⟨h, hh | hh⟩
    · rw [r4uAP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb'] at hh
      omega
    · rw [r4uAP_mod m m k (by omega) le_rfl hk, Nat.mod_self] at hh
      omega
  · intro k hk h
    rw [r4uAP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb',
      r4uAP_mod m m k (by omega) le_rfl hk,Nat.mod_self] at h
    omega

theorem r4uA_triple (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=m) (hab : a≠b) (q : ℂ) (hq : ‖q‖ < 1) :
    r4uA (r4uTriple a b m) q = RNotes.ramanujanTheta (-(q^a)) (-(q^b)) := by
  have h := r4uTriple_disjoint a b m ha hb (by omega) (by omega) hab
  unfold r4uTriple
  rw [r4uA_union _ _ q hq h.1, r4uA_union _ _ q hq h.2,
    r4uA_ap a m ha (by omega), r4uA_ap b m hb (by omega), r4uA_ap m m (by omega) (by omega)]
  by_cases hz : q=0
  · subst q
    simp [show a≠0 by omega,show b≠0 by omega,show m≠0 by omega,
      RNotes.qPochhammerInfinity,RNotes.qPochhammerFactor,RNotes.ramanujanTheta_right_zero]
  · have hp : (-(q^a)) * (-(q^b)) = q^m := by rw [neg_mul_neg, ← pow_add, hs]
    have hnorm : ‖(-(q^a)) * (-(q^b))‖<1 := by
      rw [hp,norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [RNotes.ramanujanTheta_eq_thetaProduct _ _
      (neg_ne_zero.mpr (pow_ne_zero a hz)) (neg_ne_zero.mpr (pow_ne_zero b hz)) hnorm,
      RNotes.ramanujanThetaProduct,hp]
    simp only [neg_neg]
    ring

theorem r4uA_congr {s t : ℕ → Prop} (q : ℂ)
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4uA s q = r4uA t q := by
  classical
  apply tprod_congr
  intro i
  have hi : s (i+1) ↔ t (i+1) := h (i+1) (Nat.succ_pos i)
  simp [r4uAfac, hi]

def r4uD (k : ℕ) : Prop := k%5=1 ∨ k%5=4
def r4uN (k : ℕ) : Prop := k%5=2 ∨ k%5=3
def r4uFive (k : ℕ) : Prop := k%5=0
def r4uC (R : Type*) [CommRing R] : PowerSeries R := r4uP R r4uD * r4uG R r4uN

theorem r4uA_all (q : ℂ) : r4uA (fun _ => True) q = RNotes.eulerFunction q := by
  unfold r4uA RNotes.eulerFunction RNotes.qPochhammerInfinity
  apply tprod_congr
  intro i
  simp [r4uAfac,RNotes.qPochhammerFactor,pow_succ,mul_comm]

theorem r4uA_five (q : ℂ) : r4uA r4uFive q = RNotes.eulerFunction (q^5) := by
  calc
    _ = r4uA (r4uAP 5 5) q := by
      apply r4uA_congr
      intro k hk
      rw [r4uAP_mod 5 5 k (by decide) (by decide) hk]
      simp [r4uFive]
    _ = _ := r4uA_ap 5 5 (by decide) (by decide) q

theorem r4uP_five_expand :
    r4uP ℂ r4uFive = PowerSeries.expand 5 (by norm_num) (r4uP ℂ (fun _ => True)) := by
  apply r4uEval_unique _ _ (fun q => RNotes.eulerFunction (q^5))
  · intro q hq
    simpa only [r4uA_five] using r4uP_eval r4uFive q hq
  · intro q hq
    have hq' : ‖q^5‖ < (1/16 : ℝ) := by
      rw [norm_pow]
      have hp : ‖q‖^4 ≤ 1 := by
        exact pow_le_one₀ (norm_nonneg q) (by linarith)
      rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one]
      have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg q)
      linarith
    apply r4uEval_expand
    simpa only [r4uA_all] using r4uP_eval (fun _ => True) (q^5) hq'

/- Bilateral theta coefficients and the two exact five-sections. -/
def r4uE (a b c : ℕ) (k : ℤ) : ℕ :=
  c + a*RNotes.thetaForwardExponent k + b*RNotes.thetaBackwardExponent k

theorem r4uE2 (a b c : ℕ) (k : ℤ) :
    2*(r4uE a b c k : ℤ) = ((a:ℤ)+b)*k*k+((a:ℤ)-b)*k+2*c := by
  simp only [r4uE,Nat.cast_add,Nat.cast_mul,RNotes.thetaForwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  calc
    _ = 2*(c:ℤ) + (a:ℤ)*(2*RNotes.thetaForwardInteger k) +
        (b:ℤ)*(2*RNotes.thetaBackwardInteger k) := by ring
    _ = _ := by rw [RNotes.two_mul_thetaForwardInteger,RNotes.two_mul_thetaBackwardInteger]; ring

theorem r4sign (k : ℤ) :
    (-1:ℂ)^(RNotes.thetaForwardExponent k+RNotes.thetaBackwardExponent k) = (-1:ℂ)^k := by
  rw [← zpow_natCast,Nat.cast_add,RNotes.thetaForwardExponent_cast,RNotes.thetaBackwardExponent_cast]
  have h : RNotes.thetaForwardInteger k+RNotes.thetaBackwardInteger k =
      k+2*RNotes.thetaBackwardInteger k := by
    have := RNotes.thetaForwardInteger_sub_backwardInteger k
    omega
  rw [h,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
  norm_num

def r4uT (a b c : ℕ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun d => ∑' k : ℤ, if r4uE a b c k=d then (-1:ℂ)^k else 0)

theorem r4uT_eval (a b c : ℕ) (ha : 0<a) (hb : 0<b)
    (q : ℂ) (hq : ‖q‖<1) :
    r4uEval (r4uT a b c) q (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
  classical
  have hn : ‖(-(q^a)) * (-(q^b))‖<1 := by
    rw [neg_mul_neg, ← pow_add,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs := RNotes.thetaSummable_of_norm_mul_lt_one _ _ hn
  unfold RNotes.ThetaSummable at hs
  have hh := hs.hasSum.mul_left (q^c)
  have ht : HasSum (fun k : ℤ => (-1:ℂ)^k*q^(r4uE a b c k))
      (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
    refine hh.congr_fun ?_
    intro k
    have hA : -(q^a) = (-1 : ℂ) * q^a := by ring
    have hB : -(q^b) = (-1 : ℂ) * q^b := by ring
    rw [RNotes.ramanujanThetaTerm,r4uE,hA,hB]
    simp only [mul_pow,pow_add,pow_mul]
    rw [← r4sign k,pow_add]
    ring
  refine (ht.tsum_fiberwise (r4uE a b c)).congr_fun ?_
  intro d
  rw [tsum_subtype (r4uE a b c ⁻¹' ({d} : Set ℕ))
    (fun k : ℤ => (-1:ℂ)^k * q^(r4uE a b c k))]
  simp only [r4uT,PowerSeries.coeff_mk,← tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases hk : r4uE a b c k=d
  · have hm : k ∈ r4uE a b c ⁻¹' ({d} : Set ℕ) := by simpa using hk
    rw [if_pos hk, Set.indicator_of_mem hm, hk]
  · have hm : k ∉ r4uE a b c ⁻¹' ({d} : Set ℕ) := by simpa using hk
    rw [if_neg hk, zero_mul, Set.indicator_of_notMem hm]

-- The residue-one section, with the exponent rescaled by five.
def r4uSection (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+1))

theorem r4uSection_sub (p q : PowerSeries ℂ) :
    r4uSection (p-q) = r4uSection p - r4uSection q := by
  ext d
  simp [r4uSection]

theorem r4uSection_mul_expand (p q : PowerSeries ℂ) :
    r4uSection (p * PowerSeries.expand 5 (by norm_num) q) = r4uSection p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by norm_num) p q d 1 (by norm_num)
  rw [r4uSection,PowerSeries.coeff_mk,h,mul_comm (r4uSection p) q,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4uSection,PowerSeries.coeff_mk,mul_comm]

theorem r4uSection_theta (a b c A B C : ℕ) (r : ℤ) (σ : ℂ)
    (hexp : ∀ k : ℤ, r4uE a b c (5*k+r) = 5*r4uE A B C k+1)
    (hres : ∀ (k : ℤ) (n : ℕ), r4uE a b c k = 5*n+1 → ∃ j : ℤ, k=5*j+r)
    (hsgn : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = σ * (-1:ℂ)^k) :
    r4uSection (r4uT a b c) = PowerSeries.C σ * r4uT A B C := by
  classical
  ext n
  simp only [r4uSection,r4uT,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
    ← tsum_mul_left]
  let e : ℤ → ℤ := fun k => 5*k+r
  let f : ℤ → ℂ := fun k => if r4uE a b c k=5*n+1 then (-1:ℂ)^k else 0
  have he : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have hh : r4uE a b c k=5*n+1 := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨j,hj⟩ := hres k n hh
    exact ⟨j,hj.symm⟩
  change (∑' k, f k) = _
  rw [← he.tsum_eq hsup]
  apply tsum_congr
  intro k
  by_cases hh : r4uE A B C k = n
  · simp [f,e,hexp,hsgn,hh]
  · have hn : 5*r4uE A B C k+1 ≠ 5*n+1 := by omega
    simp [f,e,hexp,hsgn,hh,hn]

theorem r4uSection_T1 : r4uSection (r4uT 4 11 0) = -r4uT 19 56 2 := by
  have h : r4uSection (r4uT 4 11 0) =
      PowerSeries.C (-1 : ℂ) * r4uT 19 56 2 := by
    apply r4uSection_theta _ _ _ _ _ _ (-1) (-1)
    · intro k
      have h1 := r4uE2 4 11 0 (5*k+(-1))
      have h2 := r4uE2 19 56 2 k
      norm_num at h1 h2
      have he : (r4uE 4 11 0 (5*k+(-1)) : ℤ)=
          5*(r4uE 19 56 2 k : ℤ)+1 := by
        nlinarith only [h1,h2]
      exact_mod_cast he
    · intro k n hk
      have hh := r4uE2 4 11 0 k
      rw [hk] at hh
      norm_num [Nat.cast_add,Nat.cast_mul] at hh
      refine ⟨9*(k*k)-6*(n:ℤ)-4*k-1, ?_⟩
      nlinarith only [hh]
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa only [map_neg,map_one,neg_mul,one_mul] using h

theorem r4uSection_T2 : r4uSection (r4uT 1 14 1) = r4uT 31 44 0 := by
  have h : r4uSection (r4uT 1 14 1) =
      PowerSeries.C (1 : ℂ) * r4uT 31 44 0 := by
    apply r4uSection_theta _ _ _ _ _ _ 0 1
    · intro k
      have h1 := r4uE2 1 14 1 (5*k+0)
      have h2 := r4uE2 31 44 0 k
      norm_num at h1 h2
      have he : (r4uE 1 14 1 (5*k+0) : ℤ)=
          5*(r4uE 31 44 0 k : ℤ)+1 := by
        simp only [add_zero] at *
        nlinarith only [h1,h2]
      exact_mod_cast he
    · intro k n hk
      have hh := r4uE2 1 14 1 k
      rw [hk] at hh
      norm_num [Nat.cast_add,Nat.cast_mul] at hh
      refine ⟨6*(k*k)-4*(n:ℤ)-5*k, ?_⟩
      nlinarith only [hh]
    · intro k
      rw [add_zero,zpow_mul]
      norm_num
  simpa only [map_one,one_mul] using h

theorem r4uT_shift (a b c : ℕ) :
    r4uT a b c = X^c * r4uT a b 0 := by
  classical
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hd : c≤d
  · rw [if_pos hd]
    simp only [r4uT,PowerSeries.coeff_mk]
    apply tsum_congr
    intro k
    have hh : r4uE a b c k=d ↔ r4uE a b 0 k=d-c := by unfold r4uE; omega
    simp only [hh]
  · rw [if_neg hd]
    simp only [r4uT,PowerSeries.coeff_mk]
    have hh : ∀ k : ℤ, r4uE a b c k ≠ d := by
      intro k
      unfold r4uE
      omega
    simp [hh]

theorem r4uT_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hm : a+b=m) (hab : a≠b) : r4uT a b 0 = r4uP ℂ (r4uTriple a b m) := by
  apply r4uEval_unique _ _ (fun q => RNotes.ramanujanTheta (-(q^a)) (-(q^b)))
  · intro q hq
    simpa using r4uT_eval a b 0 ha hb q (by linarith : ‖q‖<1)
  · intro q hq
    simpa only [r4uA_triple a b m ha hb hm hab q (by linarith : ‖q‖<1)] using
      r4uP_eval (r4uTriple a b m) q hq

theorem r4uA_D (q : ℂ) (hq : ‖q‖<1) :
    r4uA r4uD q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-q) (-(q^4)) := by
  rw [← r4uA_five, ← r4uA_union r4uD r4uFive q hq (by intro k hk; simp [r4uD,r4uFive]; omega)]
  have h : r4uA (fun k => r4uD k ∨ r4uFive k) q = r4uA (r4uTriple 1 4 5) q := by
    apply r4uA_congr
    intro k hk
    unfold r4uTriple r4uD r4uFive
    rw [r4uAP_mod 1 5 k (by decide) (by decide) hk,
      r4uAP_mod 4 5 k (by decide) (by decide) hk,
      r4uAP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4uA_triple 1 4 5 (by decide) (by decide) (by decide) (by decide) q hq,pow_one]

theorem r4uA_N (q : ℂ) (hq : ‖q‖<1) :
    r4uA r4uN q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
  rw [← r4uA_five, ← r4uA_union r4uN r4uFive q hq (by intro k hk; simp [r4uN,r4uFive]; omega)]
  have h : r4uA (fun k => r4uN k ∨ r4uFive k) q = r4uA (r4uTriple 2 3 5) q := by
    apply r4uA_congr
    intro k hk
    unfold r4uTriple r4uN r4uFive
    rw [r4uAP_mod 2 5 k (by decide) (by decide) hk,
      r4uAP_mod 3 5 k (by decide) (by decide) hk,
      r4uAP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4uA_triple 2 3 5 (by decide) (by decide) (by decide) (by decide) q hq]

theorem r4uQuintuple :
    (r4uT 4 11 0 - r4uT 1 14 1)*r4uP ℂ r4uN =
      r4uP ℂ r4uD * r4uP ℂ r4uFive := by
  apply r4uEval_unique _ _ (fun q => r4uA r4uD q * RNotes.eulerFunction (q^5))
  · intro q hq
    have hq' : ‖q‖<1 := by linarith
    have h := r4uEval_mul (r4uEval_sub (r4uT_eval 4 11 0 (by decide) (by decide) q hq')
      (r4uT_eval 1 14 1 (by decide) (by decide) q hq')) (r4uP_eval r4uN q hq)
    have heq := RNotes.PartI.Chapter01.Entry_1_3_1_Products.NQ_eq q hq'
    rw [RNotes.PartI.Chapter01.Entry_1_3_1_Products.U_eq_theta_ratio q hq'] at heq
    have hne23 : RNotes.ramanujanTheta (-(q^2)) (-(q^3)) ≠ 0 :=
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.theta_residue_ne_zero q hq'
        2 3 (by decide) (by decide) (by decide)
    have he : RNotes.PartI.Chapter01.Entry_1_2_2.NQ 1 q *
        RNotes.ramanujanTheta (-(q^2)) (-(q^3)) =
        RNotes.ramanujanTheta (-q) (-(q^4)) * RNotes.eulerFunction (q^5) := by
      rw [heq]
      field_simp [hne23] <;> ring
    simp only [RNotes.PartI.Chapter01.Entry_1_2_2.NQ,one_pow,one_mul] at he
    rw [← r4uA_D q hq', ← r4uA_N q hq'] at he
    have hq5 := RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one q hq' 5 (by decide)
    have hne : RNotes.eulerFunction (q^5) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq5 hq5
    have hh : (RNotes.ramanujanTheta (-(q^4)) (-(q^11)) -
        q*RNotes.ramanujanTheta (-q) (-(q^14))) * r4uA r4uN q =
        r4uA r4uD q * RNotes.eulerFunction (q^5) := by
      apply mul_right_cancel₀ hne
      linear_combination he
    simpa only [pow_zero,pow_one,one_mul,hh] using h
  · intro q hq
    simpa only [r4uA_five] using r4uEval_mul (r4uP_eval r4uD q hq) (r4uP_eval r4uFive q hq)

theorem r4uC_times_five :
    r4uC ℂ * r4uP ℂ r4uFive = r4uT 4 11 0 - r4uT 1 14 1 := by
  have h := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ r4uN) r4uQuintuple
  change (_ * r4uP ℂ r4uN)*r4uG ℂ r4uN = (_ * _)*r4uG ℂ r4uN at h
  rw [mul_assoc,r4uPG,mul_one] at h
  rw [h,r4uC]
  ring

theorem r4uC_section :
    r4uSection (r4uC ℂ) = -(X^2 * r4uG ℂ (fun k => ¬ r4uTriple 19 56 75 k)) -
      r4uG ℂ (fun k => ¬ r4uTriple 31 44 75 k) := by
  have h := congrArg r4uSection r4uC_times_five
  change r4uSection (r4uC ℂ * r4uP ℂ r4uFive) = r4uSection (_-_) at h
  rw [r4uP_five_expand,r4uSection_mul_expand,r4uSection_sub,r4uSection_T1,r4uSection_T2,
    r4uT_shift 19 56 2,r4uT_triple 19 56 75 (by decide) (by decide) (by decide) (by decide),
    r4uT_triple 31 44 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ (fun _ => True)) h
  change (_ * _)*r4uG ℂ (fun _ => True) = (_-_)*r4uG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4uPG,mul_one,sub_mul,neg_mul,mul_assoc,
    r4uP_G_complement,r4uP_G_complement] at hh
  exact hh

/-! ## Five-sections at all residues -/

def r4uSectionR (R : ℕ) (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+R))

theorem r4uSectionR_add (R : ℕ) (p q : PowerSeries ℂ) :
    r4uSectionR R (p+q) = r4uSectionR R p + r4uSectionR R q := by
  ext d
  simp [r4uSectionR]

theorem r4uSectionR_sub (R : ℕ) (p q : PowerSeries ℂ) :
    r4uSectionR R (p-q) = r4uSectionR R p - r4uSectionR R q := by
  ext d
  simp [r4uSectionR]

theorem r4uSectionR_mul_expand (R : ℕ) (hR : R < 5) (p q : PowerSeries ℂ) :
    r4uSectionR R (p * PowerSeries.expand 5 (by decide) q) = r4uSectionR R p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by decide) p q d R hR
  rw [r4uSectionR, PowerSeries.coeff_mk, h, mul_comm (r4uSectionR R p) q,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4uSectionR, PowerSeries.coeff_mk, mul_comm]

theorem r4uSectionR_theta (R : ℕ) (a b c A B C : ℕ) (r : ℤ) (σ : ℂ)
    (hexp : ∀ k : ℤ, r4uE a b c (5*k+r) = 5*r4uE A B C k+R)
    (hres : ∀ (k : ℤ) (n : ℕ), r4uE a b c k = 5*n+R → ∃ j : ℤ, k=5*j+r)
    (hsgn : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = σ * (-1:ℂ)^k) :
    r4uSectionR R (r4uT a b c) = PowerSeries.C σ * r4uT A B C := by
  classical
  ext n
  simp only [r4uSectionR,r4uT,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
    ← tsum_mul_left]
  let e : ℤ → ℤ := fun k => 5*k+r
  let f : ℤ → ℂ := fun k => if r4uE a b c k=5*n+R then (-1:ℂ)^k else 0
  have he : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have hh : r4uE a b c k=5*n+R := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨j,hj⟩ := hres k n hh
    exact ⟨j,hj.symm⟩
  change (∑' k, f k) = _
  rw [← he.tsum_eq hsup]
  apply tsum_congr
  intro k
  by_cases hh : r4uE A B C k = n
  · simp [f,e,hexp,hsgn,hh]
  · have hn : 5*r4uE A B C k+R ≠ 5*n+R := by omega
    simp [f,e,hexp,hsgn,hh,hn]

theorem r4uSectionR_T1_0 :
    r4uSectionR 0 (r4uT 4 11 0) = r4uT 34 41 0 := by
  have h : r4uSectionR 0 (r4uT 4 11 0) = PowerSeries.C (1:ℂ) * r4uT 34 41 0 := by
    apply r4uSectionR_theta 0 4 11 0 34 41 0 0 1
    · intro k
      have h1 := r4uE2 4 11 0 (5*k+0)
      have h2 := r4uE2 34 41 0 k
      norm_num at h1 h2
      have hh : (r4uE 4 11 0 (5*k+0):ℤ)=5*(r4uE 34 41 0 k:ℤ)+0 := by
        ring_nf at h1 h2 ⊢
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 4 11 0 k
      have h2 : (r4uE 4 11 0 k:ℤ)=5*(n:ℤ)+0 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 7*k = 10*(n:ℤ) := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 7*k = 10*(n:ℤ) := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 0 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [add_zero,zpow_mul]
      norm_num
  simpa using h

theorem r4uSectionR_T2_0 :
    r4uSectionR 0 (r4uT 1 14 1) = -r4uT 16 59 3 := by
  have h : r4uSectionR 0 (r4uT 1 14 1) = PowerSeries.C (-1:ℂ) * r4uT 16 59 3 := by
    apply r4uSectionR_theta 0 1 14 1 16 59 3 (-1) (-1)
    · intro k
      have h1 := r4uE2 1 14 1 (5*k+(-1))
      have h2 := r4uE2 16 59 3 k
      norm_num at h1 h2
      have hh : (r4uE 1 14 1 (5*k+(-1)):ℤ)=5*(r4uE 16 59 3 k:ℤ)+0 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 1 14 1 k
      have h2 : (r4uE 1 14 1 k:ℤ)=5*(n:ℤ)+0 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 13*k + 2 = 10*(n:ℤ) := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 13*k + 2 = 10*(n:ℤ) := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 4 := by omega
      refine ⟨(k+1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uC_sectionR0 :
    r4uSectionR 0 (r4uC ℂ) = r4uG ℂ (fun k => ¬ r4uTriple 34 41 75 k) +
      X^3 * r4uG ℂ (fun k => ¬ r4uTriple 16 59 75 k) := by
  have h := congrArg (r4uSectionR 0) r4uC_times_five
  change r4uSectionR 0 (r4uC ℂ * r4uP ℂ r4uFive) = r4uSectionR 0 (_-_) at h
  rw [r4uP_five_expand,r4uSectionR_mul_expand 0 (by norm_num),r4uSectionR_sub,
    r4uSectionR_T1_0,r4uSectionR_T2_0,
    r4uT_triple 34 41 75 (by decide) (by decide) (by decide) (by decide),
    r4uT_shift 16 59 3,r4uT_triple 16 59 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ (fun _ => True)) h
  change (_ * _)*r4uG ℂ (fun _ => True) = (_-_)*r4uG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4uPG,mul_one,sub_mul] at hh
  rw [show (-(X^3 * r4uP ℂ (r4uTriple 16 59 75))) * r4uG ℂ (fun _ => True) =
      -(X^3 * (r4uP ℂ (r4uTriple 16 59 75) * r4uG ℂ (fun _ => True))) by ring] at hh
  rw [r4uP_G_complement, r4uP_G_complement] at hh
  simpa using hh

theorem r4uSectionR_T1_2 :
    r4uSectionR 2 (r4uT 4 11 0) = r4uT 4 71 7 := by
  have h : r4uSectionR 2 (r4uT 4 11 0) = PowerSeries.C (1:ℂ) * r4uT 4 71 7 := by
    apply r4uSectionR_theta 2 4 11 0 4 71 7 (-2) 1
    · intro k
      have h1 := r4uE2 4 11 0 (5*k+(-2))
      have h2 := r4uE2 4 71 7 k
      norm_num at h1 h2
      have hh : (r4uE 4 11 0 (5*k+(-2)):ℤ)=5*(r4uE 4 71 7 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 4 11 0 k
      have h2 : (r4uE 4 11 0 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 7*k = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 7*k = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 3 := by omega
      refine ⟨(k+2)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uSectionR_T2_2 :
    r4uSectionR 2 (r4uT 1 14 1) = -r4uT 46 29 0 := by
  have h : r4uSectionR 2 (r4uT 1 14 1) = PowerSeries.C (-1:ℂ) * r4uT 46 29 0 := by
    apply r4uSectionR_theta 2 1 14 1 46 29 0 1 (-1)
    · intro k
      have h1 := r4uE2 1 14 1 (5*k+1)
      have h2 := r4uE2 46 29 0 k
      norm_num at h1 h2
      have hh : (r4uE 1 14 1 (5*k+1):ℤ)=5*(r4uE 46 29 0 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 1 14 1 k
      have h2 : (r4uE 1 14 1 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 13*k + 2 = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 13*k + 2 = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uC_sectionR2 :
    r4uSectionR 2 (r4uC ℂ) = X^7 * r4uG ℂ (fun k => ¬ r4uTriple 4 71 75 k) +
      r4uG ℂ (fun k => ¬ r4uTriple 46 29 75 k) := by
  have h := congrArg (r4uSectionR 2) r4uC_times_five
  change r4uSectionR 2 (r4uC ℂ * r4uP ℂ r4uFive) = r4uSectionR 2 (_-_) at h
  rw [r4uP_five_expand,r4uSectionR_mul_expand 2 (by norm_num),r4uSectionR_sub,
    r4uSectionR_T1_2,r4uSectionR_T2_2,
    r4uT_shift 4 71 7,r4uT_triple 4 71 75 (by decide) (by decide) (by decide) (by decide),
    r4uT_triple 46 29 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ (fun _ => True)) h
  change (_ * _)*r4uG ℂ (fun _ => True) = (_-_) * r4uG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4uPG,mul_one,sub_mul] at hh
  rw [mul_assoc] at hh
  rw [show (-(r4uP ℂ (r4uTriple 46 29 75))) * r4uG ℂ (fun _ => True) =
      -(r4uP ℂ (r4uTriple 46 29 75) * r4uG ℂ (fun _ => True)) by ring] at hh
  rw [r4uP_G_complement, r4uP_G_complement] at hh
  simpa using hh

theorem r4uSectionR_T1_3 :
    r4uSectionR 3 (r4uT 4 11 0) = r4uT 64 11 4 := by
  have h : r4uSectionR 3 (r4uT 4 11 0) = PowerSeries.C (1:ℂ) * r4uT 64 11 4 := by
    apply r4uSectionR_theta 3 4 11 0 64 11 4 2 1
    · intro k
      have h1 := r4uE2 4 11 0 (5*k+2)
      have h2 := r4uE2 64 11 4 k
      norm_num at h1 h2
      have hh : (r4uE 4 11 0 (5*k+2):ℤ)=5*(r4uE 64 11 4 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 4 11 0 k
      have h2 : (r4uE 4 11 0 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 7*k = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 7*k = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 2 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uSectionR_T2_3 :
    r4uSectionR 3 (r4uT 1 14 1) = r4uT 61 14 3 := by
  have h : r4uSectionR 3 (r4uT 1 14 1) = PowerSeries.C (1:ℂ) * r4uT 61 14 3 := by
    apply r4uSectionR_theta 3 1 14 1 61 14 3 2 1
    · intro k
      have h1 := r4uE2 1 14 1 (5*k+2)
      have h2 := r4uE2 61 14 3 k
      norm_num at h1 h2
      have hh : (r4uE 1 14 1 (5*k+2):ℤ)=5*(r4uE 61 14 3 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 1 14 1 k
      have h2 : (r4uE 1 14 1 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 13*k + 2 = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 13*k + 2 = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 2 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uC_sectionR3 :
    r4uSectionR 3 (r4uC ℂ) = X^4 * r4uG ℂ (fun k => ¬ r4uTriple 64 11 75 k) -
      X^3 * r4uG ℂ (fun k => ¬ r4uTriple 61 14 75 k) := by
  have h := congrArg (r4uSectionR 3) r4uC_times_five
  change r4uSectionR 3 (r4uC ℂ * r4uP ℂ r4uFive) = r4uSectionR 3 (_-_) at h
  rw [r4uP_five_expand,r4uSectionR_mul_expand 3 (by norm_num),r4uSectionR_sub,
    r4uSectionR_T1_3,r4uSectionR_T2_3,
    r4uT_shift 64 11 4,r4uT_triple 64 11 75 (by decide) (by decide) (by decide) (by decide),
    r4uT_shift 61 14 3,r4uT_triple 61 14 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ (fun _ => True)) h
  change (_ * _)*r4uG ℂ (fun _ => True) = (_-_) * r4uG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4uPG,mul_one,sub_mul] at hh
  rw [mul_assoc, mul_assoc] at hh
  rw [r4uP_G_complement, r4uP_G_complement] at hh
  simpa using hh

theorem r4uSectionR_T1_4 :
    r4uSectionR 4 (r4uT 4 11 0) = -r4uT 49 26 0 := by
  have h : r4uSectionR 4 (r4uT 4 11 0) = PowerSeries.C (-1:ℂ) * r4uT 49 26 0 := by
    apply r4uSectionR_theta 4 4 11 0 49 26 0 1 (-1)
    · intro k
      have h1 := r4uE2 4 11 0 (5*k+1)
      have h2 := r4uE2 49 26 0 k
      norm_num at h1 h2
      have hh : (r4uE 4 11 0 (5*k+1):ℤ)=5*(r4uE 49 26 0 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 4 11 0 k
      have h2 : (r4uE 4 11 0 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 7*k = 10*(n:ℤ) + 8 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 7*k = 10*(n:ℤ) + 8 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uSectionR_T2_4 :
    r4uSectionR 4 (r4uT 1 14 1) = r4uT 1 74 8 := by
  have h : r4uSectionR 4 (r4uT 1 14 1) = PowerSeries.C (1:ℂ) * r4uT 1 74 8 := by
    apply r4uSectionR_theta 4 1 14 1 1 74 8 (-2) 1
    · intro k
      have h1 := r4uE2 1 14 1 (5*k+(-2))
      have h2 := r4uE2 1 74 8 k
      norm_num at h1 h2
      have hh : (r4uE 1 14 1 (5*k+(-2)):ℤ)=5*(r4uE 1 74 8 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 1 14 1 k
      have h2 : (r4uE 1 14 1 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 13*k + 2 = 10*(n:ℤ) + 8 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 13*k + 2 = 10*(n:ℤ) + 8 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 3 := by omega
      refine ⟨(k+2)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

theorem r4uC_sectionR4 :
    r4uSectionR 4 (r4uC ℂ) = -r4uG ℂ (fun k => ¬ r4uTriple 49 26 75 k) -
      X^8 * r4uG ℂ (fun k => ¬ r4uTriple 1 74 75 k) := by
  have h := congrArg (r4uSectionR 4) r4uC_times_five
  change r4uSectionR 4 (r4uC ℂ * r4uP ℂ r4uFive) = r4uSectionR 4 (_-_) at h
  rw [r4uP_five_expand,r4uSectionR_mul_expand 4 (by norm_num),r4uSectionR_sub,
    r4uSectionR_T1_4,r4uSectionR_T2_4,
    r4uT_triple 49 26 75 (by decide) (by decide) (by decide) (by decide),
    r4uT_shift 1 74 8,r4uT_triple 1 74 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4uG ℂ (fun _ => True)) h
  change (_ * _)*r4uG ℂ (fun _ => True) = (_-_) * r4uG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4uPG,mul_one,sub_mul] at hh
  rw [show (-(r4uP ℂ (r4uTriple 49 26 75))) * r4uG ℂ (fun _ => True) =
      -(r4uP ℂ (r4uTriple 49 26 75) * r4uG ℂ (fun _ => True)) by ring] at hh
  rw [show (X^8 * r4uP ℂ (r4uTriple 1 74 75)) * r4uG ℂ (fun _ => True) =
      X^8 * (r4uP ℂ (r4uTriple 1 74 75) * r4uG ℂ (fun _ => True)) by ring] at hh
  rw [r4uP_G_complement, r4uP_G_complement] at hh
  simpa using hh

/- Exact connection to the platform polynomial: no convergence assumptions. -/
theorem r4uGeom_poly_low (N i : ℕ) :
    r4uLow N
      ((↑(∑ j ∈ Finset.range (N+1), (Polynomial.X : Polynomial ℤ)^((i+1)*j)) : PowerSeries ℤ))
      (PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)) := by
  intro d hd
  rw [Polynomial.coeff_coe,Polynomial.finsetSum_coeff,PowerSeries.coeff_expand,PowerSeries.coeff_mk]
  simp only [Pi.one_apply,Polynomial.coeff_X_pow]
  by_cases h : (i+1)∣d
  · obtain ⟨j,hj⟩ := h
    have hjle : j≤N := by
      have hh : j≤(i+1)*j := by
        calc
          j = 1 * j := (Nat.one_mul j).symm
          _ ≤ (i+1)*j := Nat.mul_le_mul_right j (Nat.succ_le_succ (Nat.zero_le i))
      rw [← hj] at hh
      exact hh.trans hd
    have hdiv : (i+1) ∣ d := ⟨j,hj⟩
    rw [if_pos hdiv,Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      have hn : (i+1)*k≠d := by
        intro he
        apply hkj
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (he.trans hj)
      simp [hn,Ne.symm hn]
    · intro hnj
      exact False.elim (hnj (Finset.mem_range.mpr (by omega)))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : (i+1)*j≠d := fun he => h ⟨j,he.symm⟩
    simp [hn,Ne.symm hn]

def r4uPlatformFac (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else if k%5=1 ∨ k%5=4 then 1-Polynomial.X^k
    else ∑ j ∈ Finset.range (N+1), Polynomial.X^(k*j)

theorem r4uPlatform_low (N i : ℕ) :
    r4uLow N (↑(r4uPlatformFac N (i+1)) : PowerSeries ℤ)
      (r4uNeg ℤ r4uD i * r4uGeom ℤ r4uN i) := by
  classical
  have h : (i+1)%5<5 := Nat.mod_lt _ (by decide)
  interval_cases hres : (i+1)%5 <;>
    first
    | simpa [r4uPlatformFac,r4uNeg,r4uGeom,r4uN,r4uD,hres] using r4uGeom_poly_low N i
    | simp [r4uPlatformFac,r4uNeg,r4uGeom,r4uN,r4uD,hres,r4uLow,Polynomial.coeff_coe,
        Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_pow,
        PowerSeries.coeff_one,PowerSeries.coeff_X_pow]

theorem r4uU_coeff (N : ℕ) : ch04U N = (r4uC ℤ).coeff N := by
  classical
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩; omega
  have hpoly : ch04ProductTrunc true N = ∏ i ∈ Finset.range N, r4uPlatformFac N (i+1) := by
    unfold ch04ProductTrunc
    rw [hset,Finset.prod_image (by
      intro a ha b hb h
      change a+1 = b+1 at h
      omega)]
    rfl
  rw [ch04U,hpoly,r4uC,r4uP,r4uG,← r4uProd_mul _ _ (r4uNeg_stable ℤ r4uD) (r4uGeom_stable ℤ r4uN)]
  simp only [r4uProd,PowerSeries.coeff_mk]
  have hh := r4uLow_prod N (Finset.range N)
    (fun i => (↑(r4uPlatformFac N (i+1)) : PowerSeries ℤ))
    (fun i => r4uNeg ℤ r4uD i*r4uGeom ℤ r4uN i)
    (fun i _ => r4uPlatform_low N i) N le_rfl
  have hco : (↑(∏ i ∈ Finset.range N, r4uPlatformFac N (i+1)) : PowerSeries ℤ) =
      ∏ i ∈ Finset.range N, (↑(r4uPlatformFac N (i+1)) : PowerSeries ℤ) := by
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
      (map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
        (fun i => r4uPlatformFac N (i+1)) (Finset.range N))
  rw [← hco, Polynomial.coeff_coe] at hh
  exact hh


end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.Pending.JTPFormalPSPentagonal
theorem RamanujanLostNotebook.PartI.corollary_4_2_2_f (n : ℕ) :
    ch04U (5 * n + 1) < 0 := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4uC ℤ) = r4uC ℂ := by
    simp only [r4uC, map_mul, r4uP_map, r4uG_map]
  let s : ℕ → Prop := fun k => ¬ r4uTriple 19 56 75 k
  let t : ℕ → Prop := fun k => ¬ r4uTriple 31 44 75 k
  have ht : t 1 := by
    unfold t r4uTriple r4uAP
    rintro (⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩) <;> omega
  have hpos := r4uG_pos t ht n
  have hnonneg : 0 ≤ (PowerSeries.X ^ 2 * r4uG ℤ s).coeff n := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact r4uG_nonneg s _
    · exact le_rfl
  have hsec : r4uSection (r4uC ℂ) =
      PowerSeries.map f (-(PowerSeries.X ^ 2 * r4uG ℤ s) - r4uG ℤ t) := by
    rw [map_sub, map_neg, map_mul, map_pow, PowerSeries.map_X, r4uG_map, r4uG_map]
    exact r4uC_section
  have hcoeff := congrArg (fun P : PowerSeries ℂ => P.coeff n) hsec
  rw [r4uSection, PowerSeries.coeff_mk, ← hmap, PowerSeries.coeff_map,
    PowerSeries.coeff_map] at hcoeff
  change ((r4uC ℤ).coeff (5 * n + 1) : ℂ) =
    (((-(PowerSeries.X ^ 2 * r4uG ℤ s) - r4uG ℤ t).coeff n : ℤ) : ℂ) at hcoeff
  have he : (r4uC ℤ).coeff (5 * n + 1) =
      (-(PowerSeries.X ^ 2 * r4uG ℤ s) - r4uG ℤ t).coeff n := by
    exact_mod_cast hcoeff
  rw [map_sub, map_neg] at he
  rw [r4uU_coeff, he]
  omega
end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_4_a`

Title: Five-section u coefficients, residue 0.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.20).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

set_option maxHeartbeats 1000000

/-- The exponent of the residue-0 theta series, first summand. -/
lemma r4uE_34_41 (n : ℤ) : (r4uE 34 41 0 n : ℤ) = (75*n^2 - 7*n) / 2 := by
  have h := r4uE2 34 41 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-0 theta series, second summand. -/
lemma r4uE_16_59 (n : ℤ) : (r4uE 16 59 0 n : ℤ) = (75*n^2 - 43*n) / 2 := by
  have h := r4uE2 16 59 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_34_41 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-7) 0 q n = RNotes.ramanujanThetaTerm (-(q^34)) (-(q^41)) n := by
  have hA : -(q^34) = (-1 : ℂ) * q^34 := by ring
  have hB : -(q^41) = (-1 : ℂ) * q^41 := by ring
  have hexp : ((75*n^2 + (-7)*n + 0) / 2).toNat =
      34 * RNotes.thetaForwardExponent n + 41 * RNotes.thetaBackwardExponent n := by
    rw [show 34 * RNotes.thetaForwardExponent n + 41 * RNotes.thetaBackwardExponent n =
        r4uE 34 41 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-7)*n + 0) / 2 := by
      rw [show 75*n^2 + (-7)*n + 0 = 75*n^2 - 7*n by ring, ← r4uE_34_41 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-7)*n + 0 = 75*n^2 - 7*n by ring]
    exact (r4uE_34_41 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4sign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_16_59 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-43) 0 q n = RNotes.ramanujanThetaTerm (-(q^16)) (-(q^59)) n := by
  have hA : -(q^16) = (-1 : ℂ) * q^16 := by ring
  have hB : -(q^59) = (-1 : ℂ) * q^59 := by ring
  have hexp : ((75*n^2 + (-43)*n + 0) / 2).toNat =
      16 * RNotes.thetaForwardExponent n + 59 * RNotes.thetaBackwardExponent n := by
    rw [show 16 * RNotes.thetaForwardExponent n + 59 * RNotes.thetaBackwardExponent n =
        r4uE 16 59 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-43)*n + 0) / 2 := by
      rw [show 75*n^2 + (-43)*n + 0 = 75*n^2 - 43*n by ring, ← r4uE_16_59 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-43)*n + 0 = 75*n^2 - 43*n by ring]
    exact (r4uE_16_59 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4sign n, pow_add]
  ring

private theorem r4uP_all_eq_eulerPS :
    r4uP ℂ (fun _ => True) = qPochInfPS ℂ := by
  apply r4uEval_unique _ _ (fun q => RNotes.eulerFunction q)
  · intro q hq
    simpa only [r4uA_all] using r4uP_eval (fun _ => True) q hq
  · intro q hq
    have h :=
      RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_qPochInfPS q
        (by linarith : ‖q‖ < 1)
    rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
    simpa only [r4uEval, RNotes.eulerFunction] using h

private theorem r4uG_all_eq_partition :
    r4uG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4uG ℂ (fun _ => True) = 1 := by
    simpa only [r4uP_all_eq_eulerPS] using r4uPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4uG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

private theorem r4uPartition_eval (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (partitionGenFun ℂ) q (1 / eulerF q) := by
  have h :=
    RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_partitionGenFun q hq
  rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
  simpa only [r4uEval, eulerF, qPochInf, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor] using h

private theorem r4uG_all_eval (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (r4uG ℂ (fun _ => True)) q (1 / eulerF q) := by
  rw [r4uG_all_eq_partition]
  exact r4uPartition_eval q hq

private theorem r4uEval_add {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4uEval p q z) (hr : r4uEval r q w) : r4uEval (p+r) q (z+w) := by
  unfold r4uEval at hp hr ⊢
  refine (hp.add hr).congr_fun ?_
  intro n
  simp [add_mul]

private theorem r4uHasSum_X_mul (P : PowerSeries ℂ) (q p : ℂ)
    (hP : HasSum (fun n : ℕ => P.coeff n * q ^ n) p) :
    HasSum (fun n : ℕ => (PowerSeries.X * P).coeff n * q ^ n) (q * p) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul,
    zero_mul, sub_zero]
  have hfun : (fun n : ℕ => (PowerSeries.X * P).coeff (n + 1) * q ^ (n + 1)) =
      fun n => q * (P.coeff n * q ^ n) := by
    funext n; rw [PowerSeries.coeff_succ_X_mul, pow_succ]; ring
  rw [hfun]
  exact hP.mul_left q

private theorem r4uEval_X_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X * p) q (q * w) := by
  unfold r4uEval at h ⊢
  exact r4uHasSum_X_mul p q w h

private theorem r4uEval_X3_mul {p : PowerSeries ℂ} {q w : ℂ}
    (h : r4uEval p q w) : r4uEval (PowerSeries.X^3 * p) q (q^3 * w) := by
  have h1 := r4uEval_X_mul h
  have h2 := r4uEval_X_mul h1
  have h3 := r4uEval_X_mul h2
  rw [show PowerSeries.X^3 * p = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * p)) by ring]
  rw [show q * (q * (q * w)) = q^3 * w by ring] at h3
  exact h3

private theorem r4uG_complement_eval_34_41 (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (r4uG ℂ (fun k => ¬ r4uTriple 34 41 75 k)) q
      (RNotes.ramanujanTheta (-(q^34)) (-(q^41)) / eulerF q) := by
  have h := r4uP_G_complement ℂ (r4uTriple 34 41 75)
  rw [← r4uT_triple 34 41 75 (by decide) (by decide) (by decide) (by decide)] at h
  rw [← h]
  have ht := r4uT_eval 34 41 0 (by decide) (by decide) q hq
  rw [pow_zero, one_mul] at ht
  have hprod := r4uEval_mul ht (r4uG_all_eval q hq)
  simpa only [div_eq_mul_inv, one_mul] using hprod

private theorem r4uG_complement_eval_16_59 (q : ℂ) (hq : ‖q‖ < 1) :
    r4uEval (r4uG ℂ (fun k => ¬ r4uTriple 16 59 75 k)) q
      (RNotes.ramanujanTheta (-(q^16)) (-(q^59)) / eulerF q) := by
  have h := r4uP_G_complement ℂ (r4uTriple 16 59 75)
  rw [← r4uT_triple 16 59 75 (by decide) (by decide) (by decide) (by decide)] at h
  rw [← h]
  have ht := r4uT_eval 16 59 0 (by decide) (by decide) q hq
  rw [pow_zero, one_mul] at ht
  have hprod := r4uEval_mul ht (r4uG_all_eval q hq)
  simpa only [div_eq_mul_inv, one_mul] using hprod

private theorem r4uSectionR0_coeff (n : ℕ) :
    (r4uSectionR 0 (r4uC ℂ)).coeff n = (ch04U (5*n+0) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4uC ℤ) = r4uC ℂ := by
    simp only [r4uC, map_mul, r4uP_map, r4uG_map]
  simp only [r4uSectionR, PowerSeries.coeff_mk]
  rw [← hmap, PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4uU_coeff (5*n+0)).symm

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
set_option maxHeartbeats 1000000
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-7) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-43) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 0) : ℂ) * q ^ n)
      ((q ^ 0 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-7) 0 q n) + q ^ 3 * (∑' n : ℤ, ch04AlternatingTerm 75 (-43) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq34 : ‖(-(q^34)) * (-(q^41))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq16 : ‖(-(q^16)) * (-(q^59))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs34 : Summable (ch04AlternatingTerm 75 (-7) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^34)) (-(q^41)) hq34).congr
      (fun n => (ch04AlternatingTerm_34_41 q n).symm)
  have hs16 : Summable (ch04AlternatingTerm 75 (-43) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^16)) (-(q^59)) hq16).congr
      (fun n => (ch04AlternatingTerm_16_59 q n).symm)
  have htheta34 : (∑' n : ℤ, ch04AlternatingTerm 75 (-7) 0 q n) =
      RNotes.ramanujanTheta (-(q^34)) (-(q^41)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-7) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^34)) (-(q^41)) n from
      tsum_congr (fun n => ch04AlternatingTerm_34_41 q n)]
    rfl
  have htheta16 : (∑' n : ℤ, ch04AlternatingTerm 75 (-43) 0 q n) =
      RNotes.ramanujanTheta (-(q^16)) (-(q^59)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-43) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^16)) (-(q^59)) n from
      tsum_congr (fun n => ch04AlternatingTerm_16_59 q n)]
    rfl
  have hG34 := r4uG_complement_eval_34_41 q hq
  have hG16 := r4uG_complement_eval_16_59 q hq
  have hX3 := r4uEval_X3_mul hG16
  have hsum := r4uEval_add hG34 hX3
  rw [← r4uC_sectionR0] at hsum
  have hsum' : HasSum (fun n : ℕ => (ch04U (5*n+0) : ℂ) * q^n)
      (RNotes.ramanujanTheta (-(q^34)) (-(q^41)) / eulerF q +
        q^3 * (RNotes.ramanujanTheta (-(q^16)) (-(q^59)) / eulerF q)) := by
    refine hsum.congr_fun ?_
    intro n
    rw [r4uSectionR0_coeff n]
  refine ⟨heuler, hs34, hs16, ?_⟩
  rw [htheta34, htheta16]
  have hval : RNotes.ramanujanTheta (-(q^34)) (-(q^41)) / eulerF q +
        q^3 * (RNotes.ramanujanTheta (-(q^16)) (-(q^59)) / eulerF q) =
      (q^0 * (RNotes.ramanujanTheta (-(q^34)) (-(q^41)) +
        q^3 * RNotes.ramanujanTheta (-(q^16)) (-(q^59))) / eulerF q) := by
    rw [pow_zero, one_mul, ← mul_div_assoc, ← add_div]
  rw [← hval]
  exact hsum'
