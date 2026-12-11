-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T21:50:27.399486+00:00
-- url     : https://prove2.me/submissions/26c07616-fd83-43c5-be76-442269016f9f

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19

section

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_h`

Title: Sign of v coefficients in residue 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.18).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

def r4hLow {R : Type*} [CommSemiring R] (d : ℕ)
    (f g : PowerSeries R) : Prop :=
  ∀ j ≤ d, f.coeff j = g.coeff j

theorem r4hLow_mul {R : Type*} [CommSemiring R] {d : ℕ}
    {f g u v : PowerSeries R} (h : r4hLow d f g) (h' : r4hLow d u v) :
    r4hLow d (f*u) (g*v) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

theorem r4hLow_prod {R : Type*} [CommSemiring R] (d : ℕ)
    (s : Finset ℕ) (f g : ℕ → PowerSeries R)
    (h : ∀ i ∈ s, r4hLow d (f i) (g i)) :
    r4hLow d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r4hLow]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact r4hLow_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def r4hStable {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ i, r4hLow i (f i) 1

def r4hProd {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun d => (∏ i ∈ Finset.range d, f i).coeff d)

theorem r4hProd_coeff {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4hStable f) (d N : ℕ) (hN : d ≤ N) :
    (r4hProd f).coeff d = (∏ i ∈ Finset.range N, f i).coeff d := by
  simp only [r4hProd, PowerSeries.coeff_mk]
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, ih]
    let p : PowerSeries R := ∏ i ∈ Finset.range N, f i
    have hh : r4hLow N (p * f N) (p * 1) :=
      r4hLow_mul (fun _ _ => rfl) (hf N)
    simpa only [mul_one, p] using (hh d hN).symm

private theorem r4Prod_low {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4hStable f) (N : ℕ) :
    r4hLow N (r4hProd f) (∏ i ∈ Finset.range N, f i) :=
  fun d hd => r4hProd_coeff f hf d N hd

theorem r4hProd_mul {R : Type*} [CommSemiring R]
    (f g : ℕ → PowerSeries R) (hf : r4hStable f) (hg : r4hStable g) :
    r4hProd (fun i => f i * g i) = r4hProd f * r4hProd g := by
  ext d
  simp only [r4hProd, PowerSeries.coeff_mk, Finset.prod_mul_distrib]
  exact (r4hLow_mul (r4Prod_low f hf d) (r4Prod_low g hg d) d le_rfl).symm

theorem r4hProd_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : ℕ → PowerSeries R) :
    PowerSeries.map f (r4hProd u) = r4hProd (fun i => PowerSeries.map f (u i)) := by
  ext d
  rw [PowerSeries.coeff_map]
  simp only [r4hProd, PowerSeries.coeff_mk]
  rw [← map_prod, PowerSeries.coeff_map]

def r4hNeg (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then 1 - X^(i+1) else 1

def r4hGeom (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)
    else 1

theorem r4hNeg_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4hStable (r4hNeg R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · simp [r4hNeg, h, PowerSeries.coeff_X_pow, show j ≠ i+1 by omega]
  · simp [r4hNeg, h]

theorem r4hGeom_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4hStable (r4hGeom R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · rw [r4hGeom, if_pos h, PowerSeries.coeff_expand]
    by_cases hz : j = 0
    · simp [hz]
    · have hn : ¬ (i+1) ∣ j := by
        intro hh
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hh
        omega
      simp [hn, PowerSeries.coeff_one, hz]
  · simp [r4hGeom, h]

def r4hP (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4hProd (r4hNeg R s)

def r4hG (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4hProd (r4hGeom R s)

theorem r4hPG (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4hP R s * r4hG R s = 1 := by
  classical
  rw [r4hP, r4hG, ← r4hProd_mul _ _ (r4hNeg_stable R s) (r4hGeom_stable R s)]
  have h : (fun i => r4hNeg R s i * r4hGeom R s i) = fun _ => (1 : PowerSeries R) := by
    funext i
    by_cases hi : s (i+1)
    · have hh := congrArg (PowerSeries.expand (i+1) (Nat.succ_ne_zero i))
          (PowerSeries.mk_one_mul_one_sub_eq_one R)
      rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at hh
      simpa [r4hNeg, r4hGeom, hi, mul_comm] using hh
    · simp [r4hNeg, r4hGeom, hi]
  rw [h]
  ext d
  simp [r4hProd]

theorem r4hP_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4hP R s) = r4hP S s := by
  classical
  rw [r4hP, r4hP, r4hProd_map]
  congr 1
  funext i
  by_cases h : s (i+1) <;> simp [r4hNeg, h]

theorem r4hG_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4hG R s) = r4hG S s := by
  classical
  rw [r4hG, r4hG, r4hProd_map]
  congr 1
  funext i
  ext d
  by_cases h : s (i+1)
  · rw [PowerSeries.coeff_map]
    simp only [r4hGeom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> simp
  · simp [r4hGeom, h]

theorem r4hP_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4hP R (fun k => s k ∨ t k) = r4hP R s * r4hP R t := by
  classical
  rw [r4hP, r4hP, r4hP, ← r4hProd_mul _ _ (r4hNeg_stable R s) (r4hNeg_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4hNeg, hs, ht]

theorem r4hP_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4hP R s = r4hP R t := by
  classical
  unfold r4hP
  congr 1
  funext i
  simp [r4hNeg, h _ (by omega : 0 < i+1)]

theorem r4hP_G_complement (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4hP R s * r4hG R (fun _ => True) = r4hG R (fun k => ¬ s k) := by
  have h := r4hP_union R s (fun k => ¬ s k) (fun k _ hk => hk.2 hk.1)
  have hall : r4hP R (fun k => s k ∨ ¬ s k) = r4hP R (fun _ => True) := by
    apply r4hP_congr
    intro k hk
    exact ⟨fun _ => trivial, fun _ => Classical.em (s k)⟩
  rw [hall] at h
  calc
    _ = (r4hP R s * r4hG R (fun _ => True)) *
        (r4hP R (fun k => ¬ s k) * r4hG R (fun k => ¬ s k)) := by rw [r4hPG, mul_one]
    _ = (r4hP R s * r4hP R (fun k => ¬ s k)) *
        r4hG R (fun _ => True) * r4hG R (fun k => ¬ s k) := by ring
    _ = _ := by rw [← h, r4hPG, one_mul]

private theorem r4Geom_nonneg (s : ℕ → Prop) (i d : ℕ) :
    0 ≤ (r4hGeom ℤ s i).coeff d := by
  classical
  by_cases h : s (i+1)
  · simp only [r4hGeom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> norm_num
  · simp only [r4hGeom, if_neg h, PowerSeries.coeff_one]
    split_ifs <;> norm_num

private theorem r4Geom_zero (s : ℕ → Prop) (i : ℕ) :
    (r4hGeom ℤ s i).coeff 0 = 1 := by
  classical
  by_cases h : s (i+1) <;> simp [r4hGeom, h, PowerSeries.coeff_expand]

private theorem r4Geom_partial_nonneg (s : ℕ → Prop) (N d : ℕ) :
    0 ≤ (∏ i ∈ Finset.range N, r4hGeom ℤ s i).coeff d := by
  induction N generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (ih x.1) (r4Geom_nonneg s N x.2))

private theorem r4G_nonneg (s : ℕ → Prop) (d : ℕ) : 0 ≤ (r4hG ℤ s).coeff d :=
  by simpa [r4hG, r4hProd] using r4Geom_partial_nonneg s d d

private theorem r4Geom_partial_mono (s : ℕ → Prop) (N d : ℕ) :
    (∏ i ∈ Finset.range N, r4hGeom ℤ s i).coeff d ≤
      (∏ i ∈ Finset.range (N+1), r4hGeom ℤ s i).coeff d := by
  rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
  have hh := Finset.single_le_sum
    (s := Finset.HasAntidiagonal.antidiagonal d)
    (f := fun x : ℕ × ℕ => (∏ i ∈ Finset.range N, r4hGeom ℤ s i).coeff x.1 *
      (r4hGeom ℤ s N).coeff x.2)
    (fun x _ => mul_nonneg (r4Geom_partial_nonneg s N x.1) (r4Geom_nonneg s N x.2))
    (show (d,0) ∈ Finset.HasAntidiagonal.antidiagonal d from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))
  simpa only [Prod.fst, Prod.snd, r4Geom_zero, mul_one] using hh

private theorem r4G_pos (s : ℕ → Prop) (hs : s 1) (d : ℕ) : 1 ≤ (r4hG ℤ s).coeff d := by
  classical
  have h : ∀ N, 1 ≤ N → 1 ≤ (∏ i ∈ Finset.range N, r4hGeom ℤ s i).coeff d := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [r4hGeom, hs, PowerSeries.coeff_expand]
    | succ N hN ih => exact ih.trans (r4Geom_partial_mono s N d)
  rw [r4hG, r4hProd_coeff _ (r4hGeom_stable ℤ s) d (d+1) (by omega)]
  exact h (d+1) (by omega)

/- Analytic realization of the stabilized denominator products. -/
def r4hAfac (s : ℕ → Prop) (q : ℂ) (i : ℕ) : ℂ := by
  classical
  exact if s (i+1) then 1-q^(i+1) else 1

def r4hA (s : ℕ → Prop) (q : ℂ) : ℂ := ∏' i : ℕ, r4hAfac s q i

theorem r4hA_multipliable (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (r4hAfac s q) := by
  classical
  let u : ℕ → ℂ := fun i => if s (i+1) then -(q^(i+1)) else 0
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
  have hsum : Summable (fun i => ‖u i‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom
    intro i
    by_cases hi : s (i+1)
    · simp [u, hi, norm_pow, pow_succ, mul_comm]
    · simp only [u, if_neg hi, norm_zero]
      positivity
  have hprod := multipliable_one_add_of_summable hsum
  apply hprod.congr
  intro i
  by_cases hi : s (i+1) <;> simp [r4hAfac, u, hi, sub_eq_add_neg]

theorem r4hA_union (s t : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4hA (fun k => s k ∨ t k) q = r4hA s q * r4hA t q := by
  classical
  unfold r4hA
  rw [← (r4hA_multipliable s q hq).tprod_mul (r4hA_multipliable t q hq)]
  apply tprod_congr
  intro i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4hAfac, hs, ht]

def r4hEval (p : PowerSeries ℂ) (q z : ℂ) : Prop :=
  HasSum (fun d : ℕ => p.coeff d * q^d) z

theorem r4hEval_mul {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4hEval p q z) (hr : r4hEval r q w) : r4hEval (p*r) q (z*w) := by
  unfold r4hEval at hp hr ⊢
  have h := hasSum_sum_range_mul_of_summable_norm hp.summable.norm hr.summable.norm
  rw [hp.tsum_eq, hr.tsum_eq] at h
  refine h.congr_fun ?_
  intro d
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ d := by have := Finset.mem_range.mp hi; omega
  rw [show q^d = q^i*q^(d-i) by rw [← pow_add, Nat.add_sub_of_le hle]]
  ring

theorem r4hEval_add {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4hEval p q z) (hr : r4hEval r q w) : r4hEval (p+r) q (z+w) := by
  unfold r4hEval at hp hr ⊢
  refine (hp.add hr).congr_fun ?_
  intro i
  simp [add_mul]

theorem r4hEval_expand (p : PowerSeries ℂ) (q z : ℂ) (h : r4hEval p (q^5) z) :
    r4hEval (PowerSeries.expand 5 (by norm_num) p) q z := by
  let e : ℕ → ℕ := fun i => 5*i
  have he : Function.Injective e := by intro i j hij; dsimp [e] at hij; omega
  let f : ℕ → ℂ := fun i => (PowerSeries.expand 5 (by norm_num) p).coeff i * q^i
  have hzero : ∀ i ∉ Set.range e, f i = 0 := by
    intro i hi
    have hn : ¬ 5 ∣ i := by
      rintro ⟨j,hj⟩
      exact hi ⟨j,hj.symm⟩
    simp [f, PowerSeries.coeff_expand, hn]
  change HasSum f z
  apply (he.hasSum_iff hzero).mp
  refine h.congr_fun ?_
  intro i
  simp [f, e, PowerSeries.coeff_expand_mul, pow_mul]

theorem r4hEval_unique (p r : PowerSeries ℂ) (f : ℂ → ℂ)
    (hp : ∀ q, ‖q‖ < (1/16 : ℝ) → r4hEval p q (f q))
    (hr : ∀ q, ‖q‖ < (1/16 : ℝ) → r4hEval r q (f q)) : p = r := by
  have aux (u : PowerSeries ℂ) (hu : ∀ q, ‖q‖ < (1/16 : ℝ) → r4hEval u q (f q)) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun d => u.coeff d))
        0 ((1/16 : NNReal) : ENNReal) := by
    refine ⟨?_, by norm_num, ?_⟩
    · apply ENNReal.le_of_forall_nnreal_lt
      intro s hs
      rw [ENNReal.coe_lt_coe] at hs
      have hq : ‖((s : ℝ) : ℂ)‖ < (1/16 : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
        exact_mod_cast hs
      apply FormalMultilinearSeries.le_radius_of_summable_norm
      have hh := (hu ((s : ℝ) : ℂ) hq).summable.norm
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg] using hh
    · intro y hy
      rw [zero_add]
      have hy' : ‖y‖ < (1/16 : ℝ) := by
        have hy'' : ‖y‖ < ((1/16 : NNReal) : ℝ) := by
          simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
        simpa using hy''
      simpa only [r4hEval, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        using hu y hy'
  have hh := (aux p hp).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (aux r hr).hasFPowerSeriesAt
  ext d
  have h := congrArg (fun v : FormalMultilinearSeries ℂ ℂ ℂ => v.coeff d) hh
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h

open RNotesQseries.Pending.JTPFormalPSPentagonal

theorem r4hP_partial_bound (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4hNeg ℂ s i).coeff d‖ ≤ (8 : ℝ)^N := by
  classical
  induction N generalizing d with
  | zero => by_cases hd : d=0 <;> simp [hd]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := norm_coeff_mul_apFactorPS_complex_le
          (∏ i ∈ Finset.range N, r4hNeg ℂ s i) ((8 : ℝ)^N)
          (by positivity) ih d (N+1) 0 0
      calc
        _ ≤ 2 * (8 : ℝ)^N := by simpa [r4hNeg, h, apFactorPS] using hh
        _ ≤ (8 : ℝ)^(N+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) N]
    · simp only [r4hNeg, if_neg h, mul_one]
      exact (ih d).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by omega))

theorem r4hP_partial_bound_uniform (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4hNeg ℂ s i).coeff d‖ ≤ (8 : ℝ)^(d+1) := by
  by_cases h : N ≤ d+1
  · exact (r4hP_partial_bound s N d).trans (pow_le_pow_right₀ (by norm_num) h)
  · have hh := r4hProd_coeff (r4hNeg ℂ s) (r4hNeg_stable ℂ s) d N (by omega)
    have hh' := r4hProd_coeff (r4hNeg ℂ s) (r4hNeg_stable ℂ s) d (d+1) (by omega)
    rw [← hh, hh']
    exact r4hP_partial_bound s (d+1) d

theorem r4hP_partial_eval (s : ℕ → Prop) (q : ℂ) (N : ℕ) :
    r4hEval (∏ i ∈ Finset.range N, r4hNeg ℂ s i) q (∏ i ∈ Finset.range N, r4hAfac s q i) := by
  classical
  induction N with
  | zero =>
    simpa [r4hEval] using (hasSum_single (0 : ℕ)
      (f := fun d => ((1 : PowerSeries ℂ).coeff d)*q^d)
      (by intro d hd; simp [PowerSeries.coeff_one, hd]))
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := hasSum_coeff_mul_apFactorPS_complex
          (∏ i ∈ Finset.range N, r4hNeg ℂ s i) q
          (∏ i ∈ Finset.range N, r4hAfac s q i) (N+1) 0 0 ih
      simpa [r4hEval, r4hNeg, r4hAfac, h, apFactorPS] using hh
    · simpa [r4hNeg, r4hAfac, h] using ih

theorem r4hP_eval (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < (1/16 : ℝ)) :
    r4hEval (r4hP ℂ s) q (r4hA s q) := by
  let f : ℕ → ℕ → ℂ := fun N d => (∏ i ∈ Finset.range N, r4hNeg ℂ s i).coeff d*q^d
  let g : ℕ → ℂ := fun d => (r4hP ℂ s).coeff d*q^d
  let bound : ℕ → ℝ := fun d => (8 : ℝ)^(d+1)*‖q‖^d
  have hb : Summable bound := summable_pentagonalProduct_bound_of_norm_lt_one_sixteenth hq
  have hab : ∀ d, Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    intro d
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨d, ?_⟩
    intro N hN
    dsimp [f,g,r4hP]
    rw [r4hProd_coeff _ (r4hNeg_stable ℂ s) d N hN]
  have hbound : ∀ᶠ N in atTop, ∀ d, ‖f N d‖ ≤ bound d :=
    Filter.Eventually.of_forall fun N d => by
      dsimp [f,bound]
      rw [norm_mul,norm_pow]
      gcongr
      exact r4hP_partial_bound_uniform s N d
  have ht := tendsto_tsum_of_dominated_convergence hb hab hbound
  have hfinite : ∀ N, (∑' d, f N d) = ∏ i ∈ Finset.range N, r4hAfac s q i :=
    fun N => (r4hP_partial_eval s q N).tsum_eq
  have ha : Tendsto (fun N => ∑' d, f N d) atTop (𝓝 (r4hA s q)) :=
    Filter.Tendsto.congr (fun N => (hfinite N).symm)
      (r4hA_multipliable s q (by linarith : ‖q‖ < 1)).tendsto_prod_tprod_nat
  have heq := tendsto_nhds_unique ht ha
  have hg : Summable g := by
    apply hb.of_norm_bounded
    intro d
    dsimp [g,bound,r4hP]
    rw [r4hProd_coeff _ (r4hNeg_stable ℂ s) d d le_rfl, norm_mul, norm_pow]
    gcongr
    exact r4hP_partial_bound_uniform s d d
  change HasSum g (r4hA s q)
  rw [← heq]
  exact hg.hasSum

def r4hAP (a m k : ℕ) : Prop := ∃ i : ℕ, k = a+m*i
def r4hTriple (a b m k : ℕ) : Prop := r4hAP a m k ∨ r4hAP b m k ∨ r4hAP m m k

theorem r4hA_ap (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (q : ℂ) :
    r4hA (r4hAP a m) q = RNotes.qPochhammerInfinity (q^a) (q^m) := by
  classical
  let e : ℕ → ℕ := fun i => a-1+m*i
  have he : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have hh : Function.mulSupport (r4hAfac (r4hAP a m) q) ⊆ Set.range e := by
    intro i hi
    have h : r4hAP a m (i+1) := by
      by_contra h
      exact hi (by simp [r4hAfac,h])
    rcases h with ⟨j,hj⟩
    exact ⟨j,by dsimp [e]; omega⟩
  rw [r4hA, ← he.tprod_eq hh, RNotes.qPochhammerInfinity]
  apply tprod_congr
  intro i
  have hidx : e i+1 = a+m*i := by dsimp [e]; omega
  have hmem : r4hAP a m (a+m*i) := ⟨i,rfl⟩
  simp only [r4hAfac, hidx, if_pos hmem, RNotes.qPochhammerFactor, pow_add, pow_mul]

private theorem r4AP_mod (a m k : ℕ) (ha : 0 < a) (hm : a ≤ m) (hk : 0 < k) :
    r4hAP a m k ↔ k % m = a % m := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨i,rfl⟩
    simp [Nat.add_mod]
  · intro h
    have hdiv := Nat.mod_add_div k m
    by_cases ham : a = m
    · subst a
      rw [Nat.mod_self] at h
      rw [h, zero_add] at hdiv
      have hq : 0 < k/m := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at hdiv
        exact (Nat.ne_of_gt hk) hdiv.symm
      refine ⟨k/m-1, ?_⟩
      calc
        k = m*(k/m) := hdiv.symm
        _ = m*((k/m-1)+1) := by
          have hcancel : k/m-1+1 = k/m :=
            Nat.sub_add_cancel (show 1 ≤ k/m from hq)
          rw [hcancel]
        _ = _ := by ring
    · have ha' : a < m := by omega
      rw [Nat.mod_eq_of_lt ha'] at h
      rw [h] at hdiv
      exact ⟨k/m, hdiv.symm⟩

private theorem r4Triple_disjoint (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a < m) (hb' : b < m) (hab : a ≠ b) :
    (∀ k, 0 < k → ¬ (r4hAP a m k ∧ (r4hAP b m k ∨ r4hAP m m k))) ∧
    (∀ k, 0 < k → ¬ (r4hAP b m k ∧ r4hAP m m k)) := by
  constructor
  · intro k hk h
    rw [r4AP_mod a m k ha ha'.le hk, Nat.mod_eq_of_lt ha'] at h
    rcases h with ⟨h, hh | hh⟩
    · rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb'] at hh
      omega
    · rw [r4AP_mod m m k (by omega) le_rfl hk, Nat.mod_self] at hh
      omega
  · intro k hk h
    rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb',
      r4AP_mod m m k (by omega) le_rfl hk,Nat.mod_self] at h
    omega

theorem r4hA_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : a+b=m) (hab : a≠b) (q : ℂ) (hq : ‖q‖<1) :
    r4hA (r4hTriple a b m) q = RNotes.ramanujanTheta (-(q^a)) (-(q^b)) := by
  have h := r4Triple_disjoint a b m ha hb (by omega) (by omega) hab
  unfold r4hTriple
  rw [r4hA_union _ _ q hq h.1, r4hA_union _ _ q hq h.2,
    r4hA_ap a m ha (by omega), r4hA_ap b m hb (by omega), r4hA_ap m m (by omega) (by omega)]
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

theorem r4hA_congr {s t : ℕ → Prop} (q : ℂ)
    (h : ∀ k, 0<k → (s k ↔ t k)) : r4hA s q = r4hA t q := by
  classical
  apply tprod_congr
  intro i
  simp [r4hAfac, h (i+1) (by omega)]

def r4hD (k : ℕ) : Prop := k%5=1 ∨ k%5=4
def r4hN (k : ℕ) : Prop := k%5=2 ∨ k%5=3
def r4hFive (k : ℕ) : Prop := k%5=0
def r4hC (R : Type*) [CommRing R] : PowerSeries R := r4hP R r4hN * r4hG R r4hD

theorem r4hA_all (q : ℂ) : r4hA (fun _ => True) q = RNotes.eulerFunction q := by
  unfold r4hA RNotes.eulerFunction RNotes.qPochhammerInfinity
  apply tprod_congr
  intro i
  simp [r4hAfac,RNotes.qPochhammerFactor,pow_succ,mul_comm]

theorem r4hA_five (q : ℂ) : r4hA r4hFive q = RNotes.eulerFunction (q^5) := by
  calc
    _ = r4hA (r4hAP 5 5) q := by
      apply r4hA_congr
      intro k hk
      rw [r4AP_mod 5 5 k (by decide) (by decide) hk]
      simp [r4hFive]
    _ = _ := r4hA_ap 5 5 (by decide) (by decide) q

theorem r4hP_five_expand :
    r4hP ℂ r4hFive = PowerSeries.expand 5 (by norm_num) (r4hP ℂ (fun _ => True)) := by
  apply r4hEval_unique _ _ (fun q => RNotes.eulerFunction (q^5))
  · intro q hq
    simpa only [r4hA_five] using r4hP_eval r4hFive q hq
  · intro q hq
    have hq' : ‖q^5‖ < (1/16 : ℝ) := by
      rw [norm_pow]
      have hp : ‖q‖^4 ≤ 1 := by
        simpa using (pow_le_pow_of_le_one (norm_nonneg q) (show ‖q‖ ≤ 1 by linarith) (show 0 ≤ (4 : ℕ) by omega))
      rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one]
      have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg q)
      linarith
    apply r4hEval_expand
    simpa only [r4hA_all] using r4hP_eval (fun _ => True) (q^5) hq'

/- Bilateral theta coefficients and the two exact five-sections. -/
def r4hE (a b c : ℕ) (k : ℤ) : ℕ :=
  c + a*RNotes.thetaForwardExponent k + b*RNotes.thetaBackwardExponent k

theorem r4hE2 (a b c : ℕ) (k : ℤ) :
    2*(r4hE a b c k : ℤ) = ((a:ℤ)+b)*k*k+((a:ℤ)-b)*k+2*c := by
  simp only [r4hE,Nat.cast_add,Nat.cast_mul,RNotes.thetaForwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  calc
    _ = 2*(c:ℤ) + (a:ℤ)*(2*RNotes.thetaForwardInteger k) +
        (b:ℤ)*(2*RNotes.thetaBackwardInteger k) := by ring
    _ = _ := by rw [RNotes.two_mul_thetaForwardInteger,RNotes.two_mul_thetaBackwardInteger]; ring

theorem r4hsign (k : ℤ) :
    (-1:ℂ)^(RNotes.thetaForwardExponent k+RNotes.thetaBackwardExponent k) = (-1:ℂ)^k := by
  rw [← zpow_natCast,Nat.cast_add,RNotes.thetaForwardExponent_cast,RNotes.thetaBackwardExponent_cast]
  have h : RNotes.thetaForwardInteger k+RNotes.thetaBackwardInteger k =
      k+2*RNotes.thetaBackwardInteger k := by
    have := RNotes.thetaForwardInteger_sub_backwardInteger k
    omega
  rw [h,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
  norm_num

def r4hT (a b c : ℕ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun d => ∑' k : ℤ, if r4hE a b c k=d then (-1:ℂ)^k else 0)

theorem r4hT_eval (a b c : ℕ) (ha : 0<a) (hb : 0<b)
    (q : ℂ) (hq : ‖q‖<1) :
    r4hEval (r4hT a b c) q (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
  classical
  have hn : ‖(-(q^a)) * (-(q^b))‖<1 := by
    rw [neg_mul_neg, ← pow_add,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs := RNotes.thetaSummable_of_norm_mul_lt_one _ _ hn
  unfold RNotes.ThetaSummable at hs
  have hh := hs.hasSum.mul_left (q^c)
  have ht : HasSum (fun k : ℤ => (-1:ℂ)^k*q^(r4hE a b c k))
      (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
    refine hh.congr_fun ?_
    intro k
    unfold RNotes.ramanujanThetaTerm r4hE
    rw [show -(q^a) = (-1:ℂ)*q^a by ring,
      show -(q^b) = (-1:ℂ)*q^b by ring]
    simp only [mul_pow, ← pow_mul, pow_add]
    have hsign := r4hsign k
    rw [pow_add] at hsign
    rw [← hsign]
    ring
  unfold r4hEval
  refine (ht.tsum_fiberwise (r4hE a b c)).congr_fun ?_
  intro d
  rw [tsum_subtype (r4hE a b c ⁻¹' {d})
    (fun k : ℤ => (-1:ℂ)^k * q^(r4hE a b c k))]
  simp only [r4hT,PowerSeries.coeff_mk,← tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases hk : r4hE a b c k=d
  · simp [Set.indicator,Set.mem_preimage,hk]
  · simp [Set.indicator,Set.mem_preimage,hk]

theorem r4hT_shift (a b c : ℕ) :
    r4hT a b c = X^c * r4hT a b 0 := by
  classical
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hd : c≤d
  · rw [if_pos hd]
    simp only [r4hT,PowerSeries.coeff_mk]
    apply tsum_congr
    intro k
    have hh : r4hE a b c k=d ↔ r4hE a b 0 k=d-c := by unfold r4hE; omega
    simp only [hh]
  · rw [if_neg hd]
    simp only [r4hT,PowerSeries.coeff_mk]
    have hz : (fun k : ℤ => if r4hE a b c k = d then (-1:ℂ)^k else 0) =
        fun _ => (0:ℂ) := by
      funext k
      have hh : r4hE a b c k ≠ d := by unfold r4hE; omega
      simp [hh]
    rw [hz, tsum_zero]

theorem r4hT_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hm : a+b=m) (hab : a≠b) : r4hT a b 0 = r4hP ℂ (r4hTriple a b m) := by
  apply r4hEval_unique _ _ (fun q => RNotes.ramanujanTheta (-(q^a)) (-(q^b)))
  · intro q hq
    simpa using r4hT_eval a b 0 ha hb q (by linarith : ‖q‖<1)
  · intro q hq
    simpa only [r4hA_triple a b m ha hb hm hab q (by linarith : ‖q‖<1)] using
      r4hP_eval (r4hTriple a b m) q hq

theorem r4hA_D (q : ℂ) (hq : ‖q‖<1) :
    r4hA r4hD q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-q) (-(q^4)) := by
  rw [← r4hA_five, ← r4hA_union r4hD r4hFive q hq (by intro k hk; simp [r4hD,r4hFive]; omega)]
  have h : r4hA (fun k => r4hD k ∨ r4hFive k) q = r4hA (r4hTriple 1 4 5) q := by
    apply r4hA_congr
    intro k hk
    unfold r4hTriple r4hD r4hFive
    rw [r4AP_mod 1 5 k (by decide) (by decide) hk,
      r4AP_mod 4 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4hA_triple 1 4 5 (by decide) (by decide) (by decide) (by decide) q hq,pow_one]

theorem r4hA_N (q : ℂ) (hq : ‖q‖<1) :
    r4hA r4hN q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
  rw [← r4hA_five, ← r4hA_union r4hN r4hFive q hq (by intro k hk; simp [r4hN,r4hFive]; omega)]
  have h : r4hA (fun k => r4hN k ∨ r4hFive k) q = r4hA (r4hTriple 2 3 5) q := by
    apply r4hA_congr
    intro k hk
    unfold r4hTriple r4hN r4hFive
    rw [r4AP_mod 2 5 k (by decide) (by decide) hk,
      r4AP_mod 3 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4hA_triple 2 3 5 (by decide) (by decide) (by decide) (by decide) q hq]

theorem r4hQuintuple :
    (r4hT 7 8 0 + r4hT 2 13 1)*r4hP ℂ r4hD =
      r4hP ℂ r4hN * r4hP ℂ r4hFive := by
  apply r4hEval_unique _ _ (fun q => r4hA r4hN q * RNotes.eulerFunction (q^5))
  · intro q hq
    have hq' : ‖q‖<1 := by linarith
    have h := r4hEval_mul (r4hEval_add (r4hT_eval 7 8 0 (by decide) (by decide) q hq')
      (r4hT_eval 2 13 1 (by decide) (by decide) q hq')) (r4hP_eval r4hD q hq)
    have he := RNotes.PartI.Chapter01.Entry_1_3_1_Products.NP_core q hq'
    simp only [RNotes.PartI.Chapter01.Entry_1_2_2.NP,one_pow,one_mul] at he
    rw [← r4hA_D q hq', ← r4hA_N q hq'] at he
    have hq5 := RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one q hq' 5 (by decide)
    have hne : RNotes.eulerFunction (q^5) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq5 hq5
    have hh : (RNotes.ramanujanTheta (-(q^7)) (-(q^8)) +
        q*RNotes.ramanujanTheta (-(q^2)) (-(q^13))) * r4hA r4hD q =
        r4hA r4hN q * RNotes.eulerFunction (q^5) := by
      apply mul_right_cancel₀ hne
      linear_combination he
    simpa only [pow_zero,pow_one,one_mul,hh] using h
  · intro q hq
    simpa only [r4hA_five] using r4hEval_mul (r4hP_eval r4hN q hq) (r4hP_eval r4hFive q hq)

theorem r4hC_times_five :
    r4hC ℂ * r4hP ℂ r4hFive = r4hT 7 8 0 + r4hT 2 13 1 := by
  have h := congrArg (fun p : PowerSeries ℂ => p * r4hG ℂ r4hD) r4hQuintuple
  change (_ * r4hP ℂ r4hD)*r4hG ℂ r4hD = (_ * _)*r4hG ℂ r4hD at h
  rw [mul_assoc,r4hPG,mul_one] at h
  rw [h,r4hC]
  ring

/- Exact connection to the platform polynomial: no convergence assumptions. -/
private theorem r4Geom_poly_low (N i : ℕ) :
    r4hLow N
      ((↑(∑ j ∈ Finset.range (N+1), (Polynomial.X : Polynomial ℤ)^((i+1)*j)) : PowerSeries ℤ))
      (PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)) := by
  intro d hd
  rw [Polynomial.coeff_coe,Polynomial.finsetSum_coeff,PowerSeries.coeff_expand,PowerSeries.coeff_mk]
  simp only [Pi.one_apply,Polynomial.coeff_X_pow]
  by_cases h : (i+1)∣d
  · obtain ⟨j,hj⟩ := h
    have hjle : j≤N := by
      have hh : j≤(i+1)*j := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right j (show 1 ≤ i + 1 from by omega)
      exact hh.trans (by rw [← hj]; exact hd)
    rw [if_pos ⟨j,hj⟩,Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      have hn : (i+1)*k ≠ d := by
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

private def r4PlatformFac (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else if k%5=2 ∨ k%5=3 then 1-Polynomial.X^k
    else ∑ j ∈ Finset.range (N+1), Polynomial.X^(k*j)

private theorem r4Platform_low (N i : ℕ) :
    r4hLow N (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ)
      (r4hNeg ℤ r4hN i * r4hGeom ℤ r4hD i) := by
  classical
  have h : (i+1)%5<5 := Nat.mod_lt _ (by decide)
  interval_cases hres : (i+1)%5 <;>
    first
    | simpa [r4PlatformFac,r4hNeg,r4hGeom,r4hN,r4hD,hres] using r4Geom_poly_low N i
    | simp [r4PlatformFac,r4hNeg,r4hGeom,r4hN,r4hD,hres,r4hLow,Polynomial.coeff_coe,
        Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_pow,
        PowerSeries.coeff_one,PowerSeries.coeff_X_pow]

theorem r4hV_coeff (N : ℕ) : ch04V N = (r4hC ℤ).coeff N := by
  classical
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩; omega
  have hpoly : ch04ProductTrunc false N = ∏ i ∈ Finset.range N, r4PlatformFac N (i+1) := by
    unfold ch04ProductTrunc
    rw [hset,Finset.prod_image (by
      intro a ha b hb h
      change a + 1 = b + 1 at h
      omega)] <;> rfl
  rw [ch04V,hpoly,r4hC,r4hP,r4hG,← r4hProd_mul _ _ (r4hNeg_stable ℤ r4hN) (r4hGeom_stable ℤ r4hD)]
  simp only [r4hProd,PowerSeries.coeff_mk]
  have hh := r4hLow_prod N (Finset.range N)
    (fun i => (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ))
    (fun i => r4hNeg ℤ r4hN i*r4hGeom ℤ r4hD i)
    (fun i _ => r4Platform_low N i) N le_rfl
  change PowerSeries.coeff N
    (∏ i ∈ Finset.range N, (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (r4PlatformFac N (i+1))) = _ at hh
  rw [← map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ)),Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe] at hh
  exact hh



/- Extract the residue-four section directly, with both bilateral signs. -/
def r4hSection4 (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+4))

private theorem r4Section4_add (p q : PowerSeries ℂ) :
    r4hSection4 (p+q) = r4hSection4 p + r4hSection4 q := by
  ext d
  simp [r4hSection4]

private theorem r4Section4_mul_expand (p q : PowerSeries ℂ) :
    r4hSection4 (p * PowerSeries.expand 5 (by decide) q) = r4hSection4 p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by decide) p q d 4 (by decide)
  rw [r4hSection4, PowerSeries.coeff_mk, h, mul_comm (r4hSection4 p) q,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4hSection4, PowerSeries.coeff_mk, mul_comm]

private theorem r4Section4_theta (a b c A B C : ℕ) (r : ℤ) (s : ℂ)
    (he : ∀ k : ℤ, r4hE a b c (5*k+r) = 5*r4hE A B C k + 4)
    (hr : ∀ k : ℤ, ∀ n : ℕ, r4hE a b c k = 5*n+4 → ∃ l : ℤ, k=5*l+r)
    (hs : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = s*(-1:ℂ)^k) :
    r4hSection4 (r4hT a b c) = PowerSeries.C s * r4hT A B C := by
  classical
  ext n
  rw [PowerSeries.coeff_C_mul]
  simp only [r4hSection4, r4hT, PowerSeries.coeff_mk]
  let f : ℤ → ℂ := fun k => if r4hE a b c k=5*n+4 then (-1:ℂ)^k else 0
  let e : ℤ → ℤ := fun k => 5*k+r
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have h : r4hE a b c k=5*n+4 := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨l,hl⟩ := hr k n h
    exact ⟨l,hl.symm⟩
  change (∑' k, f k) = _
  rw [← hinj.tsum_eq hsup, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f,e]
  rw [he,hs]
  by_cases h : r4hE A B C k=n
  · simp [h]
  · have hh : 5*r4hE A B C k+4 ≠ 5*n+4 := by omega
    simp [h,hh]

private theorem r4Section4_T1 : r4hSection4 (r4hT 7 8 0) = r4hT 67 8 5 := by
  have h : r4hSection4 (r4hT 7 8 0) = PowerSeries.C (1:ℂ) * r4hT 67 8 5 := by
    apply r4Section4_theta 7 8 0 67 8 5 2 1
    · intro k
      have h1 := r4hE2 7 8 0 (5*k+2)
      have h2 := r4hE2 67 8 5 k
      norm_num at h1 h2
      have hh : (r4hE 7 8 0 (5*k+2):ℤ)=5*(r4hE 67 8 5 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4hE2 7 8 0 k
      have h2 : (r4hE 7 8 0 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      refine ⟨3*(k*k)-2*(n:ℤ)-2, ?_⟩
      linear_combination h1 - 2*h2
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
  simpa using h

private theorem r4Section4_T2 : r4hSection4 (r4hT 2 13 1) = -r4hT 17 58 2 := by
  have h : r4hSection4 (r4hT 2 13 1) = PowerSeries.C (-1:ℂ) * r4hT 17 58 2 := by
    apply r4Section4_theta 2 13 1 17 58 2 (-1) (-1)
    · intro k
      have h1 := r4hE2 2 13 1 (5*k+(-1))
      have h2 := r4hE2 17 58 2 k
      norm_num at h1 h2
      have hh : (r4hE 2 13 1 (5*k+(-1)):ℤ)=5*(r4hE 17 58 2 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4hE2 2 13 1 k
      have h2 : (r4hE 2 13 1 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      refine ⟨3*(k*k)-2*k-2*(n:ℤ)-1, ?_⟩
      linear_combination h1 - 2*h2
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

def r4hAllowedA (k : ℕ) : Prop := ¬ r4hTriple 17 58 75 k
def r4hAllowedB (k : ℕ) : Prop := ¬ r4hTriple 8 67 75 k

theorem r4hC_section4 :
    r4hSection4 (r4hC ℂ) =
      -(X^2 * (r4hG ℂ r4hAllowedA - X^3 * r4hG ℂ r4hAllowedB)) := by
  have h := congrArg r4hSection4 r4hC_times_five
  change r4hSection4 (r4hC ℂ * r4hP ℂ r4hFive) = r4hSection4 (_+_) at h
  rw [r4hP_five_expand,r4Section4_mul_expand,r4Section4_add,r4Section4_T1,r4Section4_T2,
    r4hT_shift 67 8 5,r4hT_shift 17 58 2,
    r4hT_triple 67 8 75 (by decide) (by decide) (by decide) (by decide),
    r4hT_triple 17 58 75 (by decide) (by decide) (by decide) (by decide)] at h
  let J := r4hG ℂ (fun _ => True)
  have hh := congrArg (fun p : PowerSeries ℂ => p*J) h
  change (r4hSection4 (r4hC ℂ) * r4hP ℂ (fun _ => True))*J =
    (X^5*r4hP ℂ (r4hTriple 67 8 75) + -(X^2*r4hP ℂ (r4hTriple 17 58 75)))*J at hh
  have hJ : r4hP ℂ (fun _ => True)*J = 1 := r4hPG ℂ (fun _ => True)
  have hB : r4hP ℂ (r4hTriple 67 8 75)*J = r4hG ℂ r4hAllowedB := by
    rw [r4hP_G_complement]
    congr 1
    funext k
    apply propext
    unfold r4hAllowedB r4hTriple
    tauto
  have hA : r4hP ℂ (r4hTriple 17 58 75)*J = r4hG ℂ r4hAllowedA :=
    r4hP_G_complement ℂ _
  calc
    r4hSection4 (r4hC ℂ) = (r4hSection4 (r4hC ℂ)*r4hP ℂ (fun _ => True))*J := by
      rw [mul_assoc,hJ,mul_one]
    _ = _ := hh
    _ = X^5*(r4hP ℂ (r4hTriple 67 8 75)*J) -
        X^2*(r4hP ℂ (r4hTriple 17 58 75)*J) := by ring
    _ = _ := by
      rw [hA,hB,show (X:PowerSeries ℂ)^5 = X^2 * X^3 by rw [← pow_add]]
      ring


/- Coefficientwise comparison.  No use of the admitted partition formula. -/
private def r4NN (p : PowerSeries ℤ) : Prop := ∀ d, 0 ≤ p.coeff d

private theorem r4NN_mul {p q : PowerSeries ℤ} (hp : r4NN p) (hq : r4NN q) :
    r4NN (p*q) := by
  intro d
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private theorem r4NN_add {p q : PowerSeries ℤ} (hp : r4NN p) (hq : r4NN q) :
    r4NN (p+q) := by
  intro d
  rw [map_add]
  exact add_nonneg (hp d) (hq d)

private theorem r4NN_X (a : ℕ) : r4NN ((X:PowerSeries ℤ)^a) := by
  intro d
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private theorem r4NN_partial (f : ℕ → PowerSeries ℤ) (hf : ∀ i, r4NN (f i)) (N : ℕ) :
    r4NN (∏ i ∈ Finset.range N, f i) := by
  induction N with
  | zero =>
    intro d
    simp only [Finset.range_zero,Finset.prod_empty,PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact r4NN_mul ih (hf N)

theorem r4hG_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0<k → (s k ↔ t k)) : r4hG R s = r4hG R t := by
  classical
  unfold r4hG
  congr 1
  funext i
  simp [r4hGeom, h (i+1) (by omega)]

theorem r4hG_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0<k → ¬ (s k ∧ t k)) :
    r4hG R (fun k => s k ∨ t k) = r4hG R s * r4hG R t := by
  classical
  unfold r4hG
  rw [← r4hProd_mul _ _ (r4hGeom_stable R s) (r4hGeom_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4hGeom,hs,ht]

private def r4H (a : ℕ) : PowerSeries ℤ :=
  r4hGeom ℤ (fun _ => True) (a-1)

private theorem r4H_nonneg (a : ℕ) : r4NN (r4H a) :=
  fun d => r4Geom_nonneg (fun _ => True) (a-1) d

private theorem r4H_low (i a : ℕ) (ha : i<a) : r4hLow i (r4H a) 1 :=
  fun j hj => r4hGeom_stable ℤ (fun _ => True) (a-1) j (by omega)

private theorem r4H_inv (a : ℕ) (ha : 0<a) :
    r4H a * (1-X^a) = 1 := by
  have h := congrArg (PowerSeries.expand (a-1+1) (by omega))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  rw [map_mul,map_one,map_sub,map_one,PowerSeries.expand_X] at h
  simpa [r4H,r4hGeom,show a-1+1=a by omega] using h

private theorem r4G_single (a : ℕ) (ha : 0<a) :
    r4hG ℤ (fun k => k=a) = r4H a := by
  classical
  ext d
  rw [r4hG,r4hProd_coeff _ (r4hGeom_stable ℤ (fun k => k=a)) d (max d a) (le_max_left _ _)]
  have hm : a-1 ∈ Finset.range (max d a) := Finset.mem_range.mpr (by omega)
  rw [Finset.prod_eq_single (a-1)]
  · simp [r4H,r4hGeom,show a-1+1=a by omega]
  · intro i hi hn
    have hh : i+1≠a := by omega
    simp [r4hGeom,hh]
  · exact fun hn => (hn hm).elim

private theorem r4G_remove_mul (s : ℕ → Prop) (a : ℕ) (ha : 0<a) (hs : s a) :
    r4hG ℤ s * (1-X^a) = r4hG ℤ (fun k => s k ∧ k≠a) := by
  have he : r4hG ℤ s = r4hG ℤ (fun k => (s k ∧ k≠a) ∨ k=a) := by
    apply r4hG_congr
    intro k hk
    by_cases h : k=a
    · subst k
      simp [hs]
    · simp [h]
  rw [he,r4hG_union ℤ _ _ (by intro k hk h; exact h.1.2 h.2),r4G_single a ha,
    mul_assoc,r4H_inv a ha,mul_one]

private theorem r4G_ap (a : ℕ) (ha : 0<a) (ha' : a≤75) :
    r4hG ℤ (r4hAP a 75) = r4hProd (fun i => r4H (a+75*i)) := by
  classical
  have hst : r4hStable (fun i => r4H (a+75*i)) := by
    intro i j hj
    exact r4H_low i (a+75*i) (by omega) j hj
  ext d
  let N := d+1
  rw [r4hG,r4hProd_coeff _ (r4hGeom_stable ℤ (r4hAP a 75)) d (75*N) (by dsimp [N]; omega),
    r4hProd_coeff _ hst d N (by dsimp [N]; omega)]
  let e : ℕ → ℕ := fun i => a+75*i-1
  have hset : (Finset.range (75*N)).filter (fun i => r4hAP a 75 (i+1)) =
      (Finset.range N).image e := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨hi,j,hj⟩
      exact ⟨j,by omega,by dsimp [e]; omega⟩
    · rintro ⟨j,hj,rfl⟩
      constructor
      · dsimp [e]; omega
      · exact ⟨j,by dsimp [e]; omega⟩
  have hprod :
      (∏ i ∈ Finset.range (75*N), r4hGeom ℤ (r4hAP a 75) i) =
        ∏ i ∈ (Finset.range (75*N)).filter (fun i => r4hAP a 75 (i+1)),
          r4hGeom ℤ (fun _ => True) i := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : r4hAP a 75 (i+1) <;> simp [r4hGeom,h]
  rw [hprod,hset,Finset.prod_image (by intro i hi j hj h; dsimp [e] at h; omega)]
  rfl

private def r4Common (k : ℕ) : Prop := r4hAllowedA k ∧ r4hAllowedB k

private theorem r4AllowedA_mod (k : ℕ) (hk : 0<k) :
    r4hAllowedA k ↔ k%75≠0 ∧ k%75≠17 ∧ k%75≠58 := by
  unfold r4hAllowedA r4hTriple
  rw [r4AP_mod 17 75 k (by decide) (by decide) hk,
    r4AP_mod 58 75 k (by decide) (by decide) hk,
    r4AP_mod 75 75 k (by decide) (by decide) hk]
  norm_num <;> tauto

private theorem r4AllowedB_mod (k : ℕ) (hk : 0<k) :
    r4hAllowedB k ↔ k%75≠0 ∧ k%75≠8 ∧ k%75≠67 := by
  unfold r4hAllowedB r4hTriple
  rw [r4AP_mod 8 75 k (by decide) (by decide) hk,
    r4AP_mod 67 75 k (by decide) (by decide) hk,
    r4AP_mod 75 75 k (by decide) (by decide) hk]
  norm_num <;> tauto

private theorem r4Common_mod (k : ℕ) (hk : 0<k) :
    r4Common k ↔ (k%75≠0 ∧ k%75≠17 ∧ k%75≠58) ∧
      (k%75≠0 ∧ k%75≠8 ∧ k%75≠67) := by
  unfold r4Common
  rw [r4AllowedA_mod k hk,r4AllowedB_mod k hk]

private def r4BlockA (i : ℕ) : PowerSeries ℤ :=
  r4H (8+75*i) * r4H (67+75*i)

private def r4BlockB (i : ℕ) : PowerSeries ℤ :=
  r4H (17+75*i) * r4H (58+75*i)

private theorem r4BlockA_stable : r4hStable r4BlockA := by
  intro i
  have h := r4hLow_mul (r4H_low i (8+75*i) (by omega))
    (r4H_low i (67+75*i) (by omega))
  simpa [r4BlockA] using h

private theorem r4BlockB_stable : r4hStable r4BlockB := by
  intro i
  have h := r4hLow_mul (r4H_low i (17+75*i) (by omega))
    (r4H_low i (58+75*i) (by omega))
  simpa [r4BlockB] using h

private theorem r4BlockA_nn (i : ℕ) : r4NN (r4BlockA i) :=
  r4NN_mul (r4H_nonneg _) (r4H_nonneg _)

private theorem r4BlockB_nn (i : ℕ) : r4NN (r4BlockB i) :=
  r4NN_mul (r4H_nonneg _) (r4H_nonneg _)

private theorem r4G_factorA :
    r4hG ℤ r4hAllowedA = r4hG ℤ r4Common * r4hProd r4BlockA := by
  have h : r4hG ℤ r4hAllowedA =
      r4hG ℤ (fun k => r4Common k ∨ (r4hAP 8 75 k ∨ r4hAP 67 75 k)) := by
    apply r4hG_congr
    intro k hk
    rw [r4AllowedA_mod k hk,r4Common_mod k hk,
      r4AP_mod 8 75 k (by decide) (by decide) hk,
      r4AP_mod 67 75 k (by decide) (by decide) hk]
    norm_num <;> omega
  rw [h,r4hG_union ℤ _ _ (by
    intro k hk
    rw [r4Common_mod k hk,r4AP_mod 8 75 k (by decide) (by decide) hk,
      r4AP_mod 67 75 k (by decide) (by decide) hk]
    norm_num <;> omega),
    r4hG_union ℤ _ _ (by
      intro k hk
      rw [r4AP_mod 8 75 k (by decide) (by decide) hk,
        r4AP_mod 67 75 k (by decide) (by decide) hk]
      norm_num <;> omega),
    r4G_ap 8 (by decide) (by decide),r4G_ap 67 (by decide) (by decide)]
  rw [← r4hProd_mul _ _
    (fun i => r4H_low i (8+75*i) (by omega))
    (fun i => r4H_low i (67+75*i) (by omega))]
  rfl

private theorem r4G_factorB :
    r4hG ℤ r4hAllowedB = r4hG ℤ r4Common * r4hProd r4BlockB := by
  have h : r4hG ℤ r4hAllowedB =
      r4hG ℤ (fun k => r4Common k ∨ (r4hAP 17 75 k ∨ r4hAP 58 75 k)) := by
    apply r4hG_congr
    intro k hk
    rw [r4AllowedB_mod k hk,r4Common_mod k hk,
      r4AP_mod 17 75 k (by decide) (by decide) hk,
      r4AP_mod 58 75 k (by decide) (by decide) hk]
    norm_num <;> omega
  rw [h,r4hG_union ℤ _ _ (by
    intro k hk
    rw [r4Common_mod k hk,r4AP_mod 17 75 k (by decide) (by decide) hk,
      r4AP_mod 58 75 k (by decide) (by decide) hk]
    norm_num <;> omega),
    r4hG_union ℤ _ _ (by
      intro k hk
      rw [r4AP_mod 17 75 k (by decide) (by decide) hk,
        r4AP_mod 58 75 k (by decide) (by decide) hk]
      norm_num <;> omega),
    r4G_ap 17 (by decide) (by decide),r4G_ap 58 (by decide) (by decide)]
  rw [← r4hProd_mul _ _
    (fun i => r4H_low i (17+75*i) (by omega))
    (fun i => r4H_low i (58+75*i) (by omega))]
  rfl

private def r4Delta : PowerSeries ℤ := (1-X^9)*(1-X^50)

private theorem r4Common_cancel :
    r4hG ℤ r4Common * r4Delta = r4hG ℤ (fun k => (r4Common k ∧ k≠9) ∧ k≠50) := by
  have h9 : r4Common 9 := by rw [r4Common_mod 9 (by decide)]; decide
  have h50 : r4Common 50 := by rw [r4Common_mod 50 (by decide)]; decide
  unfold r4Delta
  rw [← mul_assoc,r4G_remove_mul r4Common 9 (by decide) h9,
    r4G_remove_mul (fun k => r4Common k ∧ k≠9) 50 (by decide) ⟨h50,by decide⟩]

private theorem r4Block_difference (i : ℕ) :
    r4BlockA i - r4BlockB i =
      r4Delta * (X^(8+75*i) * r4BlockA i * r4BlockB i) := by
  let a := 8+75*i
  let b := 67+75*i
  let c := 17+75*i
  let d := 58+75*i
  let A := r4BlockA i
  let B := r4BlockB i
  have ha : A * ((1-X^a)*(1-X^b)) = 1 := by
    change (r4H a*r4H b)*((1-X^a)*(1-X^b))=1
    calc
      _ = (r4H a*(1-X^a))*(r4H b*(1-X^b)) := by ring
      _ = _ := by rw [r4H_inv a (by dsimp [a]; omega),r4H_inv b (by dsimp [b]; omega),mul_one]
  have hb : B * ((1-X^c)*(1-X^d)) = 1 := by
    change (r4H c*r4H d)*((1-X^c)*(1-X^d))=1
    calc
      _ = (r4H c*(1-X^c))*(r4H d*(1-X^d)) := by ring
      _ = _ := by rw [r4H_inv c (by dsimp [c]; omega),r4H_inv d (by dsimp [d]; omega),mul_one]
  have he : (1-X^c)*(1-X^d) - (1-X^a)*(1-X^b) =
      r4Delta * (X:PowerSeries ℤ)^a := by
    have hc : c=a+9 := by dsimp [a,c]; omega
    have hd : d=a+50 := by dsimp [a,d]; omega
    have hbb : b=a+9+50 := by dsimp [a,b]; omega
    rw [hc,hd,hbb,r4Delta]
    simp only [pow_add]
    ring
  change A-B=r4Delta*(X^a*A*B)
  calc
    _ = A*(B*((1-X^c)*(1-X^d))) - B*(A*((1-X^a)*(1-X^b))) := by
      rw [ha,hb,mul_one,mul_one]
    _ = A*B*((1-X^c)*(1-X^d)-(1-X^a)*(1-X^b)) := by ring
    _ = _ := by rw [he]; ring

private theorem r4Partial_difference (N : ℕ) :
    ∃ D : PowerSeries ℤ, r4NN D ∧
      (∏ i ∈ Finset.range N, r4BlockA i) - (∏ i ∈ Finset.range N, r4BlockB i) =
        r4Delta*D := by
  induction N with
  | zero =>
    exact ⟨0,fun d => by simp,by simp⟩
  | succ N ih =>
    obtain ⟨D,hD,he⟩ := ih
    let A := ∏ i ∈ Finset.range N, r4BlockA i
    let B := ∏ i ∈ Finset.range N, r4BlockB i
    let Z : PowerSeries ℤ := X^(8+75*N)*r4BlockA N*r4BlockB N
    have hZ : r4NN Z :=
      r4NN_mul (r4NN_mul (r4NN_X _) (r4BlockA_nn N)) (r4BlockB_nn N)
    refine ⟨D*r4BlockA N+B*Z, r4NN_add (r4NN_mul hD (r4BlockA_nn N))
      (r4NN_mul (r4NN_partial r4BlockB r4BlockB_nn N) hZ), ?_⟩
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change A*r4BlockA N-B*r4BlockB N = _
    change A-B=r4Delta*D at he
    calc
      _ = (A-B)*r4BlockA N+B*(r4BlockA N-r4BlockB N) := by ring
      _ = _ := by rw [he,r4Block_difference]; dsimp [Z]; ring

private theorem r4G_dominates : r4NN (r4hG ℤ r4hAllowedA-r4hG ℤ r4hAllowedB) := by
  intro d
  rw [r4G_factorA,r4G_factorB]
  let C := r4hG ℤ r4Common
  have hC : r4hLow d C C := fun _ _ => rfl
  have ha := r4hLow_mul hC (r4Prod_low r4BlockA r4BlockA_stable d) d le_rfl
  have hb := r4hLow_mul hC (r4Prod_low r4BlockB r4BlockB_stable d) d le_rfl
  change 0 ≤ (C*r4hProd r4BlockA-C*r4hProd r4BlockB).coeff d
  rw [map_sub,ha,hb,← map_sub,← mul_sub]
  obtain ⟨D,hD,he⟩ := r4Partial_difference d
  rw [he,← mul_assoc]
  change 0 ≤ (r4hG ℤ r4Common*r4Delta*D).coeff d
  rw [r4Common_cancel]
  exact r4NN_mul (fun j => r4G_nonneg _ j) hD d

private theorem r4G_strict (d : ℕ) :
    1 ≤ (r4hG ℤ r4hAllowedA-X^3*r4hG ℤ r4hAllowedB).coeff d := by
  have h3 : r4hAllowedB 3 := by rw [r4AllowedB_mod 3 (by decide)]; decide
  have h1 : r4hAllowedB 1 := by rw [r4AllowedB_mod 1 (by decide)]; decide
  have hs : 1 ≤ (r4hG ℤ r4hAllowedB*(1-X^3)).coeff d := by
    rw [r4G_remove_mul r4hAllowedB 3 (by decide) h3]
    exact r4G_pos _ ⟨h1,by decide⟩ d
  have hn := r4G_dominates d
  rw [show r4hG ℤ r4hAllowedA-X^3*r4hG ℤ r4hAllowedB =
      (r4hG ℤ r4hAllowedA-r4hG ℤ r4hAllowedB)+r4hG ℤ r4hAllowedB*(1-X^3) by ring,
    map_add]
  omega


end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.Pending.JTPFormalPSPentagonal
theorem RamanujanLostNotebook.PartI.corollary_4_2_1_h (n : ℕ) (hne0 : n ≠ 0) (hne1 : n ≠ 1) :
    ch04V (5 * n + 4) < 0 := by
  have hn : 2 ≤ n := by omega
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  let P : PowerSeries ℤ := r4hG ℤ r4hAllowedA-X^3*r4hG ℤ r4hAllowedB
  have he : r4hSection4 (r4hC ℂ) = PowerSeries.map f (-(X^2*P)) := by
    simp only [P,map_neg,map_mul,map_pow,map_sub,PowerSeries.map_X,r4hG_map]
    exact r4hC_section4
  have hc := congrArg (fun p : PowerSeries ℂ => p.coeff n) he
  simp only [r4hSection4, PowerSeries.coeff_mk] at hc
  rw [← hmap,PowerSeries.coeff_map,PowerSeries.coeff_map] at hc
  have hh : (r4hC ℤ).coeff (5*n+4) = (-(X^2*P)).coeff n := by
    change (((r4hC ℤ).coeff (5*n+4):ℤ):ℂ) = (((-(X^2*P)).coeff n:ℤ):ℂ) at hc
    exact_mod_cast hc
  rw [r4hV_coeff,hh,map_neg,PowerSeries.coeff_X_pow_mul',if_pos hn]
  have hp : 1 ≤ P.coeff (n-2) := r4G_strict (n-2)
  omega
end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_2_e`

Title: Five-section v coefficients, residue 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.2, p. 109, eq. (4.2.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-4 theta series. -/
lemma r4E_58_17 (n : ℤ) : (r4hE 58 17 0 n : ℤ) = (75*n^2 + 41*n) / 2 := by
  have h := r4hE2 58 17 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-4 theta series, second summand. -/
lemma r4E_67_8 (n : ℤ) : (r4hE 67 8 0 n : ℤ) = (75*n^2 + 59*n) / 2 := by
  have h := r4hE2 67 8 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_58_17 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 41 0 q n = RNotes.ramanujanThetaTerm (-(q^58)) (-(q^17)) n := by
  have hA : -(q^58) = (-1 : ℂ) * q^58 := by ring
  have hB : -(q^17) = (-1 : ℂ) * q^17 := by ring
  have hexp : ((75*n^2 + 41*n + 0) / 2).toNat =
      58 * RNotes.thetaForwardExponent n + 17 * RNotes.thetaBackwardExponent n := by
    rw [show 58 * RNotes.thetaForwardExponent n + 17 * RNotes.thetaBackwardExponent n =
        r4hE 58 17 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 41*n + 0) / 2 := by
      rw [show 75*n^2 + 41*n + 0 = 75*n^2 + 41*n by ring, ← r4E_58_17 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 41*n + 0 = 75*n^2 + 41*n by ring]
    exact (r4E_58_17 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_67_8 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 59 0 q n = RNotes.ramanujanThetaTerm (-(q^67)) (-(q^8)) n := by
  have hA : -(q^67) = (-1 : ℂ) * q^67 := by ring
  have hB : -(q^8) = (-1 : ℂ) * q^8 := by ring
  have hexp : ((75*n^2 + 59*n + 0) / 2).toNat =
      67 * RNotes.thetaForwardExponent n + 8 * RNotes.thetaBackwardExponent n := by
    rw [show 67 * RNotes.thetaForwardExponent n + 8 * RNotes.thetaBackwardExponent n =
        r4hE 67 8 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 59*n + 0) / 2 := by
      rw [show 75*n^2 + 59*n + 0 = 75*n^2 + 59*n by ring, ← r4E_67_8 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 59*n + 0 = 75*n^2 + 59*n by ring]
    exact (r4E_67_8 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Swapping the two theta parameters. -/
lemma ramanujanTheta_swap (a b : ℂ) :
    RNotes.ramanujanTheta a b = RNotes.ramanujanTheta b a := by
  unfold RNotes.ramanujanTheta
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => RNotes.ramanujanThetaTerm a b n)]
  exact tsum_congr (fun n => RNotes.ramanujanThetaTerm_swap_neg a b n)

private theorem r4Eval_neg_e {p : PowerSeries ℂ} {q z : ℂ}
    (h : r4hEval p q z) : r4hEval (-p) q (-z) := by
  unfold r4hEval at h ⊢
  simpa [neg_mul] using h.neg

private theorem r4P_all_eq_eulerPS_e :
    r4hP ℂ (fun _ => True) = qPochInfPS ℂ := by
  apply r4hEval_unique _ _ (fun q => RNotes.eulerFunction q)
  · intro q hq
    simpa only [r4hA_all] using r4hP_eval (fun _ => True) q hq
  · intro q hq
    have h :=
      RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_qPochInfPS q
        (by linarith : ‖q‖ < 1)
    rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
    simpa only [r4hEval, RNotes.eulerFunction] using h

private theorem r4G_all_eq_partition_e :
    r4hG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4hG ℂ (fun _ => True) = 1 := by
    simpa only [r4P_all_eq_eulerPS_e] using r4hPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4hG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

private theorem r4Partition_eval_e (q : ℂ) (hq : ‖q‖ < 1) :
    r4hEval (partitionGenFun ℂ) q (1 / eulerF q) := by
  have h :=
    RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_partitionGenFun q hq
  rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
  simpa only [r4hEval,eulerF,qPochInf,RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor] using h

private theorem r4Section4_coeff_e (n : ℕ) :
    (r4hSection4 (r4hC ℂ)).coeff n = (ch04V (5*n+4) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  simp only [r4hSection4,PowerSeries.coeff_mk]
  rw [← hmap,PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff (5*n+4)).symm

/-- Residue-4 section as (theta numerators) × partition series. -/
private theorem r4Section4_eq_e :
    r4hSection4 (r4hC ℂ) =
      (r4hT 8 67 5 + -r4hT 17 58 2) * partitionGenFun ℂ := by
  have hA : r4hT 17 58 0 * r4hG ℂ (fun _ => True) = r4hG ℂ r4hAllowedA := by
    rw [r4hT_triple 17 58 75 (by decide) (by decide) (by decide) (by decide)]
    exact r4hP_G_complement ℂ _
  have hB : r4hT 8 67 0 * r4hG ℂ (fun _ => True) = r4hG ℂ r4hAllowedB := by
    rw [r4hT_triple 8 67 75 (by decide) (by decide) (by decide) (by decide)]
    exact r4hP_G_complement ℂ _
  rw [r4hC_section4, ← hA, ← hB, r4hT_shift 8 67 5, r4hT_shift 17 58 2,
    r4G_all_eq_partition_e]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
theorem RamanujanLostNotebook.PartI.entry_4_2_2_e (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (41) 0 q) ∧ Summable (ch04AlternatingTerm 75 (59) 0 q) ∧
    HasSum (fun n : ℕ => (ch04V (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 2 * ((∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) - q ^ 3 * (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq41 : ‖(-(q^58)) * (-(q^17))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq59 : ‖(-(q^67)) * (-(q^8))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs41 : Summable (ch04AlternatingTerm 75 (41) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^58)) (-(q^17)) hq41).congr
      (fun n => (ch04AlternatingTerm_58_17 q n).symm)
  have hs59 : Summable (ch04AlternatingTerm 75 (59) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^67)) (-(q^8)) hq59).congr
      (fun n => (ch04AlternatingTerm_67_8 q n).symm)
  have htheta41 : (∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) =
      RNotes.ramanujanTheta (-(q^17)) (-(q^58)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^58)) (-(q^17)) n from
      tsum_congr (fun n => ch04AlternatingTerm_58_17 q n)]
    exact ramanujanTheta_swap (-(q^58)) (-(q^17))
  have htheta59 : (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n) =
      RNotes.ramanujanTheta (-(q^8)) (-(q^67)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^67)) (-(q^8)) n from
      tsum_congr (fun n => ch04AlternatingTerm_67_8 q n)]
    exact ramanujanTheta_swap (-(q^67)) (-(q^8))
  have hhas : HasSum (fun n : ℕ => (ch04V (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 2 * ((RNotes.ramanujanTheta (-(q^17)) (-(q^58))) -
        q ^ 3 * (RNotes.ramanujanTheta (-(q^8)) (-(q^67)))) / eulerF q)) := by
    have hA2 := r4hT_eval 17 58 2 (by decide) (by decide) q hq
    have hB5 := r4hT_eval 8 67 5 (by decide) (by decide) q hq
    have hprod := r4hEval_mul (r4hEval_add hB5 (r4Eval_neg_e hA2)) (r4Partition_eval_e q hq)
    rw [← r4Section4_eq_e] at hprod
    unfold r4hEval at hprod
    simp only [r4Section4_coeff_e] at hprod
    have hval :
        (q^5 * RNotes.ramanujanTheta (-(q^8)) (-(q^67)) +
            -(q^2 * RNotes.ramanujanTheta (-(q^17)) (-(q^58)))) * (1 / eulerF q) =
          -(q ^ 2 * ((RNotes.ramanujanTheta (-(q^17)) (-(q^58))) -
            q ^ 3 * (RNotes.ramanujanTheta (-(q^8)) (-(q^67)))) / eulerF q) := by
      ring
    rw [hval] at hprod
    exact hprod
  exact ⟨heuler, hs41, hs59, by rw [htheta41, htheta59]; exact hhas⟩

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_3`

Title: Bilateral theta expansion of 1/C.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.3, p. 112.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-! ## Theta exponent arithmetic -/

private lemma e423_two_mul_thetaForwardInteger (n : ℤ) :
    2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
  unfold RNotes.thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private lemma e423_two_mul_thetaBackwardInteger (n : ℤ) :
    2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
  unfold RNotes.thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

private lemma e423_thetaInteger_sum (n : ℤ) :
    RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n = n ^ 2 := by
  nlinarith [e423_two_mul_thetaForwardInteger n, e423_two_mul_thetaBackwardInteger n]

private lemma e423_thetaInteger_diff (n : ℤ) :
    RNotes.thetaForwardInteger n - RNotes.thetaBackwardInteger n = n := by
  nlinarith [e423_two_mul_thetaForwardInteger n, e423_two_mul_thetaBackwardInteger n]

/-! ## Normal forms for theta terms -/

private lemma e423_theta_inv_normal (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16) n =
      (-1 : ℂ) ^ (n ^ 2) * q ^ (-RNotes.thetaForwardInteger n + 16 * RNotes.thetaBackwardInteger n) := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [RNotes.ramanujanThetaTerm]
  rw [← zpow_natCast (-q⁻¹) (RNotes.thetaForwardExponent n),
      RNotes.thetaForwardExponent_cast,
      ← zpow_natCast (-q^16) (RNotes.thetaBackwardExponent n),
      RNotes.thetaBackwardExponent_cast]
  rw [show (-q⁻¹ : ℂ) = (-1 : ℂ) * q⁻¹ by ring,
      show (-q^16 : ℂ) = (-1 : ℂ) * q^16 by ring]
  simp only [mul_zpow]
  rw [inv_zpow]
  have hq16 : (q^16 : ℂ) ^ RNotes.thetaBackwardInteger n =
      q ^ ((16 : ℤ) * RNotes.thetaBackwardInteger n) := by
    rw [show (q^16 : ℂ) = q ^ (16 : ℤ) by simp]
    simpa using (zpow_mul q (16 : ℤ) (RNotes.thetaBackwardInteger n)).symm
  rw [hq16]
  calc
    _ = ((-1 : ℂ) ^ RNotes.thetaForwardInteger n *
          (-1 : ℂ) ^ RNotes.thetaBackwardInteger n) *
        (q ^ (-RNotes.thetaForwardInteger n) *
          q ^ ((16 : ℤ) * RNotes.thetaBackwardInteger n)) := by
      rw [zpow_neg]
      ring
    _ = (-1 : ℂ) ^ (RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) *
        q ^ (-RNotes.thetaForwardInteger n + (16 : ℤ) * RNotes.thetaBackwardInteger n) := by
      rw [← zpow_add₀ hm1, ← zpow_add₀ hq0]
    _ = _ := by rw [e423_thetaInteger_sum]

private lemma e423_thetaPowerTerm_normal (q : ℂ) (hq0 : q ≠ 0) (a b : ℕ) (n : ℤ) :
    RNotes.ramanujanThetaTerm (-(q ^ a)) (-(q ^ b)) n =
      (-1 : ℂ) ^ (n ^ 2) *
        q ^ ((a : ℤ) * RNotes.thetaForwardInteger n +
          (b : ℤ) * RNotes.thetaBackwardInteger n) := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [RNotes.ramanujanThetaTerm]
  rw [← zpow_natCast (-(q ^ a)) (RNotes.thetaForwardExponent n),
      RNotes.thetaForwardExponent_cast,
      ← zpow_natCast (-(q ^ b)) (RNotes.thetaBackwardExponent n),
      RNotes.thetaBackwardExponent_cast]
  rw [show (-(q ^ a) : ℂ) = (-1 : ℂ) * q ^ a by ring,
      show (-(q ^ b) : ℂ) = (-1 : ℂ) * q ^ b by ring]
  simp only [mul_zpow]
  have hqa : (q ^ a : ℂ) ^ RNotes.thetaForwardInteger n =
      q ^ ((a : ℤ) * RNotes.thetaForwardInteger n) := by
    rw [show (q ^ a : ℂ) = q ^ (a : ℤ) by simp]
    simpa using (zpow_mul q (a : ℤ) (RNotes.thetaForwardInteger n)).symm
  have hqb : (q ^ b : ℂ) ^ RNotes.thetaBackwardInteger n =
      q ^ ((b : ℤ) * RNotes.thetaBackwardInteger n) := by
    rw [show (q ^ b : ℂ) = q ^ (b : ℤ) by simp]
    simpa using (zpow_mul q (b : ℤ) (RNotes.thetaBackwardInteger n)).symm
  rw [hqa, hqb]
  calc
    _ = ((-1 : ℂ) ^ RNotes.thetaForwardInteger n *
          (-1 : ℂ) ^ RNotes.thetaBackwardInteger n) *
        (q ^ ((a : ℤ) * RNotes.thetaForwardInteger n) *
          q ^ ((b : ℤ) * RNotes.thetaBackwardInteger n)) := by ring
    _ = (-1 : ℂ) ^ (RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) *
        q ^ ((a : ℤ) * RNotes.thetaForwardInteger n +
          (b : ℤ) * RNotes.thetaBackwardInteger n) := by
      rw [← zpow_add₀ hm1, ← zpow_add₀ hq0]
    _ = _ := by rw [e423_thetaInteger_sum]

/-! ## Termwise identifications -/

private lemma e423_E1 (n : ℤ) : (r4hE 4 11 0 n : ℤ) = (15*n^2 - 7*n) / 2 := by
  have h := r4hE2 4 11 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

private lemma e423_E2 (n : ℤ) : (r4hE 14 1 0 n : ℤ) = (15*n^2 + 13*n) / 2 := by
  have h := r4hE2 14 1 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

private lemma e423_term1 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 15 (-7) 0 q n = RNotes.ramanujanThetaTerm (-(q^4)) (-(q^11)) n := by
  have hA : -(q^4) = (-1 : ℂ) * q^4 := by ring
  have hB : -(q^11) = (-1 : ℂ) * q^11 := by ring
  have hexp : ((15*n^2 + (-7)*n + 0) / 2).toNat =
      4 * RNotes.thetaForwardExponent n + 11 * RNotes.thetaBackwardExponent n := by
    rw [show 4 * RNotes.thetaForwardExponent n + 11 * RNotes.thetaBackwardExponent n =
        r4hE 4 11 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (15*n^2 + (-7)*n + 0) / 2 := by
      rw [show 15*n^2 + (-7)*n + 0 = 15*n^2 - 7*n by ring, ← e423_E1 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 15*n^2 + (-7)*n + 0 = 15*n^2 - 7*n by ring]
    exact (e423_E1 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

private lemma e423_term2 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 15 (13) 0 q n = RNotes.ramanujanThetaTerm (-(q^14)) (-q) n := by
  have hA : -(q^14) = (-1 : ℂ) * q^14 := by ring
  have hB : (-q : ℂ) = (-1 : ℂ) * q := by ring
  have hexp : ((15*n^2 + 13*n + 0) / 2).toNat =
      14 * RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n := by
    rw [show 14 * RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n =
        r4hE 14 1 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (15*n^2 + 13*n + 0) / 2 := by
      rw [show 15*n^2 + 13*n + 0 = 15*n^2 + 13*n by ring, ← e423_E2 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 15*n^2 + 13*n + 0 = 15*n^2 + 13*n by ring]
    exact (e423_E2 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-! ## The shift identity -/

private lemma e423_thetaForwardInteger_add_one (n : ℤ) :
    RNotes.thetaForwardInteger (n + 1) = RNotes.thetaForwardInteger n + n + 1 := by
  nlinarith [e423_two_mul_thetaForwardInteger (n + 1), e423_two_mul_thetaForwardInteger n]

private lemma e423_thetaBackwardInteger_add_one (n : ℤ) :
    RNotes.thetaBackwardInteger (n + 1) = RNotes.thetaForwardInteger n := by
  nlinarith [e423_two_mul_thetaBackwardInteger (n + 1), e423_two_mul_thetaForwardInteger n]

private lemma e423_term_shift (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    q^2 * RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16) (n + 1) =
      -q * RNotes.ramanujanThetaTerm (-(q^14)) (-q) n := by
  rw [e423_theta_inv_normal q hq0 (n+1)]
  have hterm : RNotes.ramanujanThetaTerm (-(q^14)) (-q) n =
      (-1 : ℂ) ^ (n^2) *
        q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) := by
    rw [show (-q : ℂ) = -(q^1) by rw [pow_one]]
    rw [e423_thetaPowerTerm_normal q hq0 14 1 n]
    norm_num
  rw [hterm]
  have hsign : (-1 : ℂ) ^ ((n+1)^2) = -((-1 : ℂ) ^ (n^2)) := by
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring,
        zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    have hodd : (-1 : ℂ) ^ (2*n+1) = -1 := by
      rw [← Int.cast_negOnePow ℂ (2*n+1)]
      congr 1
      rw [Int.negOnePow_two_mul_add_one]
      norm_num
    rw [hodd]
    ring
  have hqexp : (2 : ℤ) + (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1))
      = 1 + (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) := by
    rw [e423_thetaForwardInteger_add_one, e423_thetaBackwardInteger_add_one]
    have hdiff : RNotes.thetaForwardInteger n - RNotes.thetaBackwardInteger n = n :=
      e423_thetaInteger_diff n
    omega
  rw [hsign]
  have hqA : q^2 * q ^ (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1))
      = q * q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) := by
    have hq2 : (q : ℂ)^2 = q ^ (2:ℤ) := (zpow_natCast q 2).symm
    calc
      q^2 * q ^ (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1))
          = q^(2:ℤ) * q ^ (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1)) := by
            rw [hq2]
      _ = q ^ ((2:ℤ) + (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1))) := by
            rw [← zpow_add₀ hq0]
      _ = q ^ (1 + (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n)) := by
            rw [hqexp]
      _ = q^(1:ℤ) * q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) := by
            rw [zpow_add₀ hq0]
      _ = q * q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n) := by
            rw [zpow_one]
  rw [show q^2 * (-((-1 : ℂ) ^ (n^2)) *
        q ^ (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1)))
      = -((-1 : ℂ) ^ (n^2)) *
        (q^2 * q ^ (-RNotes.thetaForwardInteger (n+1) + 16 * RNotes.thetaBackwardInteger (n+1))) by ring]
  rw [show -q * ((-1 : ℂ) ^ (n^2) *
        q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n))
      = -((-1 : ℂ) ^ (n^2)) *
        (q * q ^ (14 * RNotes.thetaForwardInteger n + RNotes.thetaBackwardInteger n)) by ring]
  rw [hqA]

private lemma e423_shift (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q^2 * RNotes.ramanujanTheta (-q⁻¹) (-q^16) =
      -q * RNotes.ramanujanTheta (-(q^14)) (-q) := by
  have hs1 : Summable (RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16)) := by
    apply RNotes.thetaSummable_of_norm_mul_lt_one
    have h : (-q⁻¹) * (-q^16) = q^15 := by
      field_simp [hq0]
    rw [h, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs2 : Summable (RNotes.ramanujanThetaTerm (-(q^14)) (-q)) := by
    apply RNotes.thetaSummable_of_norm_mul_lt_one
    have h : (-(q^14)) * (-q) = q^15 := by
      ring
    rw [h, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold RNotes.ramanujanTheta
  calc
    q^2 * (∑' n : ℤ, RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16) n)
        = ∑' n : ℤ, q^2 * RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16) n := by
          rw [tsum_mul_left]
    _ = ∑' n : ℤ, q^2 * RNotes.ramanujanThetaTerm (-q⁻¹) (-q^16) (n + 1) := by
          rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
          simp
    _ = ∑' n : ℤ, -q * RNotes.ramanujanThetaTerm (-(q^14)) (-q) n := by
          exact tsum_congr (fun n => e423_term_shift q hq0 n)
    _ = -q * (∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^14)) (-q) n) := by
          rw [← tsum_mul_left]

/-! ## The quintuple theta identity -/

private lemma e423_quint (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (RNotes.ramanujanTheta (-(q^4)) (-(q^11)) - q * RNotes.ramanujanTheta (-(q^14)) (-q)) *
        RNotes.ramanujanTheta (-(q^2)) (-(q^3)) =
      RNotes.ramanujanTheta (-q) (-(q^4)) * eulerF (q^5) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsource : RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain (q⁻¹) (q^2) := by
    rw [RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain]
    rw [show q⁻¹ * (q^2)^3 = q^5 by field_simp [hq0]]
    exact hq5
  have hcross := RNotes.PartI.Chapter01.Entry_1_2_1.crossMultiplied (q⁻¹) (q^2) hsource
  have hlhs : RNotes.PartI.Chapter01.Entry_1_2_1.lhs (q⁻¹) (q^2) =
      RNotes.ramanujanTheta (-(q^4)) (-(q^11)) +
        q^2 * RNotes.ramanujanTheta (-q⁻¹) (-(q^16)) := by
    rw [RNotes.PartI.Chapter01.Entry_1_2_1.lhs]
    have h1 : (q⁻¹)^2 * (q^2)^3 = q^4 := by field_simp [hq0]
    have h2 : q⁻¹ * (q^2)^6 = q^11 := by field_simp [hq0]
    have h3 : (q⁻¹)^2 * (q^2)^9 = q^16 := by field_simp [hq0]
    rw [h1, h2, h3]
  have hden : RNotes.PartI.Chapter01.Entry_1_2_1.denominator (q⁻¹) (q^2) =
      RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
    rw [RNotes.PartI.Chapter01.Entry_1_2_1.denominator]
    have h : q⁻¹ * (q^2)^2 = q^3 := by field_simp [hq0]
    rw [h]
  have hnum : RNotes.PartI.Chapter01.Entry_1_2_1.numerator (q⁻¹) (q^2) =
      RNotes.ramanujanTheta (-(q^4)) (-q) * eulerF (q^5) := by
    rw [RNotes.PartI.Chapter01.Entry_1_2_1.numerator]
    have h1 : (q^2)^2 = q^4 := by ring
    have h2 : q⁻¹ * q^2 = q := by field_simp [hq0]
    have h3 : q⁻¹ * (q^2)^3 = q^5 := by field_simp [hq0]
    rw [h1, h2, h3]
    rw [eulerF, qPochInf_eq_qPochhammerInfinity, RNotes.eulerFunction]
  rw [RNotes.PartI.Chapter01.Entry_1_2_1.crossMultipliedStatement] at hcross
  rw [hlhs, hden, hnum, e423_shift q hq hq0] at hcross
  have hswap : RNotes.ramanujanTheta (-(q^4)) (-q) = RNotes.ramanujanTheta (-q) (-(q^4)) :=
    ramanujanTheta_swap _ _
  rw [hswap] at hcross
  simpa only [sub_eq_add_neg, neg_mul] using hcross

/-! ## The product formula for 1/C -/

private lemma e423_C (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1 / ch04C q = RNotes.ramanujanTheta (-q) (-(q^4)) /
      RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5 : ‖q^5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hprod1 : RNotes.ramanujanTheta (-q) (-(q^4)) =
      RNotes.qPochhammerInfinity q (q^5) * RNotes.qPochhammerInfinity (q^4) (q^5) *
        RNotes.qPochhammerInfinity (q^5) (q^5) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-q) (-(q^4))
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
      (by rw [neg_mul_neg, show q * q^4 = q^5 by ring]; exact hq5)]
    rw [RNotes.ramanujanThetaProduct]
    ring_nf
  have hprod2 : RNotes.ramanujanTheta (-(q^2)) (-(q^3)) =
      RNotes.qPochhammerInfinity (q^2) (q^5) * RNotes.qPochhammerInfinity (q^3) (q^5) *
        RNotes.qPochhammerInfinity (q^5) (q^5) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-(q^2)) (-(q^3))
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
      (by rw [neg_mul_neg, show q^2 * q^3 = q^5 by ring]; exact hq5)]
    rw [RNotes.ramanujanThetaProduct]
    ring_nf
  rw [ch04C, qPochInf_eq_qPochhammerInfinity, qPochInf_eq_qPochhammerInfinity,
    qPochInf_eq_qPochhammerInfinity, qPochInf_eq_qPochhammerInfinity, hprod1, hprod2]
  have hE : RNotes.qPochhammerInfinity (q^5) (q^5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^5) (q^5) hq5 hq5
  field_simp [hE]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 5) ≠ 0 ∧ ch04C q ≠ 0 ∧
    Summable (ch04AlternatingTerm 15 (-7) 0 q) ∧ Summable (ch04AlternatingTerm 15 (13) 0 q) ∧
    1 / ch04C q = ((∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) - q * (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 q n)) / eulerF (q ^ 5) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hqPoch : ∀ a : ℂ, qPochInf a 0 = 1 - a := by
      intro a
      rw [qPochInf, tprod_eq_mulSingle (f := fun k : ℕ => (1 - a * 0^k)) 0]
      · simp
      · intro k hk
        simp
        exact Or.inr hk
    have heuler0 : eulerF 0 = 1 := by
      rw [eulerF, hqPoch]
      norm_num
    have hC0 : ch04C 0 = 1 := by
      rw [ch04C]
      simp [hqPoch]
    have hexp1 : ∀ n : ℤ, n ≠ 0 → (0:ℤ) < (15*n^2 + (-7)*n + 0) / 2 := by
      intro n hn
      have h : (2:ℤ) ≤ 15*n^2 + (-7)*n := by
        rcases lt_or_gt_of_ne hn with hneg | hpos
        · nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n+1 : ℤ)]
        · nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n-1 : ℤ)]
      omega
    have hexp2 : ∀ n : ℤ, n ≠ 0 → (0:ℤ) < (15*n^2 + 13*n + 0) / 2 := by
      intro n hn
      have h : (2:ℤ) ≤ 15*n^2 + 13*n := by
        rcases lt_or_gt_of_ne hn with hneg | hpos
        · nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n+1 : ℤ)]
        · nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n-1 : ℤ)]
      omega
    have hterm1 : ∀ n : ℤ, n ≠ 0 → ch04AlternatingTerm 15 (-7) 0 0 n = 0 := by
      intro n hn
      rw [ch04AlternatingTerm]
      have htoNat : ((15*n^2 + (-7)*n + 0)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr (hexp1 n hn))
      rw [zero_pow htoNat, mul_zero]
    have hterm2 : ∀ n : ℤ, n ≠ 0 → ch04AlternatingTerm 15 (13) 0 0 n = 0 := by
      intro n hn
      rw [ch04AlternatingTerm]
      have htoNat : ((15*n^2 + 13*n + 0)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr (hexp2 n hn))
      rw [zero_pow htoNat, mul_zero]
    have hsum1 : (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 0 n) = 1 := by
      rw [tsum_eq_single 0]
      · simp [ch04AlternatingTerm]
      · exact hterm1
    have hsum2 : (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 0 n) = 1 := by
      rw [tsum_eq_single 0]
      · simp [ch04AlternatingTerm]
      · exact hterm2
    have hS1 : Summable (ch04AlternatingTerm 15 (-7) 0 0) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm1 n (by simpa using hn))
    have hS2 : Summable (ch04AlternatingTerm 15 (13) 0 0) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm2 n (by simpa using hn))
    refine ⟨?_, ?_, hS1, hS2, ?_⟩
    · rw [show (0:ℂ)^5 = 0 by norm_num, heuler0]; norm_num
    · rw [hC0]; norm_num
    · rw [hsum1, hsum2, show (0:ℂ)^5 = 0 by norm_num, heuler0, hC0]
      norm_num
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5 : ‖q^5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have heulerne : eulerF (q^5) ≠ 0 := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^5) (q^5) hq5 hq5
  have hCne : ch04C q ≠ 0 := by
    rw [ch04C, qPochInf_eq_qPochhammerInfinity, qPochInf_eq_qPochhammerInfinity,
      qPochInf_eq_qPochhammerInfinity, qPochInf_eq_qPochhammerInfinity]
    apply div_ne_zero
    · exact mul_ne_zero
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^5) hq2 hq5)
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^3) (q^5) hq3 hq5)
    · exact mul_ne_zero
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^5) hq hq5)
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^5) hq4 hq5)
  have hq41 : ‖(-(q^4)) * (-(q^11))‖ < 1 := by
    rw [show (-(q^4)) * (-(q^11)) = q^15 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq14 : ‖(-(q^14)) * (-q)‖ < 1 := by
    rw [show (-(q^14)) * (-q) = q^15 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum1 : Summable (ch04AlternatingTerm 15 (-7) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^4)) (-(q^11)) hq41).congr
      (fun n => (e423_term1 q n).symm)
  have hsum2 : Summable (ch04AlternatingTerm 15 (13) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^14)) (-q) hq14).congr
      (fun n => (e423_term2 q n).symm)
  have htheta1 : (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) =
      RNotes.ramanujanTheta (-(q^4)) (-(q^11)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^4)) (-(q^11)) n from
      tsum_congr (fun n => e423_term1 q n)]
    rfl
  have htheta2 : (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 q n) =
      RNotes.ramanujanTheta (-(q^14)) (-q) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^14)) (-q) n from
      tsum_congr (fun n => e423_term2 q n)]
    rfl
  have hθ3ne : RNotes.ramanujanTheta (-(q^2)) (-(q^3)) ≠ 0 := by
    rw [show RNotes.ramanujanTheta (-(q^2)) (-(q^3)) =
        RNotes.qPochhammerInfinity (q^2) (q^5) * RNotes.qPochhammerInfinity (q^3) (q^5) *
          RNotes.qPochhammerInfinity (q^5) (q^5) from by
      rw [RNotes.ramanujanTheta_eq_thetaProduct (-(q^2)) (-(q^3))
        (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
        (by rw [neg_mul_neg, ← pow_add]; exact hq5)]
      rw [RNotes.ramanujanThetaProduct]
      ring_nf]
    exact mul_ne_zero (mul_ne_zero
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^5) hq2 hq5)
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^3) (q^5) hq3 hq5))
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^5) (q^5) hq5 hq5)
  have hmain : 1 / ch04C q =
      ((∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) - q * (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 q n)) / eulerF (q ^ 5) := by
    rw [htheta1, htheta2, e423_C q hq hq0]
    rw [div_eq_div_iff hθ3ne heulerne]
    exact (e423_quint q hq hq0).symm
  exact ⟨heulerne, hCne, hsum1, hsum2, hmain⟩

