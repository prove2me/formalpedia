-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_3_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:42.125172+00:00
-- url     : https://prove2.me/submissions/a94ccfc7-dbb4-4425-90cd-3546d3ed2923

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_c5.hex_21.Def_RNotes_P2M_PartI_entry_4_3_1_a_aux
import Definitions.hex_17.hex_89.Def_RNotes_P2M_PartI_entry_4_2_4_aux
import Mathlib
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Theorems.hex_b2.hex_9c.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_f
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm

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

theorem r4G_all_eq_partition_e :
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

theorem r4Partition_eval_e (q : ℂ) (hq : ‖q‖ < 1) :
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


section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_3_1_a`

Title: Even v coefficients as a product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.1, p. 114, eq. (4.3.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries

noncomputable section

lemma thetaPhi_zero : thetaPhi (0 : ℂ) = 1 := by
  unfold thetaPhi
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    have hn' : n.natAbs ≠ 0 := by simpa using hn
    exact zero_pow (pow_ne_zero 2 hn')

lemma v43_npow (t : ℂ) (ht : ‖t‖ < 1) (j : ℕ) (hj : 0 < j) : ‖t ^ j‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by omega)

lemma v43_triple235 (k : ℕ) (hk : 0 < k) : r4hTriple 2 3 5 k ↔ ¬ r4hD k := by
  unfold r4hTriple r4hAP r4hD
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;> omega
  · intro h
    have : k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3 := by omega
    rcases this with h0 | h2 | h3
    · exact Or.inr (Or.inr ⟨k / 5 - 1, by omega⟩)
    · exact Or.inl ⟨k / 5, by omega⟩
    · exact Or.inr (Or.inl ⟨k / 5, by omega⟩)

lemma v43_P_notD : r4hP ℂ (fun k => ¬ r4hD k) = r4hT 2 3 0 := by
  rw [r4hT_triple 2 3 5 (by decide) (by decide) (by decide) (by decide)]
  exact r4hP_congr ℂ (fun k hk => (v43_triple235 k hk).symm)

lemma v43_PN_PFive : r4hP ℂ r4hN * r4hP ℂ r4hFive = r4hT 2 3 0 := by
  rw [← r4hP_union ℂ r4hN r4hFive (by intro k _; simp only [r4hN, r4hFive]; omega),
    ← v43_P_notD]
  exact r4hP_congr ℂ (fun k _ => by
    simp only [r4hN, r4hFive, r4hD]; constructor <;> intro h <;> omega)

lemma v43_GD : r4hG ℂ r4hD = r4hT 2 3 0 * r4hG ℂ (fun _ => True) := by
  rw [← v43_P_notD, r4hP_G_complement]
  exact r4hG_congr ℂ (fun k _ => not_not.symm)

lemma v43_GFive :
    r4hG ℂ r4hFive = PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True)) := by
  have h2 : r4hP ℂ r4hFive *
      PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True)) = 1 := by
    rw [r4hP_five_expand, ← map_mul, r4hPG, map_one]
  calc r4hG ℂ r4hFive
      = r4hG ℂ r4hFive * (r4hP ℂ r4hFive *
          PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True))) := by
        rw [h2, mul_one]
    _ = (r4hP ℂ r4hFive * r4hG ℂ r4hFive) *
          PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True)) := by ring
    _ = _ := by rw [r4hPG, one_mul]

lemma v43_C_eq : r4hC ℂ = r4hT 2 3 0 * r4hT 2 3 0 * r4hG ℂ (fun _ => True) *
    PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True)) := by
  have hPN : r4hP ℂ r4hN = r4hT 2 3 0 * r4hG ℂ r4hFive := by
    rw [← v43_PN_PFive, mul_assoc, r4hPG, mul_one]
  rw [r4hC, hPN, v43_GD, v43_GFive]; ring

lemma v43_coeff (n : ℕ) : (r4hC ℂ).coeff n = (ch04V n : ℂ) := by
  have hmap : PowerSeries.map (Int.castRingHom ℂ) (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC, map_mul, r4hP_map, r4hG_map]
  rw [← hmap, PowerSeries.coeff_map]
  simpa only [Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff n).symm

lemma v43_theta23 (t : ℂ) (ht : ‖t‖ < 1) :
    RNotes.ramanujanTheta (-(t ^ 2)) (-(t ^ 3)) = B43 t t := by
  have h1 : ∀ k, 0 < k → ¬ (r4hAP 2 5 k ∧ (r4hAP 3 5 k ∨ r4hAP 5 5 k)) := by
    rintro k - ⟨⟨i, hi⟩, ⟨j, hj⟩ | ⟨j, hj⟩⟩ <;> omega
  have h2 : ∀ k, 0 < k → ¬ (r4hAP 3 5 k ∧ r4hAP 5 5 k) := by
    rintro k - ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; omega
  rw [← r4hA_triple 2 3 5 (by decide) (by decide) (by decide) (by decide) t ht]
  unfold r4hTriple
  rw [r4hA_union _ _ t ht h1, r4hA_union _ _ t ht h2,
    r4hA_ap 2 5 (by decide) (by decide), r4hA_ap 3 5 (by decide) (by decide),
    r4hA_ap 5 5 (by decide) (by decide)]
  unfold B43; ring

lemma v43_A_ne (t : ℂ) (ht : ‖t‖ < 1) : A43 t t ≠ 0 := by
  have h5 := v43_npow t ht 5 (by norm_num)
  unfold A43
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ht h5
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (v43_npow t ht 4 (by norm_num)) h5
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h5 h5

lemma v43_B_ne (t : ℂ) (ht : ‖t‖ < 1) : B43 t t ≠ 0 := by
  have h5 := v43_npow t ht 5 (by norm_num)
  unfold B43
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (v43_npow t ht 2 (by norm_num)) h5
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (v43_npow t ht 3 (by norm_num)) h5
  · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h5 h5

lemma v43_euler_split (t : ℂ) (ht : ‖t‖ < 1) :
    eulerF t * eulerF (t ^ 5) = A43 t t * B43 t t := by
  have h : RNotes.qPochhammerInfinity t t =
      RNotes.qPochhammerInfinity t (t ^ 5) * RNotes.qPochhammerInfinity (t ^ 2) (t ^ 5) *
      RNotes.qPochhammerInfinity (t ^ 3) (t ^ 5) * RNotes.qPochhammerInfinity (t ^ 4) (t ^ 5) *
      RNotes.qPochhammerInfinity (t ^ 5) (t ^ 5) := by
    have h0 := p71_splitPow t ht 1 1 5 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_one] at h0
    rw [h0] <;> norm_num
  simp only [eulerF, p71_qPochInf_eq]
  rw [h]; unfold A43 B43; ring

lemma v43_value (t : ℂ) (ht : ‖t‖ < 1) :
    t ^ 0 * RNotes.ramanujanTheta (-(t ^ 2)) (-(t ^ 3)) *
      (t ^ 0 * RNotes.ramanujanTheta (-(t ^ 2)) (-(t ^ 3))) *
      (1 / eulerF t) * (1 / eulerF (t ^ 5)) = B43 t t / A43 t t := by
  have hB := v43_B_ne t ht
  rw [v43_theta23 t ht]
  calc _ = B43 t t * B43 t t / (eulerF t * eulerF (t ^ 5)) := by ring
    _ = B43 t t * B43 t t / (A43 t t * B43 t t) := by rw [v43_euler_split t ht]
    _ = _ := mul_div_mul_right _ _ hB

/-- R1+R2 core: `∑ v_n t^n = C(t) = B(t)/A(t)` on the full unit disk. -/
theorem v43_hasSum (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => (ch04V n : ℂ) * t ^ n) (B43 t t / A43 t t) := by
  have ht5 := v43_npow t ht 5 (by norm_num)
  have hT := r4hT_eval 2 3 0 (by decide) (by decide) t ht
  have hG : r4hEval (r4hG ℂ (fun _ => True)) t (1 / eulerF t) := by
    rw [r4G_all_eq_partition_e]; exact r4Partition_eval_e t ht
  have hG5 : r4hEval (PowerSeries.expand 5 (by norm_num) (r4hG ℂ (fun _ => True))) t
      (1 / eulerF (t ^ 5)) := by
    apply r4hEval_expand
    rw [r4G_all_eq_partition_e]; exact r4Partition_eval_e (t ^ 5) ht5
  have h := r4hEval_mul (r4hEval_mul (r4hEval_mul hT hT) hG) hG5
  rw [← v43_C_eq] at h
  unfold r4hEval at h
  simp only [v43_coeff] at h
  rw [v43_value t ht] at h
  exact h

lemma v43_thetaPhi_eq (x : ℂ) (hx : x ≠ 0) : thetaPhi x = RNotes.ramanujanTheta x x := by
  unfold thetaPhi RNotes.ramanujanTheta
  apply tsum_congr
  intro n
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
    div_self hx, one_zpow, one_mul]
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  rw [he, zpow_natCast]

lemma v43_hE2 (t : ℂ) (ht : ‖t‖ < 1) :
    E43 t 2 = p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10 := by
  have ht2 : ‖t^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold E43 p43
  rw [p71_splitPow t ht 2 2 5 (by norm_num) (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    show 2 + 2 * 0 = 2 by norm_num, show 2 + 2 * 1 = 4 by norm_num,
    show 2 + 2 * 2 = 6 by norm_num, show 2 + 2 * 3 = 8 by norm_num,
    show 2 + 2 * 4 = 10 by norm_num, show 2 * 5 = 10 by norm_num]

lemma v43_hE4 (t : ℂ) (ht : ‖t‖ < 1) :
    E43 t 4 = D43 t 4 * D43 t 8 * D43 t 12 * D43 t 16 * E43 t 20 := by
  unfold E43 D43
  rw [p71_splitPow t ht 4 4 5 (by norm_num) (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    show 4 + 4 * 0 = 4 by norm_num, show 4 + 4 * 1 = 8 by norm_num,
    show 4 + 4 * 2 = 12 by norm_num, show 4 + 4 * 3 = 16 by norm_num,
    show 4 + 4 * 4 = 20 by norm_num, show 4 * 5 = 20 by norm_num]

lemma v43_hp5n5 (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 5 * n43 t 5 = D43 t 10 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold p43 n43 D43
  rw [RNotes.qPochhammerInfinity_mul_neg (t^5) (t^10) ht10]
  simp only [show (t^5)^2 = t^10 by ring, show (t^10)^2 = t^20 by ring]

lemma v43_hE10 (t : ℂ) (ht : ‖t‖ < 1) :
    E43 t 10 = D43 t 10 * E43 t 20 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold E43 D43
  rw [RNotes.qPochhammerInfinity_even_odd (t^10) (t^10) ht10]
  simp only [show (t^10)^2 = t^20 by ring, show t^10 * t^10 = t^20 by ring]

lemma v43_p4n4 (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 4 * n43 t 4 =
      RNotes.qPochhammerInfinity (t^8) (t^40) * RNotes.qPochhammerInfinity (t^28) (t^40) := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have ht20 : ‖t^20‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold p43 n43
  rw [RNotes.qPochhammerInfinity_even_odd (t^4) (t^10) ht10,
      RNotes.qPochhammerInfinity_even_odd (-(t^4)) (t^10) ht10]
  simp only [show (t^10)^2 = t^20 by ring, show t^4 * t^10 = t^14 by ring,
    show -(t^4) * t^10 = -(t^14) by ring]
  rw [show (RNotes.qPochhammerInfinity (t^4) (t^20) * RNotes.qPochhammerInfinity (t^14) (t^20)) *
        (RNotes.qPochhammerInfinity (-t^4) (t^20) * RNotes.qPochhammerInfinity (-t^14) (t^20))
      = (RNotes.qPochhammerInfinity (t^4) (t^20) * RNotes.qPochhammerInfinity (-t^4) (t^20)) *
        (RNotes.qPochhammerInfinity (t^14) (t^20) * RNotes.qPochhammerInfinity (-t^14) (t^20)) by ring]
  rw [RNotes.qPochhammerInfinity_mul_neg (t^4) (t^20) ht20,
      RNotes.qPochhammerInfinity_mul_neg (t^14) (t^20) ht20]
  simp only [show (t^4)^2 = t^8 by ring, show (t^14)^2 = t^28 by ring,
    show (t^20)^2 = t^40 by ring]

lemma v43_p6n6 (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 6 * n43 t 6 =
      RNotes.qPochhammerInfinity (t^12) (t^40) * RNotes.qPochhammerInfinity (t^32) (t^40) := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have ht20 : ‖t^20‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold p43 n43
  rw [RNotes.qPochhammerInfinity_even_odd (t^6) (t^10) ht10,
      RNotes.qPochhammerInfinity_even_odd (-(t^6)) (t^10) ht10]
  simp only [show (t^10)^2 = t^20 by ring, show t^6 * t^10 = t^16 by ring,
    show -(t^6) * t^10 = -(t^16) by ring]
  rw [show (RNotes.qPochhammerInfinity (t^6) (t^20) * RNotes.qPochhammerInfinity (t^16) (t^20)) *
        (RNotes.qPochhammerInfinity (-t^6) (t^20) * RNotes.qPochhammerInfinity (-t^16) (t^20))
      = (RNotes.qPochhammerInfinity (t^6) (t^20) * RNotes.qPochhammerInfinity (-t^6) (t^20)) *
        (RNotes.qPochhammerInfinity (t^16) (t^20) * RNotes.qPochhammerInfinity (-t^16) (t^20)) by ring]
  rw [RNotes.qPochhammerInfinity_mul_neg (t^6) (t^20) ht20,
      RNotes.qPochhammerInfinity_mul_neg (t^16) (t^20) ht20]
  simp only [show (t^6)^2 = t^12 by ring, show (t^16)^2 = t^32 by ring,
    show (t^20)^2 = t^40 by ring]

lemma v43_R5 (t : ℂ) (ht : ‖t‖ < 1) :
    D43 t 8 * D43 t 12 = p43 t 4 * p43 t 6 * n43 t 4 * n43 t 6 := by
  have ht20 : ‖t^20‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have h4 := v43_p4n4 t ht
  have h6 := v43_p6n6 t ht
  unfold D43
  rw [RNotes.qPochhammerInfinity_even_odd (t^8) (t^20) ht20,
      RNotes.qPochhammerInfinity_even_odd (t^12) (t^20) ht20]
  simp only [show (t^20)^2 = t^40 by ring, show t^8 * t^20 = t^28 by ring,
    show t^12 * t^20 = t^32 by ring]
  rw [← h4, ← h6]
  ring

lemma v43_p1n1 (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 1 * n43 t 1 = D43 t 2 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold p43 n43 D43
  rw [RNotes.qPochhammerInfinity_mul_neg (t^1) (t^10) ht10]
  simp only [show (t^1)^2 = t^2 by ring, show (t^10)^2 = t^20 by ring]

lemma v43_p9n9 (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 9 * n43 t 9 = D43 t 18 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold p43 n43 D43
  rw [RNotes.qPochhammerInfinity_mul_neg (t^9) (t^10) ht10]
  simp only [show (t^9)^2 = t^18 by ring, show (t^10)^2 = t^20 by ring]

lemma v43_hAprod (t : ℂ) (ht : ‖t‖ < 1) :
    A43 t t * A43 t (-t) = D43 t 2 * D43 t 18 * D43 t 10 * (p43 t 4 * p43 t 6 * p43 t 10)^2 := by
  have h1 := v43_p1n1 t ht
  have h9 := v43_p9n9 t ht
  have h5 := v43_hp5n5 t ht
  rw [crossSplit_A t ht, crossSplit_Aneg t ht]
  rw [show (p43 t 1 * p43 t 6 * (p43 t 4 * p43 t 9) * (p43 t 5 * p43 t 10)) *
        (n43 t 1 * p43 t 6 * (p43 t 4 * n43 t 9) * (n43 t 5 * p43 t 10))
      = (p43 t 1 * n43 t 1) * (p43 t 9 * n43 t 9) * (p43 t 5 * n43 t 5) *
        p43 t 4^2 * p43 t 6^2 * p43 t 10^2 by ring]
  rw [h1, h9, h5]
  ring

lemma v43_htheta (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    thetaPhi (-(t^10)) = (p43 t 5 * n43 t 5)^2 * E43 t 20 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have hx0 : -(t^10) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 10 ht0)
  have hprod : ‖(-(t^10)) * (-(t^10))‖ < 1 := by
    have h : (-(t^10)) * (-(t^10)) = t^20 := by ring
    rw [h, norm_pow]
    exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  rw [v43_thetaPhi_eq (-(t^10)) hx0,
      RNotes.ramanujanTheta_eq_thetaProduct (-(t^10)) (-(t^10)) hx0 hx0 hprod]
  unfold RNotes.ramanujanThetaProduct
  rw [show -(-(t^10)) = t^10 by ring, show (-(t^10)) * (-(t^10)) = t^20 by ring]
  have hp5n5 := v43_hp5n5 t ht
  unfold p43 n43 D43 at hp5n5
  unfold p43 n43 E43
  rw [← hp5n5]
  ring

lemma v43_p2 (t : ℂ) (ht : ‖t‖ < 1) : p43 t 2 = D43 t 2 * D43 t 12 := by
  have h10 := v43_npow t ht 10 (by norm_num)
  unfold p43 D43
  rw [RNotes.qPochhammerInfinity_even_odd (t^2) (t^10) h10]
  simp only [show (t^10)^2 = t^20 by ring, show t^2 * t^10 = t^12 by ring]

lemma v43_p8 (t : ℂ) (ht : ‖t‖ < 1) : p43 t 8 = D43 t 8 * D43 t 18 := by
  have h10 := v43_npow t ht 10 (by norm_num)
  unfold p43 D43
  rw [RNotes.qPochhammerInfinity_even_odd (t^8) (t^10) h10]
  simp only [show (t^10)^2 = t^20 by ring, show t^8 * t^10 = t^18 by ring]

lemma v43_hprod (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    E43 t 2 * E43 t 4 / (A43 t t * A43 t (-t)) =
      eulerF (t^4) * qPochInf (-(t^4)) (t^10) * qPochInf (-(t^6)) (t^10) / thetaPhi (-(t^10)) := by
  have hE2 := v43_hE2 t ht
  have hE4 := v43_hE4 t ht
  have hp5n5 := v43_hp5n5 t ht
  have hE10 := v43_hE10 t ht
  have hp10 : p43 t 10 = E43 t 10 := rfl
  have hR5 := v43_R5 t ht
  have hAprod := v43_hAprod t ht
  have htheta := v43_htheta t ht ht0
  have heuler : eulerF (t^4) = E43 t 4 := by
    unfold eulerF E43 qPochInf
    rfl
  have hn4 : qPochInf (-(t^4)) (t^10) = n43 t 4 := by
    unfold qPochInf n43
    rfl
  have hn6 : qPochInf (-(t^6)) (t^10) = n43 t 6 := by
    unfold qPochInf n43
    rfl
  have hD : ∀ j, 0 < j → D43 t j ≠ 0 := fun j hj => by
    unfold D43
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (v43_npow t ht j hj) (v43_npow t ht 20 (by norm_num))
  have hP : ∀ j, 0 < j → p43 t j ≠ 0 := fun j hj => by
    unfold p43
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (v43_npow t ht j hj) (v43_npow t ht 10 (by norm_num))
  have hE20 : E43 t 20 ≠ 0 := by
    unfold E43
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (v43_npow t ht 20 (by norm_num)) (v43_npow t ht 20 (by norm_num))
  have hD2 := hD 2 (by norm_num)
  have hD10 := hD 10 (by norm_num)
  have hD18 := hD 18 (by norm_num)
  have hp4 := hP 4 (by norm_num)
  have hp6 := hP 6 (by norm_num)
  rw [heuler, hn4, hn6, hE2, hE4, hAprod, hp10, hE10, htheta, hp5n5,
    v43_p2 t ht, v43_p8 t ht, div_eq_div_iff]
  · linear_combination (D43 t 2 * D43 t 4 * D43 t 8 * D43 t 12 * D43 t 16 * D43 t 18 *
      D43 t 10 ^ 3 * E43 t 20 ^ 3 * p43 t 4 * p43 t 6) * hR5
  · simp [hD2, hD10, hD18, hp4, hp6, hE20]
  · simp [hD10, hE20]

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries
theorem RamanujanLostNotebook.PartI.entry_4_3_1_a (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 5)) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04V (2 * n) : ℂ) * q ^ n)
      (eulerF (q ^ 2) * qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) / thetaPhi (-(q ^ 5))) := by
  constructor
  · by_cases hq0' : q = 0
    · subst hq0'
      rw [show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
      exact one_ne_zero
    · let x : ℂ := -(q ^ 5)
      have hx : x ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 5 hq0')
      have hxx : x * x = q ^ 10 := by dsimp [x]; ring
      have h10 : ‖q ^ 10‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hprod : ‖x * x‖ < 1 := by rw [hxx]; exact h10
      have hphi : thetaPhi x = RNotes.ramanujanTheta x x := by
        unfold thetaPhi RNotes.ramanujanTheta
        apply tsum_congr
        intro n
        rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
          div_self hx, one_zpow, one_mul]
        have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [he, zpow_natCast]
      rw [hphi, RNotes.ramanujanTheta_eq_thetaProduct x x hx hx hprod]
      unfold RNotes.ramanujanThetaProduct
      have h5 : ‖q ^ 5‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hnx : ‖-x‖ < 1 := by
        show ‖-(-(q ^ 5))‖ < 1
        rw [neg_neg]; exact h5
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hprod hprod
  · by_cases hq0 : q = 0
    · subst hq0
      have hV0 : ch04V 0 = 1 := by
        unfold ch04V ch04ProductTrunc
        simp
      have hsingle : HasSum (fun n : ℕ => (ch04V (2 * n) : ℂ) * (0 : ℂ) ^ n) 1 := by
        have h := hasSum_single (0 : ℕ)
          (f := fun n : ℕ => (ch04V (2 * n) : ℂ) * (0 : ℂ) ^ n) ?_
        · simpa [hV0] using h
        · intro b hb
          simp [hb]
      have hRHS : eulerF ((0 : ℂ) ^ 2) * qPochInf (-((0 : ℂ) ^ 2)) ((0 : ℂ) ^ 5) *
          qPochInf (-((0 : ℂ) ^ 3)) ((0 : ℂ) ^ 5) / thetaPhi (-((0 : ℂ) ^ 5)) = 1 := by
        rw [show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
        simp [eulerF, qPochInf]
      rw [hRHS]
      exact hsingle
    · let t : ℂ := q ^ (((2 : ℕ) : ℂ)⁻¹)
      have htq : t ^ 2 = q := Complex.cpow_nat_inv_pow q (by norm_num)
      have ht : ‖t‖ < 1 := by
        show ‖q ^ (((2 : ℕ) : ℂ)⁻¹)‖ < 1
        rw [Complex.norm_cpow_inv_nat]
        exact Real.rpow_lt_one (norm_nonneg q) hq (by positivity)
      have ht0 : t ≠ 0 := by
        intro h
        apply hq0
        have : t ^ 2 = 0 := by rw [h]; ring
        rwa [htq] at this
      have hC : HasSum (fun n : ℕ => (ch04V n : ℂ) * t ^ n) (B43 t t / A43 t t) :=
        v43_hasSum t ht
      have hCneg : HasSum (fun n : ℕ => (ch04V n : ℂ) * (-t) ^ n) (B43 t (-t) / A43 t (-t)) :=
        v43_hasSum (-t) (by simpa using ht)
      have heven : HasSum (fun n : ℕ => (ch04V (2 * n) : ℂ) * q ^ n)
          ((B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) / 2) := by
        have hadd := hC.add hCneg
        have h2 : HasSum (fun n : ℕ => if 2 ∣ n then 2 * (ch04V n : ℂ) * t ^ n else 0)
            (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) := by
          refine hadd.congr_fun ?_
          intro n
          by_cases hn : 2 ∣ n
          · rw [if_pos hn]
            obtain ⟨k, rfl⟩ := hn
            have hneg : (-t) ^ (2 * k) = t ^ (2 * k) := by
              rw [show (-t) ^ (2 * k) = ((-1 : ℂ) * t) ^ (2 * k) by ring, mul_pow]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
            rw [hneg]; ring
          · rw [if_neg hn]
            have hnodd : n % 2 = 1 := by
              have : n % 2 ≠ 0 := by
                intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
              omega
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := by
              refine ⟨n / 2, ?_⟩; omega
            have hneg : (-t) ^ (2 * k + 1) = - t ^ (2 * k + 1) := by
              rw [show (-t) ^ (2 * k + 1) = ((-1 : ℂ) * t) ^ (2 * k + 1) by ring, mul_pow,
                pow_add]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
              ring
            rw [hneg]; ring
        have he : Function.Injective (fun n : ℕ => 2 * n) := by
          intro i j hij
          simp only at hij
          omega
        have hzero : ∀ n ∉ Set.range (fun n : ℕ => 2 * n),
            (if 2 ∣ n then 2 * (ch04V n : ℂ) * t ^ n else 0) = 0 := by
          intro n hn
          rw [if_neg]
          intro hdiv
          obtain ⟨k, hk⟩ := hdiv
          exact hn ⟨k, hk.symm⟩
        have h3 : HasSum (fun k : ℕ => 2 * (ch04V (2 * k) : ℂ) * t ^ (2 * k))
            (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) := by
          have := (he.hasSum_iff hzero).mpr h2
          simpa [Function.comp_def] using this
        have h4 : HasSum (fun k : ℕ => 2 * (ch04V (2 * k) : ℂ) * q ^ k)
            (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) := by
          refine h3.congr_fun ?_
          intro k
          rw [← htq, pow_mul]
        have h5 := h4.mul_right (1 / 2 : ℂ)
        rw [show (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) * (1 / 2 : ℂ) =
            (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) / 2 by ring] at h5
        exact h5.congr_fun (fun k => by ring)
      have hA : A43 t t ≠ 0 := v43_A_ne t ht
      have hA' : A43 t (-t) ≠ 0 := v43_A_ne (-t) (by simpa using ht)
      have hsum : B43 t t / A43 t t + B43 t (-t) / A43 t (-t) =
          (A43 t t * B43 t (-t) + A43 t (-t) * B43 t t) / (A43 t t * A43 t (-t)) := by
        rw [div_add_div _ _ hA hA']; ring
      have hcross : A43 t t * B43 t (-t) + A43 t (-t) * B43 t t = 2 * E43 t 2 * E43 t 4 :=
        crossSum t ht ht0
      have hprod : (B43 t t / A43 t t + B43 t (-t) / A43 t (-t)) / 2 =
          eulerF (q ^ 2) * qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) /
            thetaPhi (-(q ^ 5)) := by
        have hq2 : q ^ 2 = t ^ 4 := by rw [← htq]; ring
        have hq3 : q ^ 3 = t ^ 6 := by rw [← htq]; ring
        have hq5 : q ^ 5 = t ^ 10 := by rw [← htq]; ring
        have hEu : eulerF (q ^ 2) = E43 t 4 := by
          rw [hq2]; unfold eulerF E43; rw [p71_qPochInf_eq]
        have hn4 : qPochInf (-(q ^ 2)) (q ^ 5) = n43 t 4 := by
          rw [hq2, hq5, p71_qPochInf_eq, n43]
        have hn6 : qPochInf (-(q ^ 3)) (q ^ 5) = n43 t 6 := by
          rw [hq3, hq5, p71_qPochInf_eq, n43]
        have hth : thetaPhi (-(q ^ 5)) = (p43 t 5 * n43 t 5) ^ 2 * E43 t 20 := by
          rw [hq5]; exact v43_htheta t ht ht0
        have hp10 : p43 t 10 = D43 t 10 * E43 t 20 := v43_hE10 t ht
        have hR5 := v43_R5 t ht
        have hD : ∀ j, 0 < j → D43 t j ≠ 0 := fun j hj => by
          unfold D43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht j hj) (v43_npow t ht 20 (by norm_num))
        have hP : ∀ j, 0 < j → p43 t j ≠ 0 := fun j hj => by
          unfold p43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht j hj) (v43_npow t ht 10 (by norm_num))
        have hE20 : E43 t 20 ≠ 0 := by
          unfold E43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht 20 (by norm_num)) (v43_npow t ht 20 (by norm_num))
        have hD2 := hD 2 (by norm_num)
        have hD10 := hD 10 (by norm_num)
        have hD18 := hD 18 (by norm_num)
        have hp4 := hP 4 (by norm_num)
        have hp6 := hP 6 (by norm_num)
        rw [hEu, hn4, hn6, hth, hsum, hcross, v43_hAprod t ht, v43_hp5n5 t ht,
          v43_hE2 t ht, v43_p2 t ht, v43_p8 t ht, hp10, div_div, div_eq_div_iff]
        · linear_combination (2 * E43 t 4 * D43 t 2 * D43 t 18 * p43 t 4 * p43 t 6 *
            D43 t 10 ^ 3 * E43 t 20 ^ 2) * hR5
        · simp [hD2, hD10, hD18, hp4, hp6, hE20]
        · simp [hD10, hE20]
      rw [hprod] at heven
      exact heven

end


section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_3_2_a`

Title: Even u coefficients as a product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.2, p. 116, eq. (4.3.11).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries

noncomputable section

lemma v43u_C_eq : r4uC ℂ = r4uT 1 4 0 * r4uT 1 4 0 * r4uG ℂ (fun _ => True) *
    PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True)) := by
  have hPN : r4uP ℂ r4uD * r4uP ℂ r4uFive = r4uT 1 4 0 := by
    rw [← r4uP_union ℂ r4uD r4uFive (by intro k _; simp only [r4uD, r4uFive]; omega),
      r4uT_triple 1 4 5 (by decide) (by decide) (by decide) (by decide)]
    exact r4uP_congr ℂ (fun k hk => by
      unfold r4uTriple
      rw [r4uAP_mod 1 5 k (by decide) (by decide) hk,
        r4uAP_mod 4 5 k (by decide) (by decide) hk,
        r4uAP_mod 5 5 k (by decide) (by decide) hk]
      simp only [r4uD, r4uFive]
      omega)
  have hGD : r4uG ℂ r4uN = r4uT 1 4 0 * r4uG ℂ (fun _ => True) := by
    have hnot : r4uP ℂ (fun k => ¬ r4uN k) = r4uT 1 4 0 := by
      rw [← hPN, ← r4uP_union ℂ r4uD r4uFive (by intro k _; simp only [r4uD, r4uFive]; omega)]
      exact r4uP_congr ℂ (fun k _ => by
        simp only [r4uN, r4uD, r4uFive]; constructor <;> intro h <;> omega)
    rw [← hnot, r4uP_G_complement]
    exact r4uG_congr ℂ (fun k _ => not_not.symm)
  have hGFive : r4uG ℂ r4uFive = PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True)) := by
    have h2 : r4uP ℂ r4uFive *
        PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True)) = 1 := by
      rw [r4uP_five_expand, ← map_mul, r4uPG, map_one]
    calc r4uG ℂ r4uFive
        = r4uG ℂ r4uFive * (r4uP ℂ r4uFive *
            PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True))) := by
          rw [h2, mul_one]
      _ = (r4uP ℂ r4uFive * r4uG ℂ r4uFive) *
            PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True)) := by ring
      _ = _ := by rw [r4uPG, one_mul]
  have hP : r4uP ℂ r4uD = r4uT 1 4 0 * r4uG ℂ r4uFive := by
    rw [← hPN, mul_assoc, r4uPG, mul_one]
  rw [r4uC, hP, hGD, hGFive]; ring

lemma v43u_hBprod (t : ℂ) (ht : ‖t‖ < 1) :
    B43 t t * B43 t (-t) =
      D43 t 6 * D43 t 14 * D43 t 10 * (p43 t 2 * p43 t 8 * p43 t 10) ^ 2 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have h7 : p43 t 7 * n43 t 7 = D43 t 14 := by
    unfold p43 n43 D43
    rw [RNotes.qPochhammerInfinity_mul_neg (t^7) (t^10) ht10]
    simp only [show (t^7)^2 = t^14 by ring, show (t^10)^2 = t^20 by ring]
  have h3 : p43 t 3 * n43 t 3 = D43 t 6 := by
    unfold p43 n43 D43
    rw [RNotes.qPochhammerInfinity_mul_neg (t^3) (t^10) ht10]
    simp only [show (t^3)^2 = t^6 by ring, show (t^10)^2 = t^20 by ring]
  have h5 : p43 t 5 * n43 t 5 = D43 t 10 := v43_hp5n5 t ht
  rw [crossSplit_B t ht, crossSplit_Bneg t ht]
  rw [show (p43 t 2 * p43 t 7 * (p43 t 3 * p43 t 8) * (p43 t 5 * p43 t 10)) *
      (p43 t 2 * n43 t 7 * (n43 t 3 * p43 t 8) * (n43 t 5 * p43 t 10))
    = (p43 t 3 * n43 t 3) * (p43 t 7 * n43 t 7) * (p43 t 5 * n43 t 5) *
      p43 t 2^2 * p43 t 8^2 * p43 t 10^2 by ring]
  rw [h3, h7, h5]
  ring

lemma v43u_R (t : ℂ) (ht : ‖t‖ < 1) :
    p43 t 4 * p43 t 6 = n43 t 2 * n43 t 8 * D43 t 6 * D43 t 14 * p43 t 2 * p43 t 8 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have hP4 : p43 t 4 = D43 t 4 * D43 t 14 := by
    unfold p43 D43
    rw [RNotes.qPochhammerInfinity_even_odd (t^4) (t^10) ht10]
    simp only [show (t^10)^2 = t^20 by ring, show t^4 * t^10 = t^14 by ring]
  have hP6 : p43 t 6 = D43 t 6 * D43 t 16 := by
    unfold p43 D43
    rw [RNotes.qPochhammerInfinity_even_odd (t^6) (t^10) ht10]
    simp only [show (t^10)^2 = t^20 by ring, show t^6 * t^10 = t^16 by ring]
  have hP2N2 : p43 t 2 * n43 t 2 = D43 t 4 := by
    unfold p43 n43 D43
    rw [RNotes.qPochhammerInfinity_mul_neg (t^2) (t^10) ht10]
    simp only [show (t^2)^2 = t^4 by ring, show (t^10)^2 = t^20 by ring]
  have hP8N8 : p43 t 8 * n43 t 8 = D43 t 16 := by
    unfold p43 n43 D43
    rw [RNotes.qPochhammerInfinity_mul_neg (t^8) (t^10) ht10]
    simp only [show (t^8)^2 = t^16 by ring, show (t^10)^2 = t^20 by ring]
  rw [hP4, hP6]
  rw [show n43 t 2 * n43 t 8 * D43 t 6 * D43 t 14 * p43 t 2 * p43 t 8
      = (p43 t 2 * n43 t 2) * (p43 t 8 * n43 t 8) * D43 t 6 * D43 t 14 by ring]
  rw [hP2N2, hP8N8]
  ring

lemma v43u_coeff (n : ℕ) : (r4uC ℂ).coeff n = (ch04U n : ℂ) := by
  have hmap : PowerSeries.map (Int.castRingHom ℂ) (r4uC ℤ) = r4uC ℂ := by
    simp only [r4uC, map_mul, r4uP_map, r4uG_map]
  rw [← hmap, PowerSeries.coeff_map]
  simpa only [Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4uU_coeff n).symm

lemma v43u_theta14 (t : ℂ) (ht : ‖t‖ < 1) :
    RNotes.ramanujanTheta (-(t ^ 1)) (-(t ^ 4)) = A43 t t := by
  rw [← r4uA_triple 1 4 5 (by decide) (by decide) (by decide) (by decide) t ht]
  have h := r4uTriple_disjoint 1 4 5 (by decide) (by decide) (by omega) (by omega) (by decide)
  unfold r4uTriple
  rw [r4uA_union _ _ t ht h.1, r4uA_union _ _ t ht h.2,
    r4uA_ap 1 5 (by decide) (by decide), r4uA_ap 4 5 (by decide) (by decide),
    r4uA_ap 5 5 (by decide) (by decide)]
  unfold A43; ring

lemma v43u_value (t : ℂ) (ht : ‖t‖ < 1) :
    t ^ 0 * RNotes.ramanujanTheta (-(t ^ 1)) (-(t ^ 4)) *
      (t ^ 0 * RNotes.ramanujanTheta (-(t ^ 1)) (-(t ^ 4))) *
      (1 / eulerF t) * (1 / eulerF (t ^ 5)) = A43 t t / B43 t t := by
  have hA := v43_A_ne t ht
  rw [v43u_theta14 t ht]
  calc _ = A43 t t * A43 t t / (eulerF t * eulerF (t ^ 5)) := by ring
    _ = A43 t t * A43 t t / (A43 t t * B43 t t) := by rw [v43_euler_split t ht]
    _ = _ := mul_div_mul_left _ _ hA

/-- R1+R2 core for `ch04U`: `∑ u_n t^n = 1/C(t) = A(t)/B(t)` on the full unit disk. -/
lemma v43u_hasSum (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => (ch04U n : ℂ) * t ^ n) (A43 t t / B43 t t) := by
  have ht5 := v43_npow t ht 5 (by norm_num)
  have hT := r4uT_eval 1 4 0 (by decide) (by decide) t ht
  have hG : r4uEval (r4uG ℂ (fun _ => True)) t (1 / eulerF t) :=
    r4u4_G_all_eval t ht
  have hG5 : r4uEval (PowerSeries.expand 5 (by norm_num) (r4uG ℂ (fun _ => True))) t
      (1 / eulerF (t ^ 5)) := by
    apply r4uEval_expand
    exact r4u4_G_all_eval (t ^ 5) ht5
  have h := r4uEval_mul (r4uEval_mul (r4uEval_mul hT hT) hG) hG5
  rw [← v43u_C_eq] at h
  unfold r4uEval at h
  simp only [v43u_coeff] at h
  rw [v43u_value t ht] at h
  exact h

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries
theorem RamanujanLostNotebook.PartI.entry_4_3_2_a (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 5)) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04U (2 * n) : ℂ) * q ^ n)
      (eulerF (q ^ 2) * qPochInf (-(q ^ 1)) (q ^ 5) * qPochInf (-(q ^ 4)) (q ^ 5) / thetaPhi (-(q ^ 5))) := by
  constructor
  · by_cases hq0' : q = 0
    · subst hq0'
      rw [show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
      exact one_ne_zero
    · let x : ℂ := -(q ^ 5)
      have hx : x ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 5 hq0')
      have hxx : x * x = q ^ 10 := by dsimp [x]; ring
      have h10 : ‖q ^ 10‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hprod : ‖x * x‖ < 1 := by rw [hxx]; exact h10
      have hphi : thetaPhi x = RNotes.ramanujanTheta x x := by
        unfold thetaPhi RNotes.ramanujanTheta
        apply tsum_congr
        intro n
        rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
          div_self hx, one_zpow, one_mul]
        have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [he, zpow_natCast]
      rw [hphi, RNotes.ramanujanTheta_eq_thetaProduct x x hx hx hprod]
      unfold RNotes.ramanujanThetaProduct
      have h5 : ‖q ^ 5‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hnx : ‖-x‖ < 1 := by
        show ‖-(-(q ^ 5))‖ < 1
        rw [neg_neg]; exact h5
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hprod hprod
  · by_cases hq0 : q = 0
    · subst hq0
      have hU0 : ch04U 0 = 1 := by
        unfold ch04U ch04ProductTrunc
        simp
      have hsingle : HasSum (fun n : ℕ => (ch04U (2 * n) : ℂ) * (0 : ℂ) ^ n) 1 := by
        have h := hasSum_single (0 : ℕ)
          (f := fun n : ℕ => (ch04U (2 * n) : ℂ) * (0 : ℂ) ^ n) ?_
        · simpa [hU0] using h
        · intro b hb
          simp [hb]
      have hRHS : eulerF ((0 : ℂ) ^ 2) * qPochInf (-((0 : ℂ) ^ 1)) ((0 : ℂ) ^ 5) *
          qPochInf (-((0 : ℂ) ^ 4)) ((0 : ℂ) ^ 5) / thetaPhi (-((0 : ℂ) ^ 5)) = 1 := by
        rw [show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
        simp [eulerF, qPochInf]
      rw [hRHS]
      exact hsingle
    · let t : ℂ := q ^ (((2 : ℕ) : ℂ)⁻¹)
      have htq : t ^ 2 = q := Complex.cpow_nat_inv_pow q (by norm_num)
      have ht : ‖t‖ < 1 := by
        show ‖q ^ (((2 : ℕ) : ℂ)⁻¹)‖ < 1
        rw [Complex.norm_cpow_inv_nat]
        exact Real.rpow_lt_one (norm_nonneg q) hq (by positivity)
      have ht0 : t ≠ 0 := by
        intro h
        apply hq0
        have : t ^ 2 = 0 := by rw [h]; ring
        rwa [htq] at this
      have hC : HasSum (fun n : ℕ => (ch04U n : ℂ) * t ^ n) (A43 t t / B43 t t) :=
        v43u_hasSum t ht
      have hCneg : HasSum (fun n : ℕ => (ch04U n : ℂ) * (-t) ^ n) (A43 t (-t) / B43 t (-t)) :=
        v43u_hasSum (-t) (by simpa using ht)
      have heven : HasSum (fun n : ℕ => (ch04U (2 * n) : ℂ) * q ^ n)
          ((A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) / 2) := by
        have hadd := hC.add hCneg
        have h2 : HasSum (fun n : ℕ => if 2 ∣ n then 2 * (ch04U n : ℂ) * t ^ n else 0)
            (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) := by
          refine hadd.congr_fun ?_
          intro n
          by_cases hn : 2 ∣ n
          · rw [if_pos hn]
            obtain ⟨k, rfl⟩ := hn
            have hneg : (-t) ^ (2 * k) = t ^ (2 * k) := by
              rw [show (-t) ^ (2 * k) = ((-1 : ℂ) * t) ^ (2 * k) by ring, mul_pow]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
            rw [hneg]; ring
          · rw [if_neg hn]
            have hnodd : n % 2 = 1 := by
              have : n % 2 ≠ 0 := by
                intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
              omega
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := by
              refine ⟨n / 2, ?_⟩; omega
            have hneg : (-t) ^ (2 * k + 1) = - t ^ (2 * k + 1) := by
              rw [show (-t) ^ (2 * k + 1) = ((-1 : ℂ) * t) ^ (2 * k + 1) by ring, mul_pow,
                pow_add]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
              ring
            rw [hneg]; ring
        have he : Function.Injective (fun n : ℕ => 2 * n) := by
          intro i j hij
          simp only at hij
          omega
        have hzero : ∀ n ∉ Set.range (fun n : ℕ => 2 * n),
            (if 2 ∣ n then 2 * (ch04U n : ℂ) * t ^ n else 0) = 0 := by
          intro n hn
          rw [if_neg]
          intro hdiv
          obtain ⟨k, hk⟩ := hdiv
          exact hn ⟨k, hk.symm⟩
        have h3 : HasSum (fun k : ℕ => 2 * (ch04U (2 * k) : ℂ) * t ^ (2 * k))
            (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) := by
          have := (he.hasSum_iff hzero).mpr h2
          simpa [Function.comp_def] using this
        have h4 : HasSum (fun k : ℕ => 2 * (ch04U (2 * k) : ℂ) * q ^ k)
            (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) := by
          refine h3.congr_fun ?_
          intro k
          rw [← htq, pow_mul]
        have h5 := h4.mul_right (1 / 2 : ℂ)
        rw [show (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) * (1 / 2 : ℂ) =
            (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) / 2 by ring] at h5
        exact h5.congr_fun (fun k => by ring)
      have hB : B43 t t ≠ 0 := v43_B_ne t ht
      have hB' : B43 t (-t) ≠ 0 := v43_B_ne (-t) (by simpa using ht)
      have hsum : A43 t t / B43 t t + A43 t (-t) / B43 t (-t) =
          (B43 t t * A43 t (-t) + B43 t (-t) * A43 t t) / (B43 t t * B43 t (-t)) := by
        rw [div_add_div _ _ hB hB']; ring
      have hcross : B43 t t * A43 t (-t) + B43 t (-t) * A43 t t = 2 * E43 t 2 * E43 t 4 := by
        rw [show B43 t t * A43 t (-t) + B43 t (-t) * A43 t t =
          A43 t t * B43 t (-t) + A43 t (-t) * B43 t t by ring]
        exact crossSum t ht ht0
      have hprod : (A43 t t / B43 t t + A43 t (-t) / B43 t (-t)) / 2 =
          eulerF (q ^ 2) * qPochInf (-(q ^ 1)) (q ^ 5) * qPochInf (-(q ^ 4)) (q ^ 5) /
            thetaPhi (-(q ^ 5)) := by
        have hq2 : q ^ 2 = t ^ 4 := by rw [← htq]; ring
        have hq1 : q ^ 1 = t ^ 2 := by rw [← htq]; ring
        have hq4 : q ^ 4 = t ^ 8 := by rw [← htq]; ring
        have hq5 : q ^ 5 = t ^ 10 := by rw [← htq]; ring
        have hEu : eulerF (q ^ 2) = E43 t 4 := by
          rw [hq2]; unfold eulerF E43; rw [p71_qPochInf_eq]
        have hn1 : qPochInf (-(q ^ 1)) (q ^ 5) = n43 t 2 := by
          rw [hq1, hq5, p71_qPochInf_eq, n43]
        have hn4 : qPochInf (-(q ^ 4)) (q ^ 5) = n43 t 8 := by
          rw [hq4, hq5, p71_qPochInf_eq, n43]
        have hth : thetaPhi (-(q ^ 5)) = (p43 t 5 * n43 t 5) ^ 2 * E43 t 20 := by
          rw [hq5]; exact v43_htheta t ht ht0
        have hp10 : p43 t 10 = D43 t 10 * E43 t 20 := v43_hE10 t ht
        have hD : ∀ j, 0 < j → D43 t j ≠ 0 := fun j hj => by
          unfold D43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht j hj) (v43_npow t ht 20 (by norm_num))
        have hP : ∀ j, 0 < j → p43 t j ≠ 0 := fun j hj => by
          unfold p43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht j hj) (v43_npow t ht 10 (by norm_num))
        have hE20 : E43 t 20 ≠ 0 := by
          unfold E43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht 20 (by norm_num)) (v43_npow t ht 20 (by norm_num))
        have hD2 := hD 2 (by norm_num)
        have hD6 := hD 6 (by norm_num)
        have hD8 := hD 8 (by norm_num)
        have hD10 := hD 10 (by norm_num)
        have hD12 := hD 12 (by norm_num)
        have hD14 := hD 14 (by norm_num)
        have hD18 := hD 18 (by norm_num)
        have hR := v43u_R t ht
        rw [v43_p2 t ht, v43_p8 t ht] at hR
        rw [hEu, hn1, hn4, hth, hsum, hcross, v43u_hBprod t ht, v43_hp5n5 t ht,
          v43_hE2 t ht, v43_p2 t ht, v43_p8 t ht, hp10, div_div, div_eq_div_iff]
        · linear_combination
            (2 * (D43 t 2 * D43 t 12) * (D43 t 8 * D43 t 18) * (D43 t 10) ^ 3 *
              (E43 t 20) ^ 2 * E43 t 4) * hR
        · simp [hD2, hD6, hD8, hD10, hD12, hD14, hD18, hE20]
        · simp [hD10, hE20]
      rw [hprod] at heven
      exact heven

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_3_2_b`

Title: Odd u coefficients as a product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.2, p. 116, eq. (4.3.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open PowerSeries
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) * thetaPhi (-(q ^ 5))) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04U (2 * n + 1) : ℂ) * q ^ n)
      (-(eulerF (q ^ 10) / (qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) * thetaPhi (-(q ^ 5))))) := by
  constructor
  · by_cases hq0' : q = 0
    · subst hq0'
      rw [show (-((0 : ℂ) ^ 2)) = 0 by norm_num, show (-((0 : ℂ) ^ 3)) = 0 by norm_num,
        show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
      simp [qPochInf]
    · let x : ℂ := -(q ^ 5)
      have hx : x ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 5 hq0')
      have hxx : x * x = q ^ 10 := by dsimp [x]; ring
      have h10 : ‖q ^ 10‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hprod : ‖x * x‖ < 1 := by rw [hxx]; exact h10
      have hphi : thetaPhi x = RNotes.ramanujanTheta x x := by
        unfold thetaPhi RNotes.ramanujanTheta
        apply tsum_congr
        intro n
        rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
          div_self hx, one_zpow, one_mul]
        have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [he, zpow_natCast]
      rw [hphi, RNotes.ramanujanTheta_eq_thetaProduct x x hx hx hprod]
      unfold RNotes.ramanujanThetaProduct
      have h5 : ‖q ^ 5‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have h2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have h3 : ‖q ^ 3‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hnx : ‖-x‖ < 1 := by
        show ‖-(-(q ^ 5))‖ < 1
        rw [neg_neg]; exact h5
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact h2) h5
      · exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact h3) h5
      · exact mul_ne_zero (mul_ne_zero
          (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod)
          (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnx hprod))
          (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hprod hprod)
  · by_cases hq0 : q = 0
    · subst hq0
      have hU1 : ch04U 1 = -1 := by
        unfold ch04U ch04ProductTrunc
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
      have hsingle : HasSum (fun n : ℕ => (ch04U (2 * n + 1) : ℂ) * (0 : ℂ) ^ n) (-1) := by
        have h := hasSum_single (0 : ℕ)
          (f := fun n : ℕ => (ch04U (2 * n + 1) : ℂ) * (0 : ℂ) ^ n) ?_
        · simpa [hU1] using h
        · intro b hb
          simp [hb]
      have hRHS : -(eulerF ((0 : ℂ) ^ 10) / (qPochInf (-((0 : ℂ) ^ 2)) ((0 : ℂ) ^ 5) *
          qPochInf (-((0 : ℂ) ^ 3)) ((0 : ℂ) ^ 5) * thetaPhi (-((0 : ℂ) ^ 5)))) = -1 := by
        rw [show (-((0 : ℂ) ^ 5)) = 0 by norm_num, thetaPhi_zero]
        simp [eulerF, qPochInf]
      rw [hRHS]
      exact hsingle
    · let t : ℂ := q ^ (((2 : ℕ) : ℂ)⁻¹)
      have htq : t ^ 2 = q := Complex.cpow_nat_inv_pow q (by norm_num)
      have ht : ‖t‖ < 1 := by
        show ‖q ^ (((2 : ℕ) : ℂ)⁻¹)‖ < 1
        rw [Complex.norm_cpow_inv_nat]
        exact Real.rpow_lt_one (norm_nonneg q) hq (by positivity)
      have ht0 : t ≠ 0 := by
        intro h
        apply hq0
        have : t ^ 2 = 0 := by rw [h]; ring
        rwa [htq] at this
      have hC : HasSum (fun n : ℕ => (ch04U n : ℂ) * t ^ n) (A43 t t / B43 t t) :=
        v43u_hasSum t ht
      have hCneg : HasSum (fun n : ℕ => (ch04U n : ℂ) * (-t) ^ n) (A43 t (-t) / B43 t (-t)) :=
        v43u_hasSum (-t) (by simpa using ht)
      have hodd : HasSum (fun k : ℕ => (ch04U (2 * k + 1) : ℂ) * q ^ k)
          ((A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) / (2 * t)) := by
        have hsub := hC.sub hCneg
        have h2 : HasSum (fun n : ℕ => if 2 ∣ n then 0 else 2 * (ch04U n : ℂ) * t ^ n)
            (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) := by
          refine hsub.congr_fun ?_
          intro n
          by_cases hn : 2 ∣ n
          · rw [if_pos hn]
            obtain ⟨k, rfl⟩ := hn
            have hneg : (-t) ^ (2 * k) = t ^ (2 * k) := by
              rw [show (-t) ^ (2 * k) = ((-1 : ℂ) * t) ^ (2 * k) by ring, mul_pow]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
            rw [hneg]; ring
          · rw [if_neg hn]
            have hnodd : n % 2 = 1 := by
              have : n % 2 ≠ 0 := by
                intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
              omega
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := by
              refine ⟨n / 2, ?_⟩; omega
            have hneg : (-t) ^ (2 * k + 1) = - t ^ (2 * k + 1) := by
              rw [show (-t) ^ (2 * k + 1) = ((-1 : ℂ) * t) ^ (2 * k + 1) by ring, mul_pow,
                pow_add]
              rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
              ring
            rw [hneg]; ring
        have he : Function.Injective (fun n : ℕ => 2 * n + 1) := by
          intro i j hij
          simp only at hij
          omega
        have hzero : ∀ n ∉ Set.range (fun n : ℕ => 2 * n + 1),
            (if 2 ∣ n then 0 else 2 * (ch04U n : ℂ) * t ^ n) = 0 := by
          intro n hn
          have h2 : 2 ∣ n := by
            by_contra h
            have hnodd : n % 2 = 1 := by
              have : n % 2 ≠ 0 := by
                intro hmod; exact h (Nat.dvd_of_mod_eq_zero hmod)
              omega
            obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := by
              refine ⟨n / 2, ?_⟩; omega
            exact hn ⟨k, hk.symm⟩
          rw [if_pos h2]
        have h3 : HasSum (fun k : ℕ => 2 * (ch04U (2 * k + 1) : ℂ) * t ^ (2 * k + 1))
            (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) := by
          have := (he.hasSum_iff hzero).mpr h2
          simpa [Function.comp_def] using this
        have h4 : HasSum (fun k : ℕ => 2 * (ch04U (2 * k + 1) : ℂ) * (t * q ^ k))
            (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) := by
          refine h3.congr_fun ?_
          intro k
          rw [pow_add, pow_one, pow_mul, htq]
          ring
        have h5 := h4.mul_right (1 / (2 * t))
        rw [show (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) * (1 / (2 * t)) =
            (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) / (2 * t) by ring] at h5
        have ht2 : (2 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht0
        exact h5.congr_fun (fun k => by
          field_simp [ht2])
      have hprod : (A43 t t / B43 t t - A43 t (-t) / B43 t (-t)) / (2 * t) =
          -(eulerF (q ^ 10) / (qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) *
            thetaPhi (-(q ^ 5)))) := by
        have hq2 : q ^ 2 = t ^ 4 := by rw [← htq]; ring
        have hq3 : q ^ 3 = t ^ 6 := by rw [← htq]; ring
        have hq5 : q ^ 5 = t ^ 10 := by rw [← htq]; ring
        have hq10 : q ^ 10 = t ^ 20 := by rw [← htq]; ring
        have hEu : eulerF (q ^ 10) = E43 t 20 := by
          rw [hq10]; unfold eulerF E43; rw [p71_qPochInf_eq]
        have hn2 : qPochInf (-(q ^ 2)) (q ^ 5) = n43 t 4 := by
          rw [hq2, hq5, p71_qPochInf_eq, n43]
        have hn3 : qPochInf (-(q ^ 3)) (q ^ 5) = n43 t 6 := by
          rw [hq3, hq5, p71_qPochInf_eq, n43]
        have hth : thetaPhi (-(q ^ 5)) = (p43 t 5 * n43 t 5) ^ 2 * E43 t 20 := by
          rw [hq5]; exact v43_htheta t ht ht0
        rw [hEu, hn2, hn3, hth]
        have hB : B43 t t ≠ 0 := v43_B_ne t ht
        have hB' : B43 t (-t) ≠ 0 := v43_B_ne (-t) (by simpa using ht)
        have hsum : A43 t t / B43 t t - A43 t (-t) / B43 t (-t) =
            (A43 t t * B43 t (-t) - A43 t (-t) * B43 t t) / (B43 t t * B43 t (-t)) := by
          rw [div_sub_div _ _ hB hB']; ring
        have hcross : A43 t t * B43 t (-t) - A43 t (-t) * B43 t t =
            -(2 * t * E43 t 2^2 * E43 t 20^2 / (E43 t 4 * E43 t 10)) := by
          rw [show A43 t t * B43 t (-t) - A43 t (-t) * B43 t t =
              -(A43 t (-t) * B43 t t - A43 t t * B43 t (-t)) by ring]
          rw [crossSub t ht ht0]
        rw [hsum, hcross]
        have ht10 : ‖t^10‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
        have hD : ∀ j, 0 < j → D43 t j ≠ 0 := fun j hj => by
          unfold D43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht j hj) (v43_npow t ht 20 (by norm_num))
        have hE20 : E43 t 20 ≠ 0 := by
          unfold E43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
            (v43_npow t ht 20 (by norm_num)) (v43_npow t ht 20 (by norm_num))
        have hD2 := hD 2 (by norm_num)
        have hD4 := hD 4 (by norm_num)
        have hD6 := hD 6 (by norm_num)
        have hD8 := hD 8 (by norm_num)
        have hD10 := hD 10 (by norm_num)
        have hD12 := hD 12 (by norm_num)
        have hD14 := hD 14 (by norm_num)
        have hD16 := hD 16 (by norm_num)
        have hD18 := hD 18 (by norm_num)
        have hp10 : p43 t 10 ≠ 0 := by
          unfold p43
          exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ht10 ht10
        have hE4 : E43 t 4 = D43 t 4 * D43 t 8 * D43 t 12 * D43 t 16 * E43 t 20 :=
          v43_hE4 t ht
        have hP4 : p43 t 4 = D43 t 4 * D43 t 14 := by
          unfold p43 D43
          rw [RNotes.qPochhammerInfinity_even_odd (t^4) (t^10) ht10]
          simp only [show (t^10)^2 = t^20 by ring, show t^4 * t^10 = t^14 by ring]
        have hP6 : p43 t 6 = D43 t 6 * D43 t 16 := by
          unfold p43 D43
          rw [RNotes.qPochhammerInfinity_even_odd (t^6) (t^10) ht10]
          simp only [show (t^10)^2 = t^20 by ring, show t^6 * t^10 = t^16 by ring]
        have h4n4 : p43 t 4 * n43 t 4 = D43 t 8 := by
          unfold p43 n43 D43
          rw [RNotes.qPochhammerInfinity_mul_neg (t^4) (t^10) ht10]
          simp only [show (t^4)^2 = t^8 by ring, show (t^10)^2 = t^20 by ring]
        have h6n6 : p43 t 6 * n43 t 6 = D43 t 12 := by
          unfold p43 n43 D43
          rw [RNotes.qPochhammerInfinity_mul_neg (t^6) (t^10) ht10]
          simp only [show (t^6)^2 = t^12 by ring, show (t^10)^2 = t^20 by ring]
        have hn4' : n43 t 4 = D43 t 8 / (D43 t 4 * D43 t 14) := by
          rw [eq_div_iff (mul_ne_zero hD4 hD14), ← hP4]
          linear_combination h4n4
        have hn6' : n43 t 6 = D43 t 12 / (D43 t 6 * D43 t 16) := by
          rw [eq_div_iff (mul_ne_zero hD6 hD16), ← hP6]
          linear_combination h6n6
        rw [hE4, v43u_hBprod t ht, v43_hp5n5 t ht, v43_hE2 t ht, v43_p2 t ht, v43_p8 t ht,
          v43_hE10 t ht]
        rw [hn4', hn6', hP4, hP6]
        field_simp
      rw [hprod] at hodd
      exact hodd
