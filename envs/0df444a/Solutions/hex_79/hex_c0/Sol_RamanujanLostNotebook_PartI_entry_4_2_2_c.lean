-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:30.626482+00:00
-- url     : https://prove2.me/submissions/392d80e3-ee96-4f21-bfb3-014ea82879da

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_00.hex_d0.Def_RNotes_P2M_PartI_entry_4_2_2_c_aux
import Mathlib
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan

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

private theorem r4Prod_low {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4hStable f) (N : ℕ) :
    r4hLow N (r4hProd f) (∏ i ∈ Finset.range N, f i) :=
  fun d hd => r4hProd_coeff f hf d N hd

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
open RNotesQseries.Pending.JTPFormalPSPentagonal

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

/- Bilateral theta coefficients and the two exact five-sections. -/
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

/- Extract the residue-four section directly, with both bilateral signs. -/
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
end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_2_c`

Title: Five-section v coefficients, residue 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.2, p. 109, eq. (4.2.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (29) 0 q) ∧ Summable (ch04AlternatingTerm 75 (71) 0 q) ∧
    HasSum (fun n : ℕ => (ch04V (5 * n + 2) : ℂ) * q ^ n)
      (-(q ^ 1 * ((∑' n : ℤ, ch04AlternatingTerm 75 (29) 0 q n) - q ^ 7 * (∑' n : ℤ, ch04AlternatingTerm 75 (71) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq29 : ‖(-(q^52)) * (-(q^23))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq71 : ‖(-(q^73)) * (-(q^2))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs29 : Summable (ch04AlternatingTerm 75 (29) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^52)) (-(q^23)) hq29).congr
      (fun n => (e422c_ch04AlternatingTerm_52_23 q n).symm)
  have hs71 : Summable (ch04AlternatingTerm 75 (71) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^73)) (-(q^2)) hq71).congr
      (fun n => (e422c_ch04AlternatingTerm_73_2 q n).symm)
  have htheta29 : (∑' n : ℤ, ch04AlternatingTerm 75 (29) 0 q n) =
      RNotes.ramanujanTheta (-(q^52)) (-(q^23)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (29) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^52)) (-(q^23)) n from
      tsum_congr (fun n => e422c_ch04AlternatingTerm_52_23 q n)]
    rfl
  have htheta71 : (∑' n : ℤ, ch04AlternatingTerm 75 (71) 0 q n) =
      RNotes.ramanujanTheta (-(q^73)) (-(q^2)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (71) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^73)) (-(q^2)) n from
      tsum_congr (fun n => e422c_ch04AlternatingTerm_73_2 q n)]
    rfl
  have hhas : HasSum (fun n : ℕ => (ch04V (5 * n + 2) : ℂ) * q ^ n)
      (-(q ^ 1 * ((RNotes.ramanujanTheta (-(q^52)) (-(q^23))) -
        q ^ 7 * (RNotes.ramanujanTheta (-(q^73)) (-(q^2)))) / eulerF q)) := by
    have hA1 := r4hT_eval 52 23 1 (by decide) (by decide) q hq
    have hB8 := r4hT_eval 2 73 8 (by decide) (by decide) q hq
    have hB8' : r4hEval (r4hT 2 73 8) q (q^8 * RNotes.ramanujanTheta (-(q^73)) (-(q^2))) := by
      rw [← ramanujanTheta_swap (-(q^2)) (-(q^73))]
      exact hB8
    have hprod := r4hEval_mul (r4hEval_add hB8' (e422c_r4Eval_neg hA1)) (r4Partition_eval_e q hq)
    rw [← e422c_sectionR2_eq] at hprod
    unfold r4hEval at hprod
    simp only [e422c_sectionR2_coeff] at hprod
    have hval :
        (q^8 * RNotes.ramanujanTheta (-(q^73)) (-(q^2)) +
            -(q^1 * RNotes.ramanujanTheta (-(q^52)) (-(q^23)))) * (1 / eulerF q) =
          -(q ^ 1 * ((RNotes.ramanujanTheta (-(q^52)) (-(q^23))) -
            q ^ 7 * (RNotes.ramanujanTheta (-(q^73)) (-(q^2)))) / eulerF q) := by
      ring
    rw [hval] at hprod
    exact hprod
  exact ⟨heuler, hs29, hs71, by rw [htheta29, htheta71]; exact hhas⟩
