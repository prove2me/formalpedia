-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_g
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:42.543003+00:00
-- url     : https://prove2.me/submissions/dfd68fdc-9f3e-4648-b928-0dd049af34b1

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_g`

Title: Sign of u coefficients in residue 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.33).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology PowerSeries PowerSeries.WithPiTopology
open RNotes
open RNotesQseries.Pending.JTPFormalPSPentagonal

noncomputable section

private abbrev U42PS := PowerSeries ℂ
private abbrev u42X : U42PS := PowerSeries.X
private def u42F (d : ℕ) : U42PS := 1 - u42X ^ d
private def u42G (d : ℕ) : U42PS :=
  PowerSeries.mk (fun n => if d ∣ n then 1 else 0)

private def u42Good (F : ℕ → U42PS) : Prop :=
  ∀ j k : ℕ, k ≤ j → (F j).coeff k = (1 : U42PS).coeff k

private lemma u42F_low (d k : ℕ) (h : k < d) :
    (u42F d).coeff k = (1 : U42PS).coeff k := by
  simp [u42F, PowerSeries.coeff_X_pow, Nat.ne_of_lt h]

private lemma u42G_low (d k : ℕ) (h : k < d) :
    (u42G d).coeff k = (1 : U42PS).coeff k := by
  rw [u42G, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · simp [hk]
  · have hd : ¬ d ∣ k := fun hd => (not_le_of_gt h) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd)
    simp [hk, hd]

private lemma u42_coeff_mul_congr (A B C D : U42PS) (n : ℕ)
    (hA : ∀ k ≤ n, A.coeff k = C.coeff k)
    (hB : ∀ k ≤ n, B.coeff k = D.coeff k) :
    (A * B).coeff n = (C * D).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private lemma u42_prod_congr (s : Finset ℕ) (A B : ℕ → U42PS) (n : ℕ)
    (h : ∀ j ∈ s, ∀ k ≤ n, (A j).coeff k = (B j).coeff k) :
    (∏ j ∈ s, A j).coeff n = (∏ j ∈ s, B j).coeff n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    apply u42_coeff_mul_congr
    · exact h j (Finset.mem_insert_self _ _)
    · intro k hk
      apply ih k
      intro i hi l hl
      exact h i (Finset.mem_insert_of_mem hi) l (hl.trans hk)

private lemma u42_multipliable (F : ℕ → U42PS) (hF : u42Good F) :
    Multipliable F := by
  have he : F = fun j => 1 + (F j - 1) := by
    funext j
    ring
  rw [he]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k =>
    Filter.eventually_atTop.mpr ⟨k, ?_⟩
  intro j hj
  have h : (↑(k+1) : ENat) ≤ (F j - 1).order :=
    PowerSeries.nat_le_order _ _ (fun l hl => by
      rw [map_sub, hF j l (by omega), sub_self])
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) h

private lemma u42_partial_stable (F : ℕ → U42PS) (hF : u42Good F)
    (k N M : ℕ) (hk : k ≤ N) (hNM : N ≤ M) :
    (∏ j ∈ Finset.range M, F j).coeff k =
      (∏ j ∈ Finset.range N, F j).coeff k := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst N
    rfl
  | succ M ih =>
    by_cases h : N ≤ M
    · rw [Finset.prod_range_succ]
      calc
        _ = ((∏ j ∈ Finset.range M, F j) * (1 : U42PS)).coeff k :=
          u42_coeff_mul_congr _ _ _ _ _ (fun _ _ => rfl)
            (fun l hl => hF M l (by omega))
        _ = _ := by rw [mul_one, ih h]
    · have he : M + 1 = N := by omega
      rw [he]

private lemma u42_partial (F : ℕ → U42PS) (hF : u42Good F)
    (k N : ℕ) (hk : k ≤ N) :
    (∏' j : ℕ, F j).coeff k = (∏ j ∈ Finset.range N, F j).coeff k := by
  have ht := (u42_multipliable F hF).tendsto_prod_tprod_nat
  have hc := ((PowerSeries.WithPiTopology.continuous_coeff ℂ k).tendsto _).comp ht
  have he : Tendsto (fun M : ℕ => (∏ j ∈ Finset.range M, F j).coeff k)
      atTop (nhds ((∏ j ∈ Finset.range N, F j).coeff k)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    exact Filter.eventually_atTop.mpr ⟨N, fun M hM =>
      (u42_partial_stable F hF k N M hk hM).symm⟩
  exact tendsto_nhds_unique hc he

private def u42Sel (s : ℕ → Prop) (F : ℕ → U42PS) (j : ℕ) : U42PS := by
  classical
  exact if s (j+1) then F (j+1) else 1

private def u42P (s : ℕ → Prop) : U42PS := ∏' j : ℕ, u42Sel s u42F j
private def u42I (s : ℕ → Prop) : U42PS := ∏' j : ℕ, u42Sel s u42G j
private def u42AP (r m : ℕ) : U42PS := ∏' j : ℕ, u42F (r + m*j)

private lemma u42_selF_good (s : ℕ → Prop) : u42Good (u42Sel s u42F) := by
  classical
  intro j k hk
  by_cases h : s (j+1)
  · simpa [u42Sel,h] using u42F_low (j+1) k (by omega)
  · simp [u42Sel,h]

private lemma u42_selG_good (s : ℕ → Prop) : u42Good (u42Sel s u42G) := by
  classical
  intro j k hk
  by_cases h : s (j+1)
  · simpa [u42Sel,h] using u42G_low (j+1) k (by omega)
  · simp [u42Sel,h]

private lemma u42_AP_good (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    u42Good (fun j => u42F (r+m*j)) := by
  intro j k hk
  have h := Nat.mul_le_mul_right j (show 1 ≤ m by omega)
  rw [one_mul] at h
  exact u42F_low _ _ (by omega)

private lemma u42_FG (d : ℕ) (hd : 0 < d) : u42F d * u42G d = 1 := by
  rw [mul_comm, u42F, mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_mul_X_pow', u42G, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases h : d ≤ n
  · rw [if_pos h, PowerSeries.coeff_mk]
    have hv : d ∣ n ↔ d ∣ n-d := by
      constructor
      · intro hnd
        exact Nat.dvd_sub hnd (dvd_refl d)
      · intro hnd
        have he := dvd_add hnd (dvd_refl d)
        rwa [Nat.sub_add_cancel h] at he
    have hn : n ≠ 0 := by omega
    rw [if_neg hn]
    by_cases hdvd : d ∣ n
    · simp [hdvd, hv.mp hdvd]
    · have hdvd' : ¬ d ∣ n-d := fun h' => hdvd (hv.mpr h')
      simp [hdvd, hdvd']
  · rw [if_neg h, sub_zero]
    by_cases hn : n = 0
    · simp [hn]
    · have hnd : ¬ d ∣ n := fun ht => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ht)
      simp [hnd,hn]

private lemma u42_PI (s : ℕ → Prop) : u42P s * u42I s = 1 := by
  classical
  unfold u42P u42I
  rw [← (u42_multipliable _ (u42_selF_good s)).tprod_mul
    (u42_multipliable _ (u42_selG_good s))]
  have he : (fun j : ℕ => u42Sel s u42F j * u42Sel s u42G j) = fun _ => 1 := by
    funext j
    by_cases hj : s (j+1)
    · simp [u42Sel,hj,u42_FG (j+1) (by omega)]
    · simp [u42Sel,hj]
  rw [he, tprod_one]

private lemma u42_union (s t : ℕ → Prop) (h : ∀ k, s k → ¬ t k) :
    u42P s * u42P t = u42P (fun k => s k ∨ t k) := by
  classical
  unfold u42P
  rw [← (u42_multipliable _ (u42_selF_good s)).tprod_mul
    (u42_multipliable _ (u42_selF_good t))]
  apply tprod_congr
  intro j
  by_cases hs : s (j+1)
  · simp [u42Sel,hs,h _ hs]
  · by_cases ht : t (j+1) <;> simp [u42Sel,hs,ht]

private lemma u42_mask_ext (s t : ℕ → Prop) (h : ∀ k, 0 < k → (s k ↔ t k)) :
    u42P s = u42P t := by
  classical
  unfold u42P
  apply tprod_congr
  intro j
  simp only [u42Sel,h _ (by omega : 0 < j+1)]

private lemma u42_AP_mask (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (s : ℕ → Prop) (hs : ∀ k, 0 < k → (s k ↔ ∃ j : ℕ, k = r+m*j)) :
    u42AP r m = u42P s := by
  classical
  let f : ℕ → ℕ := fun j => r+m*j-1
  have hf (j : ℕ) : f j + 1 = r+m*j := by
    dsimp [f]
    omega
  have hi : Function.Injective f := by
    intro i j hij
    have he := congrArg (fun n : ℕ => n+1) hij
    rw [hf,hf] at he
    have hmul : m*i = m*j := by omega
    exact mul_left_cancel₀ (Nat.ne_of_gt hm) hmul
  have hsup : Function.mulSupport (u42Sel s u42F) ⊆ Set.range f := by
    intro j hj
    have hsj : s (j+1) := by
      by_contra hn
      exact hj (by simp [u42Sel,hn])
    obtain ⟨l,hl⟩ := (hs (j+1) (by omega)).mp hsj
    exact ⟨l, by have hh := hf l; omega⟩
  unfold u42AP u42P
  calc
    _ = ∏' j : ℕ, u42Sel s u42F (f j) := by
      apply tprod_congr
      intro j
      have hj : s (f j+1) := (hs _ (by omega)).mpr ⟨j,hf j⟩
      rw [u42Sel, if_pos hj, hf]
    _ = _ := hi.tprod_eq hsup

private lemma u42_AP5_1 : u42AP 1 5 = u42P (fun k => k%5=1) := by
  apply u42_AP_mask 1 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP5_2 : u42AP 2 5 = u42P (fun k => k%5=2) := by
  apply u42_AP_mask 2 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP5_3 : u42AP 3 5 = u42P (fun k => k%5=3) := by
  apply u42_AP_mask 3 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP5_4 : u42AP 4 5 = u42P (fun k => k%5=4) := by
  apply u42_AP_mask 4 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP75_4 : u42AP 4 75 = u42P (fun k => k%75=4) := by
  apply u42_AP_mask 4 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP75_71 : u42AP 71 75 = u42P (fun k => k%75=71) := by
  apply u42_AP_mask 71 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP75_46 : u42AP 46 75 = u42P (fun k => k%75=46) := by
  apply u42_AP_mask 46 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP75_29 : u42AP 29 75 = u42P (fun k => k%75=29) := by
  apply u42_AP_mask 29 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_AP75_75 : u42AP 75 75 = u42P (fun k => k%75=0) := by
  apply u42_AP_mask 75 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75-1, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma u42_all : u42AP 1 1 = u42P (fun _ => True) := by
  unfold u42AP u42P
  apply tprod_congr
  intro j
  simp [u42Sel,add_comm]

-- Analytic evaluation of the ordinary AP product on a small disk.
private def u42Eval (q : ℂ) (A : U42PS) (v : ℂ) : Prop :=
  HasSum (fun n : ℕ => A.coeff n * q^n) v

private lemma u42_eval_one (q : ℂ) : u42Eval q 1 1 := by
  unfold u42Eval
  apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
  intro n
  by_cases hn : n=0 <;> simp [PowerSeries.coeff_one,hn]

private lemma u42_eval_mul {q a b : ℂ} {A B : U42PS}
    (ha : u42Eval q A a) (hb : u42Eval q B b) : u42Eval q (A*B) (a*b) :=
  RNotes.PartIII.Chapter06.Entry_6_4_3_Period.hasSum_coeff_mul643 A B q a b ha hb

private lemma u42_eval_add {q a b : ℂ} {A B : U42PS}
    (ha : u42Eval q A a) (hb : u42Eval q B b) : u42Eval q (A+B) (a+b) := by
  unfold u42Eval at *
  apply (ha.add hb).congr_fun
  intro n
  rw [map_add,add_mul]

private lemma u42_AP_bound (r m N k : ℕ) :
    ‖(∏ j ∈ Finset.range N, u42F (r+m*j)).coeff k‖ ≤ (2:ℝ)^N := by
  induction N generalizing k with
  | zero => by_cases hk : k=0 <;> simp [PowerSeries.coeff_one,hk]
  | succ N ih =>
    rw [Finset.prod_range_succ,pow_succ']
    exact norm_coeff_mul_apFactorPS_complex_le _ _ (by positivity) ih k r m N

private lemma u42_AP_eval (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (q : ℂ) (hq : ‖q‖ < 1/4) :
    u42Eval q (u42AP r m) (qPochhammerInfinity (q^r) (q^m)) := by
  let F : ℕ → U42PS := fun j => u42F (r+m*j)
  have hg : u42Good F := u42_AP_good r m hr hm
  let f : ℕ → ℕ → ℂ := fun N k => (∏ j ∈ Finset.range N, F j).coeff k*q^k
  let g : ℕ → ℂ := fun k => (u42AP r m).coeff k*q^k
  let B : ℕ → ℝ := fun k => (2:ℝ)^k * ‖q‖^k
  have hb : Summable B := by
    have h : 2*‖q‖ < 1 := by linarith
    simpa only [B,mul_pow] using
      summable_geometric_of_lt_one (show 0 ≤ 2*‖q‖ by positivity) h
  have hnorm (N k : ℕ) : ‖(∏ j ∈ Finset.range N,F j).coeff k‖ ≤ (2:ℝ)^k := by
    by_cases h : N ≤ k
    · exact (u42_AP_bound r m N k).trans (pow_le_pow_right₀ (by norm_num) h)
    · rw [u42_partial_stable F hg k k N le_rfl (by omega)]
      exact u42_AP_bound r m k k
  have ht (k : ℕ) : Tendsto (fun N => f N k) atTop (nhds (g k)) := by
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨k, fun N hN => ?_⟩
    dsimp [f,g]
    rw [u42AP, u42_partial F hg k N hN]
  have hdom : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ B k :=
    Filter.Eventually.of_forall fun N k => by
      dsimp [f,B]
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (hnorm N k) (pow_nonneg (norm_nonneg q) _)
  have hlim := tendsto_tsum_of_dominated_convergence hb ht hdom
  have hfinite (N : ℕ) :
      HasSum (f N) (∏ j ∈ Finset.range N, (1-q^(r+m*j))) := by
    induction N with
    | zero => simpa [f, u42Eval] using u42_eval_one q
    | succ N ih =>
      have h := hasSum_coeff_mul_apFactorPS_complex
        (∏ j ∈ Finset.range N, F j) q (∏ j ∈ Finset.range N, (1-q^(r+m*j))) r m N ih
      simpa only [f, Finset.prod_range_succ, F, u42F, apFactorPS] using h
  have hqm : ‖q^m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (by linarith) (Nat.ne_of_gt hm)
  have hprod := (qPochhammer_converges (q^r) (q^m) hqm).multipliable.tendsto_prod_tprod_nat
  have hlim2 : Tendsto (fun N => ∑' k, f N k) atTop
      (nhds (qPochhammerInfinity (q^r) (q^m))) := by
    change Tendsto (fun N => ∑' k, f N k) atTop
      (nhds (∏' j : ℕ, qPochhammerFactor (q^r) (q^m) j))
    apply hprod.congr
    intro N
    rw [(hfinite N).tsum_eq]
    apply Finset.prod_congr rfl
    intro j hj
    simp [qPochhammerFactor,pow_add,pow_mul]
  have he := tendsto_nhds_unique hlim hlim2
  have hgs : Summable g := by
    apply hb.of_norm_bounded
    intro k
    dsimp [g,B]
    rw [u42AP,u42_partial F hg k k le_rfl,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (u42_AP_bound r m k k) (pow_nonneg (norm_nonneg q) _)
  unfold u42Eval
  rw [← he]
  exact hgs.hasSum

private lemma u42_unique (A B : U42PS) (f : ℂ → ℂ)
    (ha : ∀ q : ℂ, ‖q‖ < 1/4 → u42Eval q A (f q))
    (hb : ∀ q : ℂ, ‖q‖ < 1/4 → u42Eval q B (f q)) : A = B := by
  let r : NNReal := ⟨(1/8:ℝ),by norm_num⟩
  have hr : (0:NNReal) < r := by change (0:ℝ)<1/8; norm_num
  have hn : ‖(1/8:ℂ)‖ = (r:ℝ) := by
    change ‖(1/8:ℂ)‖ = (1/8:ℝ)
    norm_num [norm_div]
  have hball (P : U42PS) (hp : ∀ q : ℂ, ‖q‖ < 1/4 → u42Eval q P (f q)) :
      HasFPowerSeriesOnBall f
        (FormalMultilinearSeries.ofScalars ℂ (fun n => P.coeff n)) 0 (r:ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hr, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h : u42Eval (1/8) P (f (1/8)) := hp _ (by rw [hn]; change (1/8:ℝ)<1/4; norm_num)
      unfold u42Eval at h
      simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,hn] using
        (summable_norm_iff.mpr h.summable)
    · intro q hq
      have ht : ‖q‖ < (r:ℝ) := by
        simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hq
      have hq' : ‖q‖ < 1/4 := ht.trans (by change (1/8:ℝ)<1/4; norm_num)
      simpa only [u42Eval,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add]
        using hp q hq'
  have he := (hball A ha).hasFPowerSeriesAt.eq_formalMultilinearSeries (hball B hb).hasFPowerSeriesAt
  apply PowerSeries.ext
  intro n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) he

-- Bilateral theta coefficients, written as sums over exponent fibers.
private def u42E (a b c : ℕ) (j : ℤ) : ℕ :=
  a*thetaForwardExponent j + b*thetaBackwardExponent j + c

private lemma u42_twiceF (j : ℤ) : 2 * (thetaForwardExponent j : ℤ) = j*(j+1) := by
  rw [thetaForwardExponent_cast,thetaForwardInteger,mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one j)

private lemma u42_twiceB (j : ℤ) : 2 * (thetaBackwardExponent j : ℤ) = j*(j-1) := by
  rw [thetaBackwardExponent_cast,thetaBackwardInteger,mul_comm]
  apply Int.ediv_mul_cancel
  convert Int.two_dvd_mul_add_one (j-1) using 1 <;> ring

private lemma u42_E_twice (a b c : ℕ) (j : ℤ) :
    2*(u42E a b c j : ℤ) = ((a:ℤ)+(b:ℤ))*j*j + ((a:ℤ)-(b:ℤ))*j + 2*c := by
  unfold u42E
  push_cast
  linear_combination (a:ℤ)*u42_twiceF j + (b:ℤ)*u42_twiceB j

private lemma u42_sign (j : ℤ) :
    (-1:ℂ)^(thetaForwardExponent j + thetaBackwardExponent j) = (-1:ℂ)^j := by
  have h : ((thetaForwardExponent j + thetaBackwardExponent j : ℕ):ℤ) = j*j := by
    push_cast
    nlinarith [u42_twiceF j,u42_twiceB j]
  rw [← zpow_natCast,h]
  rcases Int.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he : Even j := ⟨k,hk⟩
    have he' : Even (j*j) := ⟨k*j,by rw [hk]; ring⟩
    simp [neg_one_zpow_eq_ite,he,he']
  · have ho : ¬ Even j := by rintro ⟨l,hl⟩; omega
    have ho' : ¬ Even (j*j) := by
      rintro ⟨l,hl⟩
      rw [hk] at hl
      ring_nf at hl
      omega
    simp [neg_one_zpow_eq_ite,ho,ho']

private def u42Theta (a b c : ℕ) : U42PS :=
  PowerSeries.mk (fun n => ∑' j : ℤ, if u42E a b c j=n then (-1:ℂ)^j else 0)

private lemma u42_theta_eval (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (q : ℂ) (hq : ‖q‖ < 1/4) :
    u42Eval q (u42Theta a b c)
      (q^c*ramanujanTheta (-(q^a)) (-(q^b))) := by
  have hab : ‖(-(q^a)) * (-(q^b))‖ < 1 := by
    rw [show -(q^a)* -(q^b)=q^(a+b) by rw [pow_add]; ring,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (by linarith) (by omega)
  have hs : Summable (ramanujanThetaTerm (-(q^a)) (-(q^b))) :=
    thetaSummable_of_norm_mul_lt_one _ _ hab
  have hterm (j : ℤ) :
      q^c * ramanujanThetaTerm (-(q^a)) (-(q^b)) j =
        (-1:ℂ)^j*q^u42E a b c j := by
    unfold ramanujanThetaTerm u42E
    rw [show -(q^a) = (-1:ℂ) * q^a by ring,
      show -(q^b) = (-1:ℂ) * q^b by ring]
    simp only [mul_pow, ← pow_mul, pow_add]
    have hsign := u42_sign j
    rw [pow_add] at hsign
    calc
      _ = ((-1:ℂ)^thetaForwardExponent j * (-1:ℂ)^thetaBackwardExponent j) *
          (q^(a*thetaForwardExponent j) * q^(b*thetaBackwardExponent j) * q^c) := by ring
      _ = _ := by rw [hsign]
  have hh : HasSum (fun j : ℤ => (-1:ℂ)^j*q^u42E a b c j)
      (q^c*ramanujanTheta (-(q^a)) (-(q^b))) :=
    (hs.hasSum.mul_left (q^c)).congr_fun (fun j => (hterm j).symm)
  have hf := hh.tsum_fiberwise (u42E a b c)
  unfold u42Eval
  apply hf.congr_fun
  intro n
  rw [u42Theta, PowerSeries.coeff_mk, ← tsum_mul_right]
  rw [tsum_subtype (u42E a b c ⁻¹' ({n} : Set ℕ))
    (fun j : ℤ => (-1:ℂ)^j * q^u42E a b c j)]
  apply tsum_congr
  intro j
  by_cases h : u42E a b c j=n
  · rw [Set.indicator_of_mem (by simpa using h : j ∈ (u42E a b c) ⁻¹' ({n} : Set ℕ))]
    simp [h]
  · rw [Set.indicator_of_notMem (by simpa using h : j ∉ (u42E a b c) ⁻¹' ({n} : Set ℕ))]
    simp [h]

private lemma u42_theta_product (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    u42Theta a b 0 = u42AP a (a+b)*u42AP b (a+b)*u42AP (a+b) (a+b) := by
  let f : ℂ → ℂ := fun q => ramanujanTheta (-(q^a)) (-(q^b))
  apply u42_unique _ _ f
  · intro q hq
    simpa [f] using u42_theta_eval a b 0 ha hb q hq
  · intro q hq
    have h := u42_eval_mul
      (u42_eval_mul (u42_AP_eval a (a+b) ha (by omega) q hq)
        (u42_AP_eval b (a+b) hb (by omega) q hq))
      (u42_AP_eval (a+b) (a+b) (by omega) (by omega) q hq)
    have he : f q = qPochhammerInfinity (q^a) (q^(a+b)) *
        qPochhammerInfinity (q^b) (q^(a+b)) *
          qPochhammerInfinity (q^(a+b)) (q^(a+b)) := by
      by_cases hz : q=0
      · subst q
        simp [f,zero_pow (Nat.ne_of_gt ha),zero_pow (Nat.ne_of_gt hb),
          zero_pow (show a+b≠0 by omega),ramanujanTheta_right_zero,
          qPochhammerInfinity,qPochhammerFactor]
      · have hprod : -(q^a)* -(q^b)=q^(a+b) := by rw [pow_add]; ring
        have hnorm : ‖-(q^a)* -(q^b)‖ < 1 := by
          rw [hprod,norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) (by linarith) (by omega)
        unfold f
        rw [ramanujanTheta_eq_thetaProduct _ _
          (neg_ne_zero.mpr (pow_ne_zero _ hz)) (neg_ne_zero.mpr (pow_ne_zero _ hz)) hnorm,
          ramanujanThetaProduct,hprod,neg_neg,neg_neg]
    rw [he]
    exact h

private lemma u42_theta_shift (a b c : ℕ) :
    u42Theta a b c = u42X^c * u42Theta a b 0 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [u42Theta,PowerSeries.coeff_mk]
  by_cases hn : c ≤ n
  · rw [if_pos hn]
    apply tsum_congr
    intro j
    have he : u42E a b c j=n ↔ u42E a b 0 j=n-c := by unfold u42E; omega
    simp only [he]
  · rw [if_neg hn]
    have he (j : ℤ) : u42E a b c j ≠ n := by unfold u42E; omega
    simp [he]

-- The Q numerator, specialized at lambda = 1.
private def u42T : U42PS := u42Theta 4 11 0 - u42Theta 1 14 1
private def u42D : ℕ → Prop := fun k => k%5=2 ∨ k%5=3
private def u42N : ℕ → Prop := fun k => k%5=1 ∨ k%5=4
private def u42U : U42PS := u42P u42N * u42I u42D

private lemma u42_eval_sub {q a b : ℂ} {A B : U42PS}
    (ha : u42Eval q A a) (hb : u42Eval q B b) : u42Eval q (A-B) (a-b) := by
  unfold u42Eval at *
  apply (ha.sub hb).congr_fun
  intro n
  rw [map_sub,sub_mul]

private lemma u42_main : u42T * u42P u42D = u42P u42N * u42AP 5 5 := by
  have hD : u42AP 2 5*u42AP 3 5 = u42P u42D := by
    rw [u42_AP5_2,u42_AP5_3]
    exact u42_union _ _ (by intro k h2 h3; omega)
  have hN : u42AP 1 5*u42AP 4 5 = u42P u42N := by
    rw [u42_AP5_1,u42_AP5_4]
    exact u42_union _ _ (by intro k h1 h4; omega)
  have he : u42T * (u42AP 2 5*u42AP 3 5*u42AP 5 5) =
      u42AP 1 5*u42AP 4 5*u42AP 5 5*u42AP 5 5 := by
    let f : ℂ → ℂ := fun q =>
      (ramanujanTheta (-(q^4)) (-(q^11)) - q*ramanujanTheta (-q) (-(q^14))) *
      ramanujanTheta (-(q^2)) (-(q^3))
    apply u42_unique _ _ f
    · intro q hq
      have h1 := u42_theta_eval 4 11 0 (by decide) (by decide) q hq
      have h2 := u42_theta_eval 1 14 1 (by decide) (by decide) q hq
      have hd := u42_theta_eval 2 3 0 (by decide) (by decide) q hq
      rw [u42_theta_product 2 3 (by decide) (by decide)] at hd
      simpa [f,u42T] using u42_eval_mul (u42_eval_sub h1 h2) hd
    · intro q hq
      have hn := u42_theta_eval 1 4 0 (by decide) (by decide) q hq
      rw [u42_theta_product 1 4 (by decide) (by decide)] at hn
      have heul := u42_AP_eval 5 5 (by decide) (by decide) q hq
      have hval : f q = ramanujanTheta (-q) (-(q^4)) *
          qPochhammerInfinity (q^5) (q^5) := by
        by_cases hz : q = 0
        · subst q
          simp [f,ramanujanTheta_right_zero,qPochhammerInfinity,qPochhammerFactor]
        · have h := RNotes.PartI.Chapter01.Entry_1_3_1_Products.NQ_core q
            (by linarith : ‖q‖ < 1) hz
          simpa only [f,RNotes.PartI.Chapter01.Entry_1_2_2.NQ,
            one_pow,one_mul,eulerFunction] using h
      rw [hval]
      simpa using u42_eval_mul hn heul
  have hconst : (u42AP 5 5).coeff 0 = 1 := by
    unfold u42AP
    rw [u42_partial _ (u42_AP_good 5 5 (by decide) (by decide)) 0 0 le_rfl]
    simp
  have hne : u42AP 5 5 ≠ 0 := by
    intro h; rw [h,map_zero] at hconst; norm_num at hconst
  apply mul_right_cancel₀ hne
  rw [← hD,← hN,← mul_assoc]
  simpa only [mul_assoc] using he

private lemma u42_U_E : u42U * u42AP 5 5 = u42T := by
  have h := congrArg (fun x : U42PS => x*u42I u42D) u42_main
  have hh : u42P u42D*u42I u42D=1 := u42_PI _
  calc
    _ = (u42P u42N*u42AP 5 5)*u42I u42D := by unfold u42U; ring
    _ = (u42T*u42P u42D)*u42I u42D := h.symm
    _ = _ := by rw [mul_assoc,hh,mul_one]

private lemma u42_expand_E :
    u42AP 5 5 = PowerSeries.expand 5 (by decide) (u42AP 1 1) := by
  apply PowerSeries.ext
  intro n
  have ha := u42_partial (fun j => u42F (5+5*j)) (u42_AP_good 5 5 (by decide) (by decide)) n n le_rfl
  have hb : (PowerSeries.expand 5 (by decide) (u42AP 1 1)).coeff n =
      (PowerSeries.expand 5 (by decide) (∏ j ∈ Finset.range n,u42F (1+1*j))).coeff n := by
    simp only [PowerSeries.coeff_expand]
    split_ifs
    · unfold u42AP
      exact u42_partial _ (u42_AP_good 1 1 (by decide) (by decide)) (n/5) n (Nat.div_le_self _ _)
    · rfl
  rw [hb]
  change (∏' j : ℕ, u42F (5+5*j)).coeff n = _
  rw [ha]
  have hprod : (∏ j ∈ Finset.range n, u42F (5+5*j)) =
      PowerSeries.expand 5 (by decide) (∏ j ∈ Finset.range n, u42F (1+1*j)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [u42F, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    change 1 - u42X^(5+5*j) = 1 - u42X^(5*(1+1*j))
    rw [show 5+5*j = 5*(1+1*j) by omega]
  exact congrArg (fun P : U42PS => P.coeff n) hprod

private def u42Res (P : U42PS) : U42PS :=
  PowerSeries.mk (fun n => P.coeff (5*n+2))

private lemma u42_res_add (A B : U42PS) : u42Res (A+B) = u42Res A+u42Res B := by
  ext n
  simp [u42Res]

private lemma u42_res_mul (A B : U42PS) :
    u42Res (PowerSeries.expand 5 (by decide) A * B) = A * u42Res B := by
  classical
  apply PowerSeries.ext
  intro n
  rw [u42Res,PowerSeries.coeff_mk,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  let S := (Finset.HasAntidiagonal.antidiagonal (5*n+2)).filter (fun p : ℕ × ℕ => 5 ∣ p.1)
  have he : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (5*n+2),
      (PowerSeries.expand 5 (by decide) A).coeff p.1 * B.coeff p.2) =
      ∑ p ∈ S,A.coeff (p.1/5)*B.coeff p.2 := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hd : 5 ∣ p.1 <;> simp [PowerSeries.coeff_expand,hd]
  rw [he]
  symm
  refine Finset.sum_bij (fun p _ => (5*p.1,5*p.2+2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega),dvd_mul_right 5 _⟩
  · intro p hp q hq heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change 5*p.1=5*q.1 at h1
    change 5*p.2+2=5*q.2+2 at h2
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    obtain ⟨hh,hd⟩ := Finset.mem_filter.mp hp
    have hh' := Finset.HasAntidiagonal.mem_antidiagonal.mp hh
    obtain ⟨i,hi⟩ := hd
    have h2 : p.2=5*(n-i)+2 := by omega
    refine ⟨(i,n-i),Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega),?_⟩
    exact Prod.ext hi.symm h2.symm
  · intro p hp
    simp [u42Res]

private lemma u42_res_sub (A B : U42PS) : u42Res (A-B) = u42Res A-u42Res B := by
  ext n
  simp [u42Res]

private lemma u42_sign_even (j : ℤ) : (-1:ℂ)^(5*j-2) = (-1:ℂ)^j := by
  rw [zpow_sub₀ (by norm_num : (-1:ℂ)≠0),zpow_mul,
    show (-1:ℂ)^(5:ℤ)= -1 by norm_num,
    show (-1:ℂ)^(2:ℤ)=1 by norm_num,div_one]

private lemma u42_sign_plus (j : ℤ) : (-1:ℂ)^(5*j+1) = -((-1:ℂ)^j) := by
  rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul,
    show (-1:ℂ)^(5:ℤ)= -1 by norm_num,zpow_one]
  ring

-- The congruences on the doubled exponents select j = -2 and 1 mod 5.
private lemma u42_res_theta1 : u42Res (u42Theta 4 11 0) = u42Theta 4 71 7 := by
  apply PowerSeries.ext
  intro n
  simp only [u42Res,u42Theta,PowerSeries.coeff_mk]
  have hi : Function.Injective (fun j : ℤ => 5*j-2) := by
    intro a b h; change 5*a-2=5*b-2 at h; omega
  have hs : Function.support (fun j : ℤ => if u42E 4 11 0 j=5*n+2 then (-1:ℂ)^j else 0)
      ⊆ Set.range (fun j : ℤ => 5*j-2) := by
    intro j hj
    have he : u42E 4 11 0 j=5*n+2 := by
      by_contra hn; exact hj (by simp [hn])
    have ht := u42_E_twice 4 11 0 j
    rw [he] at ht
    push_cast at ht
    norm_num at ht
    refine ⟨9*(j*j)-4*j-6*(n:ℤ)-2, ?_⟩
    change 5*(9*(j*j)-4*j-6*(n:ℤ)-2)-2=j
    nlinarith only [ht]
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro j
  have he : u42E 4 11 0 (5*j-2)=5*u42E 4 71 7 j+2 := by
    have h1 := u42_E_twice 4 11 0 (5*j-2)
    have h2 := u42_E_twice 4 71 7 j
    norm_num at h1 h2
    exact_mod_cast (show (u42E 4 11 0 (5*j-2):ℤ)=5*(u42E 4 71 7 j:ℤ)+2 by nlinarith only [h1,h2])
  by_cases h : u42E 4 71 7 j=n
  · simp [he, h, u42_sign_even]
  · have hn : 5*u42E 4 71 7 j+2 ≠ 5*n+2 := by omega
    simp [he, h, hn, u42_sign_even]

private lemma u42_res_theta2 : u42Res (u42Theta 1 14 1) = -u42Theta 46 29 0 := by
  apply PowerSeries.ext
  intro n
  simp only [u42Res,u42Theta,PowerSeries.coeff_mk,map_neg]
  have hi : Function.Injective (fun j : ℤ => 5*j+1) := by
    intro a b h; change 5*a+1=5*b+1 at h; omega
  have hs : Function.support (fun j : ℤ => if u42E 1 14 1 j=5*n+2 then (-1:ℂ)^j else 0)
      ⊆ Set.range (fun j : ℤ => 5*j+1) := by
    intro j hj
    have he : u42E 1 14 1 j=5*n+2 := by
      by_contra hn; exact hj (by simp [hn])
    have ht := u42_E_twice 1 14 1 j
    rw [he] at ht
    push_cast at ht
    norm_num at ht
    refine ⟨6*(j*j)-5*j-4*(n:ℤ)-1, ?_⟩
    change 5*(6*(j*j)-5*j-4*(n:ℤ)-1)+1=j
    nlinarith only [ht]
  rw [← hi.tsum_eq hs,← tsum_neg]
  apply tsum_congr
  intro j
  have he : u42E 1 14 1 (5*j+1)=5*u42E 46 29 0 j+2 := by
    have h1 := u42_E_twice 1 14 1 (5*j+1)
    have h2 := u42_E_twice 46 29 0 j
    norm_num at h1 h2
    exact_mod_cast (show (u42E 1 14 1 (5*j+1):ℤ)=5*(u42E 46 29 0 j:ℤ)+2 by nlinarith only [h1,h2])
  by_cases h : u42E 46 29 0 j=n
  · simp [he, h, u42_sign_plus]
  · have hn : 5*u42E 46 29 0 j+2 ≠ 5*n+2 := by omega
    simp [he, h, hn, u42_sign_plus]

private def u42S (a b : ℕ) : ℕ → Prop := fun k =>
  k%75=a ∨ k%75=b ∨ k%75=0

private lemma u42_complement (s : ℕ → Prop) :
    u42P s * u42P (fun k => ¬s k) = u42AP 1 1 := by
  classical
  rw [u42_union _ _ (by intro k h hn; exact hn h),u42_all]
  apply u42_mask_ext
  intro k hk
  exact ⟨fun _ => True.intro, fun _ => Classical.em (s k)⟩

private lemma u42_theta_A : u42Theta 4 71 0 = u42P (u42S 4 71) := by
  rw [u42_theta_product 4 71 (by decide) (by decide)]
  change u42AP 4 75*u42AP 71 75*u42AP 75 75 = _
  rw [u42_AP75_4,u42_AP75_71,u42_AP75_75,
    u42_union _ _ (by intro k h1 h2; omega),
    u42_union _ _ (by intro k h1 h2; rcases h1 with h1|h1 <;> omega)]
  apply u42_mask_ext
  intro k hk
  unfold u42S
  tauto

private lemma u42_theta_B : u42Theta 46 29 0 = u42P (u42S 46 29) := by
  rw [u42_theta_product 46 29 (by decide) (by decide)]
  change u42AP 46 75*u42AP 29 75*u42AP 75 75 = _
  rw [u42_AP75_46,u42_AP75_29,u42_AP75_75,
    u42_union _ _ (by intro k h1 h2; omega),
    u42_union _ _ (by intro k h1 h2; rcases h1 with h1|h1 <;> omega)]
  apply u42_mask_ext
  intro k hk
  unfold u42S
  tauto

private lemma u42_res_identity :
    u42Res u42U = u42X^7*u42I (fun k => ¬ u42S 4 71 k) +
      u42I (fun k => ¬ u42S 46 29 k) := by
  have ht := congrArg u42Res u42_U_E
  rw [u42_expand_E,mul_comm u42U _,u42_res_mul,u42T,u42_res_sub,
    u42_res_theta1,u42_res_theta2,sub_neg_eq_add,
    u42_theta_shift 4 71 7,u42_theta_A,u42_theta_B] at ht
  have hA : u42AP 1 1*u42I (fun k => ¬ u42S 4 71 k) = u42P (u42S 4 71) := by
    rw [← u42_complement (u42S 4 71),mul_assoc,u42_PI,mul_one]
  have hB : u42AP 1 1*u42I (fun k => ¬ u42S 46 29 k) = u42P (u42S 46 29) := by
    rw [← u42_complement (u42S 46 29),mul_assoc,u42_PI,mul_one]
  have hne : u42AP 1 1 ≠ 0 := by
    have hc : (u42AP 1 1).coeff 0=1 := by
      unfold u42AP
      rw [u42_partial _ (u42_AP_good 1 1 (by decide) (by decide)) 0 0 le_rfl]
      simp
    intro h
    rw [h,map_zero] at hc
    norm_num at hc
  apply mul_left_cancel₀ hne
  rw [ht,← hA,← hB] <;> ring

-- Positivity is purely finite: all geometric coefficients are natural,
-- and the factor of degree one can supply the entire desired degree.
private def u42NN (P : U42PS) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, P.coeff n = (a:ℂ)

private lemma u42NN_one : u42NN 1 := by
  intro n
  by_cases h : n=0
  · exact ⟨1,by simp [PowerSeries.coeff_one,h]⟩
  · exact ⟨0,by simp [PowerSeries.coeff_one,h]⟩

private lemma u42NN_G (d : ℕ) : u42NN (u42G d) := by
  intro n
  by_cases h : d ∣ n
  · exact ⟨1,by simp [u42G,h]⟩
  · exact ⟨0,by simp [u42G,h]⟩

private lemma u42NN_mul (P Q : U42PS) (hp : u42NN P) (hq : u42NN Q) : u42NN (P*Q) := by
  classical
  choose a ha using hp
  choose b hb using hq
  intro n
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,a p.1*b p.2,?_⟩
  rw [PowerSeries.coeff_mul,Nat.cast_sum]
  simp_rw [ha,hb,Nat.cast_mul]

private lemma u42NN_prod (s : Finset ℕ) (F : ℕ → U42PS)
    (hf : ∀ j ∈ s, u42NN (F j)) : u42NN (∏ j ∈ s,F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using u42NN_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact u42NN_mul _ _ (hf j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma u42_I_nn (s : ℕ → Prop) : u42NN (u42I s) := by
  classical
  intro n
  unfold u42I
  rw [u42_partial _ (u42_selG_good s) n n le_rfl]
  apply u42NN_prod _ _ _ n
  intro j hj
  by_cases hs : s (j+1)
  · simpa [u42Sel,hs] using u42NN_G (j+1)
  · simpa [u42Sel,hs] using u42NN_one

private lemma u42_I_const (s : ℕ → Prop) : (u42I s).coeff 0 = 1 := by
  unfold u42I
  rw [u42_partial _ (u42_selG_good s) 0 0 le_rfl]
  simp

private lemma u42_I_pos (s : ℕ → Prop) (hs : s 1) (n : ℕ) :
    ∃ a : ℕ, 0 < a ∧ (u42I s).coeff n = (a:ℂ) := by
  classical
  let t : ℕ → Prop := fun k => s k ∧ k≠1
  have he : u42I s = u42G 1*u42I t := by
    have hsingle : Multipliable (fun j : ℕ => u42Sel (fun k => k=1) u42G j) :=
      u42_multipliable _ (u42_selG_good _)
    have hval : (∏' j : ℕ, u42Sel (fun k => k=1) u42G j) = u42G 1 := by
      rw [tprod_eq_mulSingle 0]
      · simp [u42Sel]
      · intro j hj
        simp [u42Sel, hj]
    rw [← hval]
    unfold u42I
    rw [← hsingle.tprod_mul (u42_multipliable _ (u42_selG_good t))]
    apply tprod_congr
    intro j
    by_cases hj : j=0
    · subst j; simp [u42Sel,t,hs]
    · by_cases h : s (j+1) <;> simp [u42Sel, t, hj, h]
  choose a ha using u42_I_nn t
  have ha0 : a 0=1 := by
    have h := ha 0
    rw [u42_I_const] at h
    exact_mod_cast h.symm
  let S := Finset.HasAntidiagonal.antidiagonal n
  refine ⟨∑ p ∈ S,a p.2,?_ ,?_⟩
  · have hm : (n,0) ∈ S := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
    have h := Finset.single_le_sum (f := fun p : ℕ × ℕ => a p.2)
      (fun i hi => Nat.zero_le _) hm
    change a 0 ≤ _ at h
    omega
  · rw [he,PowerSeries.coeff_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp [u42G,ha]

-- Exact bridge to the supplied polynomial truncation.
private def u42Poly (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else
    if k%5=1 ∨ k%5=4 then 1-(Polynomial.X : Polynomial ℤ)^k
    else ∑ j ∈ Finset.range (N+1),(Polynomial.X : Polynomial ℤ)^(k*j)

private def u42Map : Polynomial ℤ →+* U42PS :=
  (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom

private lemma u42_map_X : u42Map Polynomial.X = u42X := by
  simp [u42Map]

private lemma u42_geom_coeff (N d k : ℕ) (hd : 0 < d) (hk : k ≤ N) :
    (u42Map (∑ j ∈ Finset.range (N+1),(Polynomial.X : Polynomial ℤ)^(d*j))).coeff k =
      (u42G d).coeff k := by
  simp only [map_sum,map_pow,u42_map_X,PowerSeries.coeff_X_pow,u42G,PowerSeries.coeff_mk]
  by_cases h : d ∣ k
  · obtain ⟨j,hj⟩ := h
    rw [if_pos ⟨j,hj⟩,Finset.sum_eq_single j]
    · simp [hj]
    · intro i hi hne
      exact if_neg (fun he => hne (mul_left_cancel₀ (Nat.ne_of_gt hd) (he.symm.trans hj)))
    · intro hn
      have hle : j ≤ d*j := by simpa using Nat.mul_le_mul_right j (show 1≤d by omega)
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun i hi => if_neg (fun he => h ⟨i,he⟩))

private lemma u42_poly_factor (N j k : ℕ) (hk : k ≤ N) :
    (u42Sel u42N u42F j * u42Sel u42D u42G j).coeff k =
      (u42Map (u42Poly N (j+1))).coeff k := by
  classical
  have hlt := Nat.mod_lt (j+1) (by decide : 0<5)
  interval_cases h : (j+1)%5
  · simp [u42Sel,u42N,u42D,u42Poly,h]
  · simp [u42Sel,u42N,u42D,u42Poly,h,u42F,u42_map_X]
  · simpa [u42Sel,u42N,u42D,u42Poly,h] using
      (u42_geom_coeff N (j+1) k (by omega) hk).symm
  · simpa [u42Sel,u42N,u42D,u42Poly,h] using
      (u42_geom_coeff N (j+1) k (by omega) hk).symm
  · simp [u42Sel,u42N,u42D,u42Poly,h,u42F,u42_map_X]

private lemma u42_U_coeff (N : ℕ) : u42U.coeff N = (ch04U N : ℂ) := by
  classical
  have h1 : u42U.coeff N =
      ((∏ j ∈ Finset.range N,u42Sel u42N u42F j)*
        (∏ j ∈ Finset.range N,u42Sel u42D u42G j)).coeff N := by
    unfold u42U u42P u42I
    exact u42_coeff_mul_congr _ _ _ _ N
      (fun k hk => u42_partial _ (u42_selF_good u42N) k N hk)
      (fun k hk => u42_partial _ (u42_selG_good u42D) k N hk)
  rw [h1,← Finset.prod_mul_distrib]
  have hp := u42_prod_congr (Finset.range N)
    (fun j => u42Sel u42N u42F j*u42Sel u42D u42G j)
    (fun j => u42Map (u42Poly N (j+1))) N
    (fun j hj k hk => u42_poly_factor N j k hk)
  rw [hp,← map_prod]
  have hpoly : (∏ j ∈ Finset.range N,u42Poly N (j+1)) = ch04ProductTrunc true N := by
    unfold ch04ProductTrunc
    refine Finset.prod_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega,by have h:=Finset.mem_range.mp hj; omega⟩
    · intro i hi j hj h; omega
    · intro k hk
      have h := Finset.mem_Icc.mp hk
      exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
    · intro j hj
      simp [u42Poly]
  rw [hpoly]
  simp [u42Map, ch04U, PowerSeries.coeff_map, Polynomial.coeff_coe,
    Polynomial.coeToPowerSeries.ringHom_apply]

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology PowerSeries PowerSeries.WithPiTopology
open RNotes
open RNotesQseries.Pending.JTPFormalPSPentagonal
theorem solution (n : ℕ) :
    0 < ch04U (5 * n + 2) := by
  have h := congrArg (fun P : U42PS => P.coeff n) u42_res_identity
  have hleft : (u42Res u42U).coeff n = (ch04U (5*n+2):ℂ) := by
    rw [u42Res,PowerSeries.coeff_mk,u42_U_coeff]
  rw [hleft,map_add] at h
  have hb : (¬u42S 46 29 1) := by norm_num [u42S]
  obtain ⟨b,hbpos,hbcoeff⟩ := u42_I_pos (fun k => ¬u42S 46 29 k) hb n
  have hx : u42NN (u42X^7) := by
    intro k
    by_cases hk : k=7
    · exact ⟨1,by simp [PowerSeries.coeff_X_pow,hk]⟩
    · exact ⟨0,by simp [PowerSeries.coeff_X_pow,hk]⟩
  obtain ⟨a,ha⟩ := u42NN_mul _ _ hx (u42_I_nn (fun k => ¬u42S 4 71 k)) n
  rw [ha,hbcoeff] at h
  have hr := congrArg Complex.re h
  simp at hr
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast hbpos
  have haR : (0:ℝ) ≤ (a:ℝ) := by positivity
  exact_mod_cast (show (0:ℝ) < (ch04U (5*n+2):ℝ) by linarith only [hr,hbR,haR])
