-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_1_g
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T13:03:03.714026+00:00
-- url     : https://prove2.me/submissions/c7588a8d-e899-4f27-8abd-e5bf0e27d7a2

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_g`

Title: Sign of v coefficients in residue 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.17).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology PowerSeries PowerSeries.WithPiTopology
open RNotes
open RNotesQseries.Pending.JTPFormalPSPentagonal

noncomputable section

private abbrev G4PS := PowerSeries ℂ
private abbrev g4X : G4PS := PowerSeries.X
private def g4F (d : ℕ) : G4PS := 1 - g4X ^ d
private def g4G (d : ℕ) : G4PS :=
  PowerSeries.mk (fun n => if d ∣ n then 1 else 0)

private def g4Good (F : ℕ → G4PS) : Prop :=
  ∀ j k : ℕ, k ≤ j → (F j).coeff k = (1 : G4PS).coeff k

private lemma g4F_low (d k : ℕ) (h : k < d) :
    (g4F d).coeff k = (1 : G4PS).coeff k := by
  simp [g4F, PowerSeries.coeff_X_pow, Nat.ne_of_lt h]

private lemma g4G_low (d k : ℕ) (h : k < d) :
    (g4G d).coeff k = (1 : G4PS).coeff k := by
  rw [g4G, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · simp [hk]
  · have hd : ¬ d ∣ k := fun hd => (not_le_of_gt h) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd)
    simp [hk, hd]

private lemma g4_coeff_mul_congr (A B C D : G4PS) (n : ℕ)
    (hA : ∀ k ≤ n, A.coeff k = C.coeff k)
    (hB : ∀ k ≤ n, B.coeff k = D.coeff k) :
    (A * B).coeff n = (C * D).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private lemma g4_prod_congr (s : Finset ℕ) (A B : ℕ → G4PS) (n : ℕ)
    (h : ∀ j ∈ s, ∀ k ≤ n, (A j).coeff k = (B j).coeff k) :
    (∏ j ∈ s, A j).coeff n = (∏ j ∈ s, B j).coeff n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    apply g4_coeff_mul_congr
    · exact h j (Finset.mem_insert_self _ _)
    · intro k hk
      apply ih k
      intro i hi l hl
      exact h i (Finset.mem_insert_of_mem hi) l (hl.trans hk)

private lemma g4_multipliable (F : ℕ → G4PS) (hF : g4Good F) :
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

private lemma g4_partial_stable (F : ℕ → G4PS) (hF : g4Good F)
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
        _ = ((∏ j ∈ Finset.range M, F j) * (1 : G4PS)).coeff k :=
          g4_coeff_mul_congr _ _ _ _ _ (fun _ _ => rfl)
            (fun l hl => hF M l (by omega))
        _ = _ := by rw [mul_one, ih h]
    · have he : M + 1 = N := by omega
      rw [he]

private lemma g4_partial (F : ℕ → G4PS) (hF : g4Good F)
    (k N : ℕ) (hk : k ≤ N) :
    (∏' j : ℕ, F j).coeff k = (∏ j ∈ Finset.range N, F j).coeff k := by
  have ht := (g4_multipliable F hF).tendsto_prod_tprod_nat
  have hc := ((PowerSeries.WithPiTopology.continuous_coeff ℂ k).tendsto _).comp ht
  have he : Tendsto (fun M : ℕ => (∏ j ∈ Finset.range M, F j).coeff k)
      atTop (nhds ((∏ j ∈ Finset.range N, F j).coeff k)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    exact Filter.eventually_atTop.mpr ⟨N, fun M hM =>
      (g4_partial_stable F hF k N M hk hM).symm⟩
  exact tendsto_nhds_unique hc he

private def g4Sel (s : ℕ → Prop) (F : ℕ → G4PS) (j : ℕ) : G4PS := by
  classical
  exact if s (j+1) then F (j+1) else 1

private def g4P (s : ℕ → Prop) : G4PS := ∏' j : ℕ, g4Sel s g4F j
private def g4I (s : ℕ → Prop) : G4PS := ∏' j : ℕ, g4Sel s g4G j
private def g4AP (r m : ℕ) : G4PS := ∏' j : ℕ, g4F (r + m*j)

private lemma g4_selF_good (s : ℕ → Prop) : g4Good (g4Sel s g4F) := by
  classical
  intro j k hk
  by_cases h : s (j+1)
  · simpa [g4Sel,h] using g4F_low (j+1) k (by omega)
  · simp [g4Sel,h]

private lemma g4_selG_good (s : ℕ → Prop) : g4Good (g4Sel s g4G) := by
  classical
  intro j k hk
  by_cases h : s (j+1)
  · simpa [g4Sel,h] using g4G_low (j+1) k (by omega)
  · simp [g4Sel,h]

private lemma g4_AP_good (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    g4Good (fun j => g4F (r+m*j)) := by
  intro j k hk
  have h := Nat.mul_le_mul_right j (show 1 ≤ m by omega)
  rw [one_mul] at h
  exact g4F_low _ _ (by omega)

private lemma g4_FG (d : ℕ) (hd : 0 < d) : g4F d * g4G d = 1 := by
  rw [mul_comm, g4F, mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_mul_X_pow', g4G, PowerSeries.coeff_mk,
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

private lemma g4_PI (s : ℕ → Prop) : g4P s * g4I s = 1 := by
  classical
  unfold g4P g4I
  rw [← (g4_multipliable _ (g4_selF_good s)).tprod_mul
    (g4_multipliable _ (g4_selG_good s))]
  have he : (fun j : ℕ => g4Sel s g4F j * g4Sel s g4G j) = fun _ => 1 := by
    funext j
    by_cases hj : s (j+1)
    · simp [g4Sel,hj,g4_FG (j+1) (by omega)]
    · simp [g4Sel,hj]
  rw [he, tprod_one]

private lemma g4_union (s t : ℕ → Prop) (h : ∀ k, s k → ¬ t k) :
    g4P s * g4P t = g4P (fun k => s k ∨ t k) := by
  classical
  unfold g4P
  rw [← (g4_multipliable _ (g4_selF_good s)).tprod_mul
    (g4_multipliable _ (g4_selF_good t))]
  apply tprod_congr
  intro j
  by_cases hs : s (j+1)
  · simp [g4Sel,hs,h _ hs]
  · by_cases ht : t (j+1) <;> simp [g4Sel,hs,ht]

private lemma g4_mask_ext (s t : ℕ → Prop) (h : ∀ k, 0 < k → (s k ↔ t k)) :
    g4P s = g4P t := by
  classical
  unfold g4P
  apply tprod_congr
  intro j
  simp only [g4Sel,h _ (by omega : 0 < j+1)]

private lemma g4_AP_mask (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (s : ℕ → Prop) (hs : ∀ k, 0 < k → (s k ↔ ∃ j : ℕ, k = r+m*j)) :
    g4AP r m = g4P s := by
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
  have hsup : Function.mulSupport (g4Sel s g4F) ⊆ Set.range f := by
    intro j hj
    have hsj : s (j+1) := by
      by_contra hn
      exact hj (by simp [g4Sel,hn])
    obtain ⟨l,hl⟩ := (hs (j+1) (by omega)).mp hsj
    exact ⟨l, by have hh := hf l; omega⟩
  unfold g4AP g4P
  calc
    _ = ∏' j : ℕ, g4Sel s g4F (f j) := by
      apply tprod_congr
      intro j
      have hj : s (f j+1) := (hs _ (by omega)).mpr ⟨j,hf j⟩
      rw [g4Sel, if_pos hj, hf]
    _ = _ := hi.tprod_eq hsup

private lemma g4_AP5_1 : g4AP 1 5 = g4P (fun k => k%5=1) := by
  apply g4_AP_mask 1 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP5_2 : g4AP 2 5 = g4P (fun k => k%5=2) := by
  apply g4_AP_mask 2 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP5_3 : g4AP 3 5 = g4P (fun k => k%5=3) := by
  apply g4_AP_mask 3 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP5_4 : g4AP 4 5 = g4P (fun k => k%5=4) := by
  apply g4_AP_mask 4 5 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/5, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP75_22 : g4AP 22 75 = g4P (fun k => k%75=22) := by
  apply g4_AP_mask 22 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP75_53 : g4AP 53 75 = g4P (fun k => k%75=53) := by
  apply g4_AP_mask 53 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP75_47 : g4AP 47 75 = g4P (fun k => k%75=47) := by
  apply g4_AP_mask 47 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP75_28 : g4AP 28 75 = g4P (fun k => k%75=28) := by
  apply g4_AP_mask 28 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_AP75_75 : g4AP 75 75 = g4P (fun k => k%75=0) := by
  apply g4_AP_mask 75 75 (by decide) (by decide)
  intro k hk
  constructor
  · intro h; exact ⟨k/75-1, by omega⟩
  · rintro ⟨j,hj⟩; omega

private lemma g4_all : g4AP 1 1 = g4P (fun _ => True) := by
  unfold g4AP g4P
  apply tprod_congr
  intro j
  simp [g4Sel,add_comm]

-- Analytic evaluation of the ordinary AP product on a small disk.
private def g4Eval (q : ℂ) (A : G4PS) (v : ℂ) : Prop :=
  HasSum (fun n : ℕ => A.coeff n * q^n) v

private lemma g4_eval_one (q : ℂ) : g4Eval q 1 1 := by
  unfold g4Eval
  apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
  intro n
  by_cases hn : n=0 <;> simp [PowerSeries.coeff_one,hn]

private lemma g4_eval_mul {q a b : ℂ} {A B : G4PS}
    (ha : g4Eval q A a) (hb : g4Eval q B b) : g4Eval q (A*B) (a*b) :=
  RNotes.PartIII.Chapter06.Entry_6_4_3_Period.hasSum_coeff_mul643 A B q a b ha hb

private lemma g4_eval_add {q a b : ℂ} {A B : G4PS}
    (ha : g4Eval q A a) (hb : g4Eval q B b) : g4Eval q (A+B) (a+b) := by
  unfold g4Eval at *
  apply (ha.add hb).congr_fun
  intro n
  rw [map_add,add_mul]

private lemma g4_AP_bound (r m N k : ℕ) :
    ‖(∏ j ∈ Finset.range N, g4F (r+m*j)).coeff k‖ ≤ (2:ℝ)^N := by
  induction N generalizing k with
  | zero => by_cases hk : k=0 <;> simp [PowerSeries.coeff_one,hk]
  | succ N ih =>
    rw [Finset.prod_range_succ,pow_succ']
    exact norm_coeff_mul_apFactorPS_complex_le _ _ (by positivity) ih k r m N

private lemma g4_AP_eval (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (q : ℂ) (hq : ‖q‖ < 1/4) :
    g4Eval q (g4AP r m) (qPochhammerInfinity (q^r) (q^m)) := by
  let F : ℕ → G4PS := fun j => g4F (r+m*j)
  have hg : g4Good F := g4_AP_good r m hr hm
  let f : ℕ → ℕ → ℂ := fun N k => (∏ j ∈ Finset.range N, F j).coeff k*q^k
  let g : ℕ → ℂ := fun k => (g4AP r m).coeff k*q^k
  let B : ℕ → ℝ := fun k => (2:ℝ)^k * ‖q‖^k
  have hb : Summable B := by
    have h : 2*‖q‖ < 1 := by linarith
    simpa only [B,mul_pow] using
      summable_geometric_of_lt_one (show 0 ≤ 2*‖q‖ by positivity) h
  have hnorm (N k : ℕ) : ‖(∏ j ∈ Finset.range N,F j).coeff k‖ ≤ (2:ℝ)^k := by
    by_cases h : N ≤ k
    · exact (g4_AP_bound r m N k).trans (pow_le_pow_right₀ (by norm_num) h)
    · rw [g4_partial_stable F hg k k N le_rfl (by omega)]
      exact g4_AP_bound r m k k
  have ht (k : ℕ) : Tendsto (fun N => f N k) atTop (nhds (g k)) := by
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨k, fun N hN => ?_⟩
    dsimp [f,g]
    rw [g4AP, g4_partial F hg k N hN]
  have hdom : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ B k :=
    Filter.Eventually.of_forall fun N k => by
      dsimp [f,B]
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (hnorm N k) (pow_nonneg (norm_nonneg q) _)
  have hlim := tendsto_tsum_of_dominated_convergence hb ht hdom
  have hfinite (N : ℕ) :
      HasSum (f N) (∏ j ∈ Finset.range N, (1-q^(r+m*j))) := by
    induction N with
    | zero => simpa [f, g4Eval] using g4_eval_one q
    | succ N ih =>
      have h := hasSum_coeff_mul_apFactorPS_complex
        (∏ j ∈ Finset.range N, F j) q (∏ j ∈ Finset.range N, (1-q^(r+m*j))) r m N ih
      simpa only [f, Finset.prod_range_succ, F, g4F, apFactorPS] using h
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
    rw [g4AP,g4_partial F hg k k le_rfl,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (g4_AP_bound r m k k) (pow_nonneg (norm_nonneg q) _)
  unfold g4Eval
  rw [← he]
  exact hgs.hasSum

private lemma g4_unique (A B : G4PS) (f : ℂ → ℂ)
    (ha : ∀ q : ℂ, ‖q‖ < 1/4 → g4Eval q A (f q))
    (hb : ∀ q : ℂ, ‖q‖ < 1/4 → g4Eval q B (f q)) : A = B := by
  let r : NNReal := ⟨(1/8:ℝ),by norm_num⟩
  have hr : (0:NNReal) < r := by change (0:ℝ)<1/8; norm_num
  have hn : ‖(1/8:ℂ)‖ = (r:ℝ) := by
    change ‖(1/8:ℂ)‖ = (1/8:ℝ)
    norm_num [norm_div]
  have hball (P : G4PS) (hp : ∀ q : ℂ, ‖q‖ < 1/4 → g4Eval q P (f q)) :
      HasFPowerSeriesOnBall f
        (FormalMultilinearSeries.ofScalars ℂ (fun n => P.coeff n)) 0 (r:ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hr, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h : g4Eval (1/8) P (f (1/8)) := hp _ (by rw [hn]; change (1/8:ℝ)<1/4; norm_num)
      unfold g4Eval at h
      simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,hn] using
        (summable_norm_iff.mpr h.summable)
    · intro q hq
      have ht : ‖q‖ < (r:ℝ) := by
        simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hq
      have hq' : ‖q‖ < 1/4 := ht.trans (by change (1/8:ℝ)<1/4; norm_num)
      simpa only [g4Eval,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add]
        using hp q hq'
  have he := (hball A ha).hasFPowerSeriesAt.eq_formalMultilinearSeries (hball B hb).hasFPowerSeriesAt
  apply PowerSeries.ext
  intro n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) he

-- Bilateral theta coefficients, written as sums over exponent fibers.
private def g4E (a b c : ℕ) (j : ℤ) : ℕ :=
  a*thetaForwardExponent j + b*thetaBackwardExponent j + c

private lemma g4_twiceF (j : ℤ) : 2 * (thetaForwardExponent j : ℤ) = j*(j+1) := by
  rw [thetaForwardExponent_cast,thetaForwardInteger,mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one j)

private lemma g4_twiceB (j : ℤ) : 2 * (thetaBackwardExponent j : ℤ) = j*(j-1) := by
  rw [thetaBackwardExponent_cast,thetaBackwardInteger,mul_comm]
  apply Int.ediv_mul_cancel
  convert Int.two_dvd_mul_add_one (j-1) using 1 <;> ring

private lemma g4_E_twice (a b c : ℕ) (j : ℤ) :
    2*(g4E a b c j : ℤ) = ((a:ℤ)+(b:ℤ))*j*j + ((a:ℤ)-(b:ℤ))*j + 2*c := by
  unfold g4E
  push_cast
  linear_combination (a:ℤ)*g4_twiceF j + (b:ℤ)*g4_twiceB j

private lemma g4_sign (j : ℤ) :
    (-1:ℂ)^(thetaForwardExponent j + thetaBackwardExponent j) = (-1:ℂ)^j := by
  have h : ((thetaForwardExponent j + thetaBackwardExponent j : ℕ):ℤ) = j*j := by
    push_cast
    nlinarith [g4_twiceF j,g4_twiceB j]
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

private def g4Theta (a b c : ℕ) : G4PS :=
  PowerSeries.mk (fun n => ∑' j : ℤ, if g4E a b c j=n then (-1:ℂ)^j else 0)

private lemma g4_theta_eval (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (q : ℂ) (hq : ‖q‖ < 1/4) :
    g4Eval q (g4Theta a b c)
      (q^c*ramanujanTheta (-(q^a)) (-(q^b))) := by
  have hab : ‖(-(q^a)) * (-(q^b))‖ < 1 := by
    rw [show -(q^a)* -(q^b)=q^(a+b) by rw [pow_add]; ring,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (by linarith) (by omega)
  have hs : Summable (ramanujanThetaTerm (-(q^a)) (-(q^b))) :=
    thetaSummable_of_norm_mul_lt_one _ _ hab
  have hterm (j : ℤ) :
      q^c * ramanujanThetaTerm (-(q^a)) (-(q^b)) j =
        (-1:ℂ)^j*q^g4E a b c j := by
    unfold ramanujanThetaTerm g4E
    rw [show -(q^a) = (-1:ℂ) * q^a by ring,
      show -(q^b) = (-1:ℂ) * q^b by ring]
    simp only [mul_pow, ← pow_mul, pow_add]
    have hsign := g4_sign j
    rw [pow_add] at hsign
    calc
      _ = ((-1:ℂ)^thetaForwardExponent j * (-1:ℂ)^thetaBackwardExponent j) *
          (q^(a*thetaForwardExponent j) * q^(b*thetaBackwardExponent j) * q^c) := by ring
      _ = _ := by rw [hsign]
  have hh : HasSum (fun j : ℤ => (-1:ℂ)^j*q^g4E a b c j)
      (q^c*ramanujanTheta (-(q^a)) (-(q^b))) :=
    (hs.hasSum.mul_left (q^c)).congr_fun (fun j => (hterm j).symm)
  have hf := hh.tsum_fiberwise (g4E a b c)
  unfold g4Eval
  apply hf.congr_fun
  intro n
  rw [g4Theta, PowerSeries.coeff_mk, ← tsum_mul_right]
  rw [tsum_subtype (g4E a b c ⁻¹' ({n} : Set ℕ))
    (fun j : ℤ => (-1:ℂ)^j * q^g4E a b c j)]
  apply tsum_congr
  intro j
  by_cases h : g4E a b c j=n
  · rw [Set.indicator_of_mem (by simpa using h : j ∈ (g4E a b c) ⁻¹' ({n} : Set ℕ))]
    simp [h]
  · rw [Set.indicator_of_notMem (by simpa using h : j ∉ (g4E a b c) ⁻¹' ({n} : Set ℕ))]
    simp [h]

private lemma g4_theta_product (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    g4Theta a b 0 = g4AP a (a+b)*g4AP b (a+b)*g4AP (a+b) (a+b) := by
  let f : ℂ → ℂ := fun q => ramanujanTheta (-(q^a)) (-(q^b))
  apply g4_unique _ _ f
  · intro q hq
    simpa [f] using g4_theta_eval a b 0 ha hb q hq
  · intro q hq
    have h := g4_eval_mul
      (g4_eval_mul (g4_AP_eval a (a+b) ha (by omega) q hq)
        (g4_AP_eval b (a+b) hb (by omega) q hq))
      (g4_AP_eval (a+b) (a+b) (by omega) (by omega) q hq)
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

private lemma g4_theta_shift (a b : ℕ) :
    g4Theta a b 1 = g4X * g4Theta a b 0 := by
  apply PowerSeries.ext
  intro n
  rw [← pow_one g4X, PowerSeries.coeff_X_pow_mul']
  simp only [g4Theta,PowerSeries.coeff_mk]
  by_cases hn : 1 ≤ n
  · rw [if_pos hn]
    apply tsum_congr
    intro j
    have he : g4E a b 1 j=n ↔ g4E a b 0 j=n-1 := by unfold g4E; omega
    simp only [he]
  · rw [if_neg hn]
    have he (j : ℤ) : g4E a b 1 j ≠ n := by unfold g4E; omega
    simp [he]

-- Use the denominator-cleared Entry 1.2.1 at lambda=q², x=q.
private def g4T : G4PS := g4Theta 7 8 0 + g4Theta 2 13 1
private def g4D : ℕ → Prop := fun k => k%5=1 ∨ k%5=4
private def g4N : ℕ → Prop := fun k => k%5=2 ∨ k%5=3
private def g4V : G4PS := g4P g4N * g4I g4D

private lemma g4_main : g4T * g4P g4D = g4P g4N * g4AP 5 5 := by
  have hD : g4AP 1 5*g4AP 4 5 = g4P g4D := by
    rw [g4_AP5_1,g4_AP5_4]
    exact g4_union _ _ (by intro k h1 h4; omega)
  have hN : g4AP 2 5*g4AP 3 5 = g4P g4N := by
    rw [g4_AP5_2,g4_AP5_3]
    exact g4_union _ _ (by intro k h2 h3; omega)
  have he : g4T * (g4AP 1 5*g4AP 4 5*g4AP 5 5) =
      g4AP 2 5*g4AP 3 5*g4AP 5 5*g4AP 5 5 := by
    let f : ℂ → ℂ := fun q =>
      (ramanujanTheta (-(q^7)) (-(q^8)) + q*ramanujanTheta (-(q^2)) (-(q^13))) *
      ramanujanTheta (-q) (-(q^4))
    apply g4_unique _ _ f
    · intro q hq
      have h1 := g4_theta_eval 7 8 0 (by decide) (by decide) q hq
      have h2 := g4_theta_eval 2 13 1 (by decide) (by decide) q hq
      have hd := g4_theta_eval 1 4 0 (by decide) (by decide) q hq
      rw [g4_theta_product 1 4 (by decide) (by decide)] at hd
      simpa [f,g4T] using g4_eval_mul (g4_eval_add h1 h2) hd
    · intro q hq
      have hn := g4_theta_eval 2 3 0 (by decide) (by decide) q hq
      rw [g4_theta_product 2 3 (by decide) (by decide)] at hn
      have heul := g4_AP_eval 5 5 (by decide) (by decide) q hq
      have hs : RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain (q^2) q := by
        unfold RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain
        rw [← pow_add,norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) (by linarith) (by decide)
      have h := RNotes.PartI.Chapter01.Entry_1_2_1.crossMultiplied (q^2) q hs
      unfold RNotes.PartI.Chapter01.Entry_1_2_1.crossMultipliedStatement
        RNotes.PartI.Chapter01.Entry_1_2_1.lhs
        RNotes.PartI.Chapter01.Entry_1_2_1.denominator
        RNotes.PartI.Chapter01.Entry_1_2_1.numerator at h
      have hval : f q = ramanujanTheta (-(q^2)) (-(q^3)) *
          qPochhammerInfinity (q^5) (q^5) := by
        simpa [f,eulerFunction,
          show (q^2)^2*q^3=q^7 by ring,
          show q^2*q^6=q^8 by ring,
          show (q^2)^2*q^9=q^13 by ring,
          show q^2*q^2=q^4 by ring,
          show q^2*q=q^3 by ring,
          show q^2*q^3=q^5 by ring] using h
      rw [hval]
      simpa using g4_eval_mul hn heul
  have hconst : (g4AP 5 5).coeff 0 = 1 := by
    unfold g4AP
    rw [g4_partial _ (g4_AP_good 5 5 (by decide) (by decide)) 0 0 le_rfl]
    simp
  have hne : g4AP 5 5 ≠ 0 := by
    intro h; rw [h,map_zero] at hconst; norm_num at hconst
  apply mul_right_cancel₀ hne
  rw [← hD,← hN,← mul_assoc]
  simpa only [mul_assoc] using he

private lemma g4_V_E : g4V * g4AP 5 5 = g4T := by
  have h := congrArg (fun x : G4PS => x*g4I g4D) g4_main
  have hh : g4P g4D*g4I g4D=1 := g4_PI _
  calc
    _ = (g4P g4N*g4AP 5 5)*g4I g4D := by unfold g4V; ring
    _ = (g4T*g4P g4D)*g4I g4D := h.symm
    _ = _ := by rw [mul_assoc,hh,mul_one]

private lemma g4_expand_E :
    g4AP 5 5 = PowerSeries.expand 5 (by decide) (g4AP 1 1) := by
  apply PowerSeries.ext
  intro n
  have ha := g4_partial (fun j => g4F (5+5*j)) (g4_AP_good 5 5 (by decide) (by decide)) n n le_rfl
  have hb : (PowerSeries.expand 5 (by decide) (g4AP 1 1)).coeff n =
      (PowerSeries.expand 5 (by decide) (∏ j ∈ Finset.range n,g4F (1+1*j))).coeff n := by
    simp only [PowerSeries.coeff_expand]
    split_ifs
    · unfold g4AP
      exact g4_partial _ (g4_AP_good 1 1 (by decide) (by decide)) (n/5) n (Nat.div_le_self _ _)
    · rfl
  rw [hb]
  change (∏' j : ℕ, g4F (5+5*j)).coeff n = _
  rw [ha]
  have hprod : (∏ j ∈ Finset.range n, g4F (5+5*j)) =
      PowerSeries.expand 5 (by decide) (∏ j ∈ Finset.range n, g4F (1+1*j)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [g4F, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    change 1 - g4X^(5+5*j) = 1 - g4X^(5*(1+1*j))
    rw [show 5+5*j = 5*(1+1*j) by omega]
  exact congrArg (fun P : G4PS => P.coeff n) hprod

private def g4Res (P : G4PS) : G4PS :=
  PowerSeries.mk (fun n => P.coeff (5*n+3))

private lemma g4_res_add (A B : G4PS) : g4Res (A+B) = g4Res A+g4Res B := by
  ext n
  simp [g4Res]

private lemma g4_res_mul (A B : G4PS) :
    g4Res (PowerSeries.expand 5 (by decide) A * B) = A * g4Res B := by
  classical
  apply PowerSeries.ext
  intro n
  rw [g4Res,PowerSeries.coeff_mk,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  let S := (Finset.HasAntidiagonal.antidiagonal (5*n+3)).filter (fun p : ℕ × ℕ => 5 ∣ p.1)
  have he : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (5*n+3),
      (PowerSeries.expand 5 (by decide) A).coeff p.1 * B.coeff p.2) =
      ∑ p ∈ S,A.coeff (p.1/5)*B.coeff p.2 := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hd : 5 ∣ p.1 <;> simp [PowerSeries.coeff_expand,hd]
  rw [he]
  symm
  refine Finset.sum_bij (fun p _ => (5*p.1,5*p.2+3)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega),dvd_mul_right 5 _⟩
  · intro p hp q hq heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change 5*p.1=5*q.1 at h1
    change 5*p.2+3=5*q.2+3 at h2
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    obtain ⟨hh,hd⟩ := Finset.mem_filter.mp hp
    have hh' := Finset.HasAntidiagonal.mem_antidiagonal.mp hh
    obtain ⟨i,hi⟩ := hd
    have h2 : p.2=5*(n-i)+3 := by omega
    refine ⟨(i,n-i),Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega),?_⟩
    exact Prod.ext hi.symm h2.symm
  · intro p hp
    simp [g4Res]

private lemma g4_sign_minus (j : ℤ) : (-1:ℂ)^(5*j-1) = -((-1:ℂ)^j) := by
  rw [zpow_sub₀ (by norm_num : (-1:ℂ)≠0),zpow_mul,
    show (-1:ℂ)^(5:ℤ)= -1 by norm_num,zpow_one]
  ring

private lemma g4_sign_plus (j : ℤ) : (-1:ℂ)^(5*j+1) = -((-1:ℂ)^j) := by
  rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul,
    show (-1:ℂ)^(5:ℤ)= -1 by norm_num,zpow_one]
  ring

private lemma g4_res_theta1 : g4Res (g4Theta 7 8 0) = -g4Theta 22 53 1 := by
  apply PowerSeries.ext
  intro n
  simp only [g4Res,g4Theta,PowerSeries.coeff_mk,map_neg]
  have hi : Function.Injective (fun j : ℤ => 5*j-1) := by
    intro a b h; change 5*a-1=5*b-1 at h; omega
  have hs : Function.support (fun j : ℤ => if g4E 7 8 0 j=5*n+3 then (-1:ℂ)^j else 0)
      ⊆ Set.range (fun j : ℤ => 5*j-1) := by
    intro j hj
    have he : g4E 7 8 0 j=5*n+3 := by
      by_contra hn; exact hj (by simp [hn])
    have ht := g4_E_twice 7 8 0 j
    rw [he] at ht
    push_cast at ht
    norm_num at ht
    refine ⟨3*(j*j)-2*(n:ℤ)-1, ?_⟩
    change 5*(3*(j*j)-2*(n:ℤ)-1)-1=j
    nlinarith only [ht]
  rw [← hi.tsum_eq hs,← tsum_neg]
  apply tsum_congr
  intro j
  have he : g4E 7 8 0 (5*j-1)=5*g4E 22 53 1 j+3 := by
    have h1 := g4_E_twice 7 8 0 (5*j-1)
    have h2 := g4_E_twice 22 53 1 j
    norm_num at h1 h2
    exact_mod_cast (show (g4E 7 8 0 (5*j-1):ℤ)=5*(g4E 22 53 1 j:ℤ)+3 by nlinarith only [h1,h2])
  by_cases h : g4E 22 53 1 j=n
  · simp [he, h, g4_sign_minus]
  · have hn : 5*g4E 22 53 1 j+3 ≠ 5*n+3 := by omega
    simp [he, h, hn, g4_sign_minus]

private lemma g4_res_theta2 : g4Res (g4Theta 2 13 1) = -g4Theta 47 28 0 := by
  apply PowerSeries.ext
  intro n
  simp only [g4Res,g4Theta,PowerSeries.coeff_mk,map_neg]
  have hi : Function.Injective (fun j : ℤ => 5*j+1) := by
    intro a b h; change 5*a+1=5*b+1 at h; omega
  have hs : Function.support (fun j : ℤ => if g4E 2 13 1 j=5*n+3 then (-1:ℂ)^j else 0)
      ⊆ Set.range (fun j : ℤ => 5*j+1) := by
    intro j hj
    have he : g4E 2 13 1 j=5*n+3 := by
      by_contra hn; exact hj (by simp [hn])
    have ht := g4_E_twice 2 13 1 j
    rw [he] at ht
    push_cast at ht
    norm_num at ht
    refine ⟨3*(j*j)-2*(n:ℤ)-2*j-1, ?_⟩
    change 5*(3*(j*j)-2*(n:ℤ)-2*j-1)+1=j
    nlinarith only [ht]
  rw [← hi.tsum_eq hs,← tsum_neg]
  apply tsum_congr
  intro j
  have he : g4E 2 13 1 (5*j+1)=5*g4E 47 28 0 j+3 := by
    have h1 := g4_E_twice 2 13 1 (5*j+1)
    have h2 := g4_E_twice 47 28 0 j
    norm_num at h1 h2
    exact_mod_cast (show (g4E 2 13 1 (5*j+1):ℤ)=5*(g4E 47 28 0 j:ℤ)+3 by nlinarith only [h1,h2])
  by_cases h : g4E 47 28 0 j=n
  · simp [he, h, g4_sign_plus]
  · have hn : 5*g4E 47 28 0 j+3 ≠ 5*n+3 := by omega
    simp [he, h, hn, g4_sign_plus]

private def g4S (a b : ℕ) : ℕ → Prop := fun k =>
  k%75=a ∨ k%75=b ∨ k%75=0

private lemma g4_complement (s : ℕ → Prop) :
    g4P s * g4P (fun k => ¬s k) = g4AP 1 1 := by
  classical
  rw [g4_union _ _ (by intro k h hn; exact hn h),g4_all]
  apply g4_mask_ext
  intro k hk
  exact ⟨fun _ => True.intro, fun _ => Classical.em (s k)⟩

private lemma g4_theta_A : g4Theta 22 53 0 = g4P (g4S 22 53) := by
  rw [g4_theta_product 22 53 (by decide) (by decide)]
  change g4AP 22 75*g4AP 53 75*g4AP 75 75 = _
  rw [g4_AP75_22,g4_AP75_53,g4_AP75_75,
    g4_union _ _ (by intro k h1 h2; omega),
    g4_union _ _ (by intro k h1 h2; rcases h1 with h1|h1 <;> omega)]
  apply g4_mask_ext
  intro k hk
  unfold g4S
  tauto

private lemma g4_theta_B : g4Theta 47 28 0 = g4P (g4S 47 28) := by
  rw [g4_theta_product 47 28 (by decide) (by decide)]
  change g4AP 47 75*g4AP 28 75*g4AP 75 75 = _
  rw [g4_AP75_47,g4_AP75_28,g4_AP75_75,
    g4_union _ _ (by intro k h1 h2; omega),
    g4_union _ _ (by intro k h1 h2; rcases h1 with h1|h1 <;> omega)]
  apply g4_mask_ext
  intro k hk
  unfold g4S
  tauto

private lemma g4_res_identity :
    g4Res g4V = -(g4X*g4I (fun k => ¬ g4S 22 53 k) +
      g4I (fun k => ¬ g4S 47 28 k)) := by
  have ht := congrArg g4Res g4_V_E
  rw [g4_expand_E,mul_comm g4V _,g4_res_mul,g4T,g4_res_add,
    g4_res_theta1,g4_res_theta2,g4_theta_shift,g4_theta_A,g4_theta_B] at ht
  have hA : g4AP 1 1*g4I (fun k => ¬ g4S 22 53 k) = g4P (g4S 22 53) := by
    rw [← g4_complement (g4S 22 53),mul_assoc,g4_PI,mul_one]
  have hB : g4AP 1 1*g4I (fun k => ¬ g4S 47 28 k) = g4P (g4S 47 28) := by
    rw [← g4_complement (g4S 47 28),mul_assoc,g4_PI,mul_one]
  have hne : g4AP 1 1 ≠ 0 := by
    have hc : (g4AP 1 1).coeff 0=1 := by
      unfold g4AP
      rw [g4_partial _ (g4_AP_good 1 1 (by decide) (by decide)) 0 0 le_rfl]
      simp
    intro h
    rw [h,map_zero] at hc
    norm_num at hc
  apply mul_left_cancel₀ hne
  rw [ht]
  calc
    - (g4X*g4P (g4S 22 53)) + -g4P (g4S 47 28) =
        -(g4X*(g4AP 1 1*g4I (fun k => ¬g4S 22 53 k)) +
          g4AP 1 1*g4I (fun k => ¬g4S 47 28 k)) := by rw [hA,hB]; ring
    _ = _ := by ring

-- Positivity is purely finite: all geometric coefficients are natural,
-- and the factor of degree one can supply the entire desired degree.
private def g4NN (P : G4PS) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, P.coeff n = (a:ℂ)

private lemma g4NN_one : g4NN 1 := by
  intro n
  by_cases h : n=0
  · exact ⟨1,by simp [PowerSeries.coeff_one,h]⟩
  · exact ⟨0,by simp [PowerSeries.coeff_one,h]⟩

private lemma g4NN_G (d : ℕ) : g4NN (g4G d) := by
  intro n
  by_cases h : d ∣ n
  · exact ⟨1,by simp [g4G,h]⟩
  · exact ⟨0,by simp [g4G,h]⟩

private lemma g4NN_mul (P Q : G4PS) (hp : g4NN P) (hq : g4NN Q) : g4NN (P*Q) := by
  classical
  choose a ha using hp
  choose b hb using hq
  intro n
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,a p.1*b p.2,?_⟩
  rw [PowerSeries.coeff_mul,Nat.cast_sum]
  simp_rw [ha,hb,Nat.cast_mul]

private lemma g4NN_prod (s : Finset ℕ) (F : ℕ → G4PS)
    (hf : ∀ j ∈ s, g4NN (F j)) : g4NN (∏ j ∈ s,F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using g4NN_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact g4NN_mul _ _ (hf j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma g4_I_nn (s : ℕ → Prop) : g4NN (g4I s) := by
  classical
  intro n
  unfold g4I
  rw [g4_partial _ (g4_selG_good s) n n le_rfl]
  apply g4NN_prod _ _ _ n
  intro j hj
  by_cases hs : s (j+1)
  · simpa [g4Sel,hs] using g4NN_G (j+1)
  · simpa [g4Sel,hs] using g4NN_one

private lemma g4_I_const (s : ℕ → Prop) : (g4I s).coeff 0 = 1 := by
  unfold g4I
  rw [g4_partial _ (g4_selG_good s) 0 0 le_rfl]
  simp

private lemma g4_I_pos (s : ℕ → Prop) (hs : s 1) (n : ℕ) :
    ∃ a : ℕ, 0 < a ∧ (g4I s).coeff n = (a:ℂ) := by
  classical
  let t : ℕ → Prop := fun k => s k ∧ k≠1
  have he : g4I s = g4G 1*g4I t := by
    have hsingle : Multipliable (fun j : ℕ => g4Sel (fun k => k=1) g4G j) :=
      g4_multipliable _ (g4_selG_good _)
    have hval : (∏' j : ℕ, g4Sel (fun k => k=1) g4G j) = g4G 1 := by
      rw [tprod_eq_mulSingle 0]
      · simp [g4Sel]
      · intro j hj
        simp [g4Sel, hj]
    rw [← hval]
    unfold g4I
    rw [← hsingle.tprod_mul (g4_multipliable _ (g4_selG_good t))]
    apply tprod_congr
    intro j
    by_cases hj : j=0
    · subst j; simp [g4Sel,t,hs]
    · by_cases h : s (j+1) <;> simp [g4Sel, t, hj, h]
  choose a ha using g4_I_nn t
  have ha0 : a 0=1 := by
    have h := ha 0
    rw [g4_I_const] at h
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
    simp [g4G,ha]

-- Exact bridge to the supplied polynomial truncation.
private def g4Poly (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else
    if k%5=2 ∨ k%5=3 then 1-(Polynomial.X : Polynomial ℤ)^k
    else ∑ j ∈ Finset.range (N+1),(Polynomial.X : Polynomial ℤ)^(k*j)

private def g4Map : Polynomial ℤ →+* G4PS :=
  (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom

private lemma g4_map_X : g4Map Polynomial.X = g4X := by
  simp [g4Map]

private lemma g4_geom_coeff (N d k : ℕ) (hd : 0 < d) (hk : k ≤ N) :
    (g4Map (∑ j ∈ Finset.range (N+1),(Polynomial.X : Polynomial ℤ)^(d*j))).coeff k =
      (g4G d).coeff k := by
  simp only [map_sum,map_pow,g4_map_X,PowerSeries.coeff_X_pow,g4G,PowerSeries.coeff_mk]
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

private lemma g4_poly_factor (N j k : ℕ) (hk : k ≤ N) :
    (g4Sel g4N g4F j * g4Sel g4D g4G j).coeff k =
      (g4Map (g4Poly N (j+1))).coeff k := by
  classical
  have hlt := Nat.mod_lt (j+1) (by decide : 0<5)
  interval_cases h : (j+1)%5
  · simp [g4Sel,g4N,g4D,g4Poly,h]
  · simpa [g4Sel,g4N,g4D,g4Poly,h] using
      (g4_geom_coeff N (j+1) k (by omega) hk).symm
  · simp [g4Sel,g4N,g4D,g4Poly,h,g4F,g4_map_X]
  · simp [g4Sel,g4N,g4D,g4Poly,h,g4F,g4_map_X]
  · simpa [g4Sel,g4N,g4D,g4Poly,h] using
      (g4_geom_coeff N (j+1) k (by omega) hk).symm

private lemma g4_V_coeff (N : ℕ) : g4V.coeff N = (ch04V N : ℂ) := by
  classical
  have h1 : g4V.coeff N =
      ((∏ j ∈ Finset.range N,g4Sel g4N g4F j)*
        (∏ j ∈ Finset.range N,g4Sel g4D g4G j)).coeff N := by
    unfold g4V g4P g4I
    exact g4_coeff_mul_congr _ _ _ _ N
      (fun k hk => g4_partial _ (g4_selF_good g4N) k N hk)
      (fun k hk => g4_partial _ (g4_selG_good g4D) k N hk)
  rw [h1,← Finset.prod_mul_distrib]
  have hp := g4_prod_congr (Finset.range N)
    (fun j => g4Sel g4N g4F j*g4Sel g4D g4G j)
    (fun j => g4Map (g4Poly N (j+1))) N
    (fun j hj k hk => g4_poly_factor N j k hk)
  rw [hp,← map_prod]
  have hpoly : (∏ j ∈ Finset.range N,g4Poly N (j+1)) = ch04ProductTrunc false N := by
    unfold ch04ProductTrunc
    refine Finset.prod_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega,by have h:=Finset.mem_range.mp hj; omega⟩
    · intro i hi j hj h; omega
    · intro k hk
      have h := Finset.mem_Icc.mp hk
      exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
    · intro j hj
      simp [g4Poly]
  rw [hpoly]
  simp [g4Map, ch04V, PowerSeries.coeff_map, Polynomial.coeff_coe,
    Polynomial.coeToPowerSeries.ringHom_apply]

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology PowerSeries PowerSeries.WithPiTopology
open RNotes
open RNotesQseries.Pending.JTPFormalPSPentagonal
theorem solution (n : ℕ) :
    ch04V (5 * n + 3) < 0 := by
  have h := congrArg (fun P : G4PS => P.coeff n) g4_res_identity
  have hleft : (g4Res g4V).coeff n = (ch04V (5*n+3):ℂ) := by
    rw [g4Res,PowerSeries.coeff_mk,g4_V_coeff]
  rw [hleft,map_neg,map_add] at h
  have hb : (¬g4S 47 28 1) := by norm_num [g4S]
  obtain ⟨b,hbpos,hbcoeff⟩ := g4_I_pos (fun k => ¬g4S 47 28 k) hb n
  have hx : g4NN g4X := by
    intro k
    by_cases hk : k=1
    · exact ⟨1,by simp [PowerSeries.coeff_X,hk]⟩
    · exact ⟨0,by simp [PowerSeries.coeff_X,hk]⟩
  obtain ⟨a,ha⟩ := g4NN_mul _ _ hx (g4_I_nn (fun k => ¬g4S 22 53 k)) n
  rw [ha,hbcoeff] at h
  have hr := congrArg Complex.re h
  simp at hr
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast hbpos
  have haR : (0:ℝ) ≤ (a:ℝ) := by positivity
  exact_mod_cast (show (ch04V (5*n+3):ℝ) < 0 by linarith only [hr, hbR, haR])
