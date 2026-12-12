-- Prove2me | solution 1 for AffineStorage.Ruin.rho_zero_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T05:59:14.774632+00:00
-- url     : https://prove2.me/submissions/814a6917-472b-4dd9-ab7f-b4b8c18dc6b9

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

-- Self-contained submission for child `AffineStorage.Ruin.rho_zero_lt_one` (R5: ϱ(0) < 1).
-- Local dependencies (Laplace, Eq2Path, Phi, PayOff) are inlined whole-file minus import lines.

-- ==== inlined module Laplace ====

open MeasureTheory Filter Set
open scoped Topology Pointwise

namespace AffineStorage.Ruin

/-- Integral substitution `u = ϑx` on `(0,∞)` for `ϑ > 0`. -/
theorem laplace_subst (f : ℝ → ℝ) (ϑ : ℝ) (hϑ : 0 < ϑ) :
    (∫ x in Set.Ioi 0, ϑ * Real.exp (-(ϑ * x)) * f x)
      = ∫ y in Set.Ioi 0, Real.exp (-y) * f (y / ϑ) := by
  have hsm : (ϑ : ℝ) • (Set.Ioi (0:ℝ)) = Set.Ioi 0 := by
    rw [LinearOrderedField.smul_Ioi hϑ, mul_zero]
  have h := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
      (fun y : ℝ => Real.exp (-y) * f (y / ϑ)) (Set.Ioi (0:ℝ)) hϑ
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h
  rw [show (fun x : ℝ => Real.exp (-(ϑ * x)) * f (ϑ * x / ϑ)) = (fun x => Real.exp (-(ϑ * x)) * f x) from by
    funext x; rw [mul_div_cancel_left₀ _ hϑ.ne']] at h
  rw [hsm] at h
  have h2 : (∫ x in Set.Ioi 0, ϑ * Real.exp (-(ϑ * x)) * f x)
      = ϑ * ∫ x in Set.Ioi 0, Real.exp (-(ϑ * x)) * f x := by
    rw [← integral_const_mul]
    simp only [mul_assoc]
  rw [h2, h, mul_inv_cancel_left₀ hϑ.ne']

/-- **Laplace–Abel limit.** If `f` is measurable, bounded by `1` on `[0,∞)` and has right limit
`L` at `0`, then `ϑ ↦ ∫₀^∞ ϑ e^{-ϑx} f(x) dx` tends to `L` as `ϑ → ∞`. -/
theorem tendsto_laplace (f : ℝ → ℝ) (hm : Measurable f)
    (hb : ∀ x, 0 ≤ x → |f x| ≤ 1) (L : ℝ)
    (hL : Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 L)) :
    Tendsto (fun ϑ : ℝ => ∫ x in Set.Ioi 0, ϑ * Real.exp (-(ϑ * x)) * f x) atTop (𝓝 L) := by
  -- the substituted form converges to `L` by dominated convergence
  have key : Tendsto (fun ϑ : ℝ => ∫ y in Set.Ioi 0, Real.exp (-y) * f (y / ϑ))
      atTop (𝓝 L) := by
    have hmain := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0:ℝ))) (l := atTop)
      (F := fun ϑ y => Real.exp (-y) * f (y / ϑ))
      (f := fun y => Real.exp (-y) * L)
      (bound := fun y => Real.exp (-y))
      (by
        filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with ϑ hϑ
        exact ((Real.measurable_exp.comp measurable_neg).mul
          (hm.comp ((measurable_id.div_const ϑ)))).aestronglyMeasurable)
      (by
        filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with ϑ hϑ
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall (fun y hy => ?_)
        have hy' : (0:ℝ) < y := hy
        have hpos : (0:ℝ) < y / ϑ := div_pos hy' hϑ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-y))]
        have h1 : |f (y / ϑ)| ≤ 1 := hb (y / ϑ) hpos.le
        have h2 : (0:ℝ) < Real.exp (-y) := Real.exp_pos (-y)
        calc Real.exp (-y) * |f (y / ϑ)| ≤ Real.exp (-y) * 1 := by
              exact mul_le_mul_of_nonneg_left h1 h2.le
          _ = Real.exp (-y) := mul_one _)
      (integrableOn_exp_neg_Ioi 0)
      (by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall (fun y hy => ?_)
        have hy' : (0:ℝ) < y := hy
        have hdiv : Tendsto (fun ϑ : ℝ => y / ϑ) atTop (𝓝[Set.Ici 0] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h1 : Tendsto (fun ϑ : ℝ => y * ϑ⁻¹) atTop (𝓝 (y * 0)) :=
              tendsto_const_nhds.mul tendsto_inv_atTop_zero
            simpa [div_eq_mul_inv] using h1
          · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with ϑ hϑ
            exact div_nonneg hy'.le hϑ.le
        exact (hL.comp hdiv).const_mul (Real.exp (-y)))
    have hint : (∫ y in Set.Ioi 0, Real.exp (-y) * L) = L := by
      rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    simpa only [hint] using hmain
  refine Filter.Tendsto.congr' ?_ key
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with ϑ hϑ
  exact (laplace_subst f ϑ hϑ).symm

/-- The `ContinuousWithinAt` form of `tendsto_laplace`. -/
theorem exp_approx_identity (f : ℝ → ℝ) (hm : Measurable f)
    (hb : ∀ x, 0 ≤ x → |f x| ≤ 1) (hc : ContinuousWithinAt f (Set.Ici 0) 0) :
    Tendsto (fun ϑ : ℝ => ∫ x in Set.Ioi 0, ϑ * Real.exp (-(ϑ * x)) * f x)
      atTop (𝓝 (f 0)) :=
  tendsto_laplace f hm hb (f 0) hc

end AffineStorage.Ruin

-- ==== inlined module Eq2Path ====
open MeasureTheory ProbabilityTheory Filter Topology
open AffineStorage.Ruin

/-! ### Counting functions of an increasing sequence of epochs -/

lemma affRuin2_cnt_mem {S : ℕ → ℝ} (hex : ∀ b, ∃ n, b < S n) (t : ℝ) :
    t < S (sInf {n | t < S n}) := Nat.sInf_mem (hex t)

lemma affRuin2_cnt_lt {S : ℕ → ℝ} (t : ℝ) {n : ℕ} (hn : n < sInf {n | t < S n}) : S n ≤ t :=
  not_lt.mp (Nat.notMem_of_lt_sInf hn)

/-- The counting function is constant on `[t, S (N t))`. -/
lemma affRuin2_cnt_right {S : ℕ → ℝ} (hex : ∀ b, ∃ n, b < S n) (t s : ℝ) (hts : t ≤ s)
    (hs : s < S (sInf {n | t < S n})) : sInf {n | s < S n} = sInf {n | t < S n} := by
  refine le_antisymm (Nat.sInf_le hs) ?_
  by_contra h
  push Not at h
  have h1 := affRuin2_cnt_lt (S := S) t h
  have h2 := affRuin2_cnt_mem hex s
  linarith

/-- Just left of `t`, the counting function equals the "strictly before" count. -/
lemma affRuin2_cnt_left {S : ℕ → ℝ} (hmono : StrictMono S) (hex : ∀ b, ∃ n, b < S n) (t : ℝ) :
    ∃ lb < t, ∀ s ∈ Set.Ioo lb t, sInf {n | s < S n} = sInf {n | t ≤ S n} := by
  have hexb : ({n | t ≤ S n} : Set ℕ).Nonempty := by
    obtain ⟨n, hn⟩ := hex t; exact ⟨n, hn.le⟩
  have hK : t ≤ S (sInf {n | t ≤ S n}) := Nat.sInf_mem hexb
  have hbelow : ∀ n, n < sInf {n | t ≤ S n} → S n < t :=
    fun n hn => not_le.mp (Nat.notMem_of_lt_sInf hn)
  rcases Nat.eq_zero_or_pos (sInf {n | t ≤ S n}) with h0 | hpos
  · refine ⟨t - 1, by linarith, fun s hs => ?_⟩
    rw [h0] at hK ⊢
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show s < S 0 by linarith [hs.2]))
  · set K := sInf {n | t ≤ S n} with hK_def
    refine ⟨S (K - 1), hbelow _ (by omega), fun s hs => ?_⟩
    refine le_antisymm (Nat.sInf_le (show s < S K by linarith [hs.2])) ?_
    by_contra h
    push Not at h
    have hmem := Nat.sInf_mem (show ({n | s < S n} : Set ℕ).Nonempty from hex s)
    have : S (sInf {n | s < S n}) ≤ S (K - 1) := hmono.monotone (by omega)
    simp only [Set.mem_setOf_eq] at hmem
    linarith [hs.1]

lemma affRuin2_cnt_at {S : ℕ → ℝ} (hmono : StrictMono S) (n : ℕ) :
    sInf {m | S n < S m} = n + 1 := by
  refine le_antisymm (Nat.sInf_le (show S n < S (n + 1) from hmono (Nat.lt_succ_self n))) ?_
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (show ({m | S n < S m} : Set ℕ).Nonempty from ⟨n + 1, hmono (Nat.lt_succ_self n)⟩)
  simp only [Set.mem_setOf_eq] at hmem
  have : S (sInf {m | S n < S m}) ≤ S n := hmono.monotone (by omega)
  linarith

lemma affRuin2_cntb_at {S : ℕ → ℝ} (hmono : StrictMono S) (n : ℕ) :
    sInf {m | S n ≤ S m} = n := by
  refine le_antisymm (Nat.sInf_le (show S n ≤ S n from le_rfl)) ?_
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (show ({m | S n ≤ S m} : Set ℕ).Nonempty from ⟨n, show S n ≤ S n from le_rfl⟩)
  simp only [Set.mem_setOf_eq] at hmem
  have : S (sInf {m | S n ≤ S m}) < S n := hmono h
  linarith

lemma affRuin2_cnt_eq_cntb {S : ℕ → ℝ} (t : ℝ) (hne : ∀ m, S m ≠ t) :
    sInf {m | t < S m} = sInf {m | t ≤ S m} := by
  congr 1
  ext m
  simp only [Set.mem_setOf_eq]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm (hne m))⟩

/-! ### Pathwise analysis of the closed form -/

section Path
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The closed form with frozen jump counts `N`, `M`. -/
noncomputable def affRuin2_g (B : Basis Ω) (P : Params) (x : ℝ) (ω : Ω) (N M : ℕ) (s : ℝ) : ℝ :=
  x * Real.exp (P.r * s) + P.p / P.r * (Real.exp (P.r * s) - 1)
    + ∑ n ∈ Finset.range N, Real.exp (P.r * (s - B.Tup n ω)) * B.Z (2, n) ω
    - ∑ n ∈ Finset.range M, Real.exp (P.r * (s - B.Tdown n ω)) * B.Z (3, n) ω

lemma affRuin2_g_cont (B : Basis Ω) (P : Params) (x : ℝ) (ω : Ω) (N M : ℕ) :
    Continuous (affRuin2_g B P x ω N M) := by
  unfold affRuin2_g
  fun_prop

lemma affRuin2_X_eq (B : Basis Ω) (P : Params) (x s : ℝ) (ω : Ω) :
    B.X P x s ω = affRuin2_g B P x ω (B.Nup s ω) (B.Ndown s ω) s := rfl

lemma affRuin2_Xminus_eq (B : Basis Ω) (P : Params) (x s : ℝ) (ω : Ω) :
    B.Xminus P x s ω = affRuin2_g B P x ω (B.NupBefore s ω) (B.NdownBefore s ω) s := rfl

lemma affRuin2_strictMono (B : Basis Ω) (i : Fin 4) (ω : Ω) (hz : ∀ k, 0 < B.Z (i, k) ω) :
    StrictMono (fun n => ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω < ∑ k ∈ Finset.range (n + 1 + 1), B.Z (i, k) ω
  rw [Finset.sum_range_succ _ (n + 1)]
  linarith [hz (n + 1)]

lemma affRuin2_path (P : Params) (B : Basis Ω) (x : ℝ) (ω : Ω)
    (hz0 : ∀ k, 0 < B.Z (0, k) ω) (hz1 : ∀ k, 0 < B.Z (1, k) ω)
    (hu : ∀ b, ∃ n, b < B.Tup n ω) (hd : ∀ b, ∃ n, b < B.Tdown n ω)
    (hne : ∀ n m, B.Tup n ω ≠ B.Tdown m ω) :
    B.X P x 0 ω = x ∧
    (∀ t, ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t) ∧
    (∀ t, Tendsto (fun s => B.X P x s ω) (𝓝[<] t) (𝓝 (B.Xminus P x t ω))) ∧
    (∀ n, B.X P x (B.Tup n ω) ω - B.Xminus P x (B.Tup n ω) ω = B.Z (2, n) ω) ∧
    (∀ n, B.X P x (B.Tdown n ω) ω - B.Xminus P x (B.Tdown n ω) ω = -B.Z (3, n) ω) := by
  have hmu : StrictMono (fun n => B.Tup n ω) := affRuin2_strictMono B 0 ω hz0
  have hmd : StrictMono (fun n => B.Tdown n ω) := affRuin2_strictMono B 1 ω hz1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `X_0 = x`
    have h0u : B.Nup 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      show (0:ℝ) < B.Tup 0 ω
      simp only [Basis.Tup, zero_add, Finset.sum_range_one]; exact hz0 0
    have h0d : B.Ndown 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      show (0:ℝ) < B.Tdown 0 ω
      simp only [Basis.Tdown, zero_add, Finset.sum_range_one]; exact hz1 0
    rw [affRuin2_X_eq, h0u, h0d]
    simp [affRuin2_g]
  · -- right-continuity
    intro t
    set N0 := B.Nup t ω
    set M0 := B.Ndown t ω
    have hN : t < B.Tup N0 ω := affRuin2_cnt_mem (S := fun n => B.Tup n ω) hu t
    have hM : t < B.Tdown M0 ω := affRuin2_cnt_mem (S := fun n => B.Tdown n ω) hd t
    have hev : (fun s => B.X P x s ω) =ᶠ[𝓝[≥] t] affRuin2_g B P x ω N0 M0 := by
      filter_upwards [Ico_mem_nhdsGE (lt_min hN hM)] with s hs
      have e1 : B.Nup s ω = N0 := affRuin2_cnt_right (S := fun n => B.Tup n ω) hu t s hs.1
        (lt_of_lt_of_le hs.2 (min_le_left _ _))
      have e2 : B.Ndown s ω = M0 := affRuin2_cnt_right (S := fun n => B.Tdown n ω) hd t s hs.1
        (lt_of_lt_of_le hs.2 (min_le_right _ _))
      rw [affRuin2_X_eq, e1, e2]
    exact ((affRuin2_g_cont B P x ω N0 M0).continuousWithinAt).congr_of_eventuallyEq hev rfl
  · -- left limits
    intro t
    obtain ⟨l1, hl1, h1⟩ := affRuin2_cnt_left (S := fun n => B.Tup n ω) hmu hu t
    obtain ⟨l2, hl2, h2⟩ := affRuin2_cnt_left (S := fun n => B.Tdown n ω) hmd hd t
    have hev : affRuin2_g B P x ω (B.NupBefore t ω) (B.NdownBefore t ω) =ᶠ[𝓝[<] t]
        (fun s => B.X P x s ω) := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt hl1 hl2)] with s hs
      have e1 : B.Nup s ω = B.NupBefore t ω :=
        h1 s ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
      have e2 : B.Ndown s ω = B.NdownBefore t ω :=
        h2 s ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
      rw [affRuin2_X_eq, e1, e2]
    rw [affRuin2_Xminus_eq]
    exact (((affRuin2_g_cont B P x ω _ _).tendsto t).mono_left nhdsWithin_le_nhds).congr' hev
  · -- jumps up
    intro n
    have e1 : B.Nup (B.Tup n ω) ω = n + 1 := affRuin2_cnt_at (S := fun n => B.Tup n ω) hmu n
    have e2 : B.NupBefore (B.Tup n ω) ω = n := affRuin2_cntb_at (S := fun n => B.Tup n ω) hmu n
    have e3 : B.Ndown (B.Tup n ω) ω = B.NdownBefore (B.Tup n ω) ω :=
      affRuin2_cnt_eq_cntb (S := fun n => B.Tdown n ω) _ fun m => (hne n m).symm
    rw [affRuin2_X_eq, affRuin2_Xminus_eq, e1, e2, e3]
    simp only [affRuin2_g, Finset.sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul]
    ring
  · -- jumps down
    intro n
    have e1 : B.Ndown (B.Tdown n ω) ω = n + 1 := affRuin2_cnt_at (S := fun n => B.Tdown n ω) hmd n
    have e2 : B.NdownBefore (B.Tdown n ω) ω = n :=
      affRuin2_cntb_at (S := fun n => B.Tdown n ω) hmd n
    have e3 : B.Nup (B.Tdown n ω) ω = B.NupBefore (B.Tdown n ω) ω :=
      affRuin2_cnt_eq_cntb (S := fun n => B.Tup n ω) _ fun m => hne m n
    rw [affRuin2_X_eq, affRuin2_Xminus_eq, e1, e2, e3]
    simp only [affRuin2_g, Finset.sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul]
    ring

end Path

/-! ### Facts about the exponential law -/

lemma affRuin2_exp_apply (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    expMeasure c s = ∫⁻ y in s, exponentialPDF c y := by
  show (volume.withDensity (gammaPDF 1 c)) s = _
  rw [withDensity_apply _ hs]
  rfl

lemma affRuin2_exp_Iic_zero (c : ℝ) (hc : 0 < c) : expMeasure c (Set.Iic 0) = 0 := by
  rw [affRuin2_exp_apply c measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hc]
  simp

lemma affRuin2_exp_Ioi_one_pos (c : ℝ) (hc : 0 < c) : expMeasure c (Set.Ioi 1) ≠ 0 := by
  have := isProbabilityMeasure_expMeasure hc
  have h1 : expMeasure c (Set.Iic 1) = ENNReal.ofReal (1 - Real.exp (-c)) := by
    rw [affRuin2_exp_apply c measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hc]
    simp
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1]
  refine (tsub_pos_iff_lt.mpr ?_).ne'
  exact ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-c)])

lemma affRuin2_exp_singleton (c a : ℝ) : expMeasure c {a} = 0 := by
  rw [affRuin2_exp_apply c (measurableSet_singleton a)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

/-! ### Almost-sure properties of the primitives -/

section AS
variable {Ω : Type*} [MeasurableSpace Ω]

lemma affRuin2_pos (B : Basis Ω) (hm : ∀ k, Measurable (B.Z k)) (c : ℝ) (hc : 0 < c)
    (i : Fin 4) (hlaw : ∀ n, B.P.map (B.Z (i, n)) = expMeasure c) :
    ∀ᵐ ω ∂B.P, ∀ k, 0 < B.Z (i, k) ω := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have : {ω | ¬ 0 < B.Z (i, k) ω} = B.Z (i, k) ⁻¹' Set.Iic 0 := by
    ext ω; simp
  rw [this, ← Measure.map_apply (hm _) measurableSet_Iic, hlaw k, affRuin2_exp_Iic_zero c hc]

lemma affRuin2_tendsto (B : Basis Ω) (hprob : IsProbabilityMeasure B.P)
    (hm : ∀ k, Measurable (B.Z k)) (hind : iIndepFun B.Z B.P) (c : ℝ) (hc : 0 < c)
    (i : Fin 4) (hlaw : ∀ n, B.P.map (B.Z (i, n)) = expMeasure c) :
    ∀ᵐ ω ∂B.P, ∀ b : ℝ, ∃ n, b < ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω := by
  set E : ℕ → Set Ω := fun k => B.Z (i, k) ⁻¹' Set.Ioi 1 with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => hm _ measurableSet_Ioi
  have hEind : iIndepSet E B.P := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro s
    have hi := (hind.precomp (g := fun k : ℕ => (i, k))
      (fun a b h => by simpa using h)).measure_inter_preimage_eq_mul s
      (sets := fun _ => Set.Ioi (1:ℝ)) (fun _ _ => measurableSet_Ioi)
    simpa [hE] using hi
  have hEμ : ∀ k, B.P (E k) = expMeasure c (Set.Ioi 1) := by
    intro k
    rw [hE, ← Measure.map_apply (hm _) measurableSet_Ioi, hlaw k]
  have hsum : (∑' k, B.P (E k)) = ⊤ := by
    simp only [hEμ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (affRuin2_exp_Ioi_one_pos c hc)
  have hlim := measure_limsup_eq_one hEm hEind hsum
  have hae : ∀ᵐ ω ∂B.P, ω ∈ limsup E atTop := by
    rw [ae_iff]
    have hL : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
    have : {ω | ¬ ω ∈ limsup E atTop} = (limsup E atTop)ᶜ := rfl
    rw [this, measure_compl hL (measure_ne_top _ _), hlim, measure_univ, tsub_self]
  filter_upwards [hae, affRuin2_pos B hm c hc i hlaw] with ω hω hpos
  rw [mem_limsup_iff_frequently_mem] at hω
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun k _ => (hpos k).le
  have key : ∀ m : ℕ, ∃ n, (m : ℝ) ≤ S n := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hS0 0⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'1, hn'2⟩ := (Filter.frequently_atTop.mp hω) (n + 1)
      refine ⟨n', ?_⟩
      have hnot : n' ∉ Finset.range (n + 1) := by simp; omega
      have hsub : insert n' (Finset.range (n + 1)) ⊆ Finset.range (n' + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_range] at hk ⊢
        omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => B.Z (i, k) ω) (fun k _ _ => (hpos k).le)
      rw [Finset.sum_insert hnot] at h1
      have h2 : (1:ℝ) < B.Z (i, n') ω := hn'2
      push_cast
      simp only [S] at hn ⊢
      linarith
  intro b
  obtain ⟨n, hn⟩ := key (⌈b⌉₊ + 1)
  refine ⟨n, ?_⟩
  have := Nat.le_ceil b
  push_cast at hn
  simp only [S] at hn
  linarith

/-- If `X` is independent of `W` and the law of `X` has no atoms, then `X ≠ W` a.s. -/
lemma affRuin2_ne {X W : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hW : Measurable W) (hind : IndepFun X W μ)
    (hatom : ∀ a, μ.map X {a} = 0) : μ {ω | X ω = W ω} = 0 := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have : {ω | X ω = W ω} = (fun ω => (X ω, W ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [this, ← Measure.map_apply (hX.prodMk hW) hD,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).mp hind]
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  rw [Measure.prod_apply_symm hD]
  have : ∀ y : ℝ, (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
    intro y; ext x; simp
  simp only [this, hatom, lintegral_zero]

end AS

section Final
variable {Ω : Type*} [MeasurableSpace Ω]

lemma affRuin2_neq (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (n m : ℕ) :
    B.P {ω | B.Tup n ω = B.Tdown m ω} = 0 := by
  obtain ⟨hprob, hm, hind, h0, -, -, -⟩ := hB
  have hlp : 0 < P.lamPlus := hS.2.2.1
  set S : Finset (Fin 4 × ℕ) := {((0 : Fin 4), 0)} with hSdef
  set T : Finset (Fin 4 × ℕ) := (Finset.range n).image (fun k => ((0 : Fin 4), k + 1)) ∪
    (Finset.range (m + 1)).image (fun k => ((1 : Fin 4), k)) with hTdef
  have hST : Disjoint S T := by
    rw [hSdef, Finset.disjoint_singleton_left, hTdef]
    simp
  have hI := hind.indepFun_finset S T hST hm
  set φ : (S → ℝ) → ℝ := fun v => v ⟨((0 : Fin 4), 0), Finset.mem_singleton_self _⟩
  set ψ : (T → ℝ) → ℝ := fun v =>
    (∑ k ∈ Finset.range (m + 1),
      (if h : ((1 : Fin 4), k) ∈ T then v ⟨((1 : Fin 4), k), h⟩ else 0))
    - ∑ k ∈ Finset.range n,
      (if h : ((0 : Fin 4), k + 1) ∈ T then v ⟨((0 : Fin 4), k + 1), h⟩ else 0) with hψdef
  have hφm : Measurable φ := measurable_pi_apply _
  have hψm : Measurable ψ := by
    refine (Finset.measurable_sum _ fun k _ => ?_).sub (Finset.measurable_sum _ fun k _ => ?_)
    · by_cases h : ((1 : Fin 4), k) ∈ T
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
    · by_cases h : ((0 : Fin 4), k + 1) ∈ T
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
  have hI2 := hI.comp hφm hψm
  have hX : (φ ∘ fun a (i : S) => B.Z (↑i) a) = fun ω => B.Z ((0 : Fin 4), 0) ω := rfl
  have hW : (ψ ∘ fun a (i : T) => B.Z (↑i) a) =
      fun ω => B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω) := by
    funext ω
    have m1 : ∀ k ∈ Finset.range (m + 1), ((1 : Fin 4), k) ∈ T := by
      intro k hk
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
    have m0 : ∀ k ∈ Finset.range n, ((0 : Fin 4), k + 1) ∈ T := by
      intro k hk
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun k => ((0 : Fin 4), k + 1)) hk)
    simp only [Function.comp, hψdef]
    rw [Finset.sum_congr rfl (fun k hk => dif_pos (m1 k hk)),
      Finset.sum_congr rfl (fun k hk => dif_pos (m0 k hk))]
    simp only [Basis.Tup, Basis.Tdown, Finset.sum_range_succ' _ n]
    ring
  rw [hX, hW] at hI2
  have hset : {ω | B.Tup n ω = B.Tdown m ω} =
      {ω | B.Z ((0 : Fin 4), 0) ω = B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω)} := by
    ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have hWm : Measurable fun ω => B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω) := by
    refine (Finset.measurable_sum _ fun k _ => hm _).sub
      ((Finset.measurable_sum _ fun k _ => hm _).sub (hm _))
  exact affRuin2_ne (hm _) hWm hI2 (fun a => by rw [h0 0]; exact affRuin2_exp_singleton _ a)

/-- `eq_2` (accepted on the platform, `eq2_solution.lean`), renamed: the path regularity of
the surplus process. -/
theorem affRuin2_ae_path (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) :
    (∀ (ω : Ω) (tm tp : ℝ), tm < tp →
        (∀ n, B.Tup n ω ∉ Set.Ioo tm tp ∧ B.Tdown n ω ∉ Set.Ioo tm tp) →
        ∀ t ∈ Set.Ioo tm tp, B.X P x t ω =
          B.X P x tm ω * Real.exp (P.r * (t - tm))
            + P.p / P.r * (Real.exp (P.r * (t - tm)) - 1)) ∧
    (∀ᵐ ω ∂B.P,
      B.X P x 0 ω = x ∧
      (∀ t, ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t) ∧
      (∀ t, Tendsto (fun s => B.X P x s ω) (𝓝[<] t) (𝓝 (B.Xminus P x t ω))) ∧
      (∀ n, B.X P x (B.Tup n ω) ω - B.Xminus P x (B.Tup n ω) ω = B.Z (2, n) ω) ∧
      (∀ n, B.X P x (B.Tdown n ω) ω - B.Xminus P x (B.Tdown n ω) ω = -B.Z (3, n) ω)) := by
  constructor
  · intro ω tm tp _ hno t ht
    have hsets : ∀ T : ℕ → ℝ, (∀ n, T n ∉ Set.Ioo tm tp) →
        sInf {n | t < T n} = sInf {n | tm < T n} := by
      intro T hT
      congr 1
      ext n
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; linarith [ht.1]
      · intro h
        by_contra hc
        push Not at hc
        exact hT n ⟨h, lt_of_le_of_lt hc ht.2⟩
    have e1 : B.Nup t ω = B.Nup tm ω := hsets (fun n => B.Tup n ω) fun n => (hno n).1
    have e2 : B.Ndown t ω = B.Ndown tm ω := hsets (fun n => B.Tdown n ω) fun n => (hno n).2
    rw [affRuin2_X_eq, affRuin2_X_eq, e1, e2]
    simp only [affRuin2_g]
    have hexp : ∀ a : ℝ, Real.exp (P.r * (t - a)) = Real.exp (P.r * (tm - a)) *
        Real.exp (P.r * (t - tm)) := by
      intro a; rw [← Real.exp_add]; ring_nf
    have hexp0 : Real.exp (P.r * t) = Real.exp (P.r * tm) * Real.exp (P.r * (t - tm)) := by
      rw [← Real.exp_add]; ring_nf
    have hs1 : ∑ i ∈ Finset.range (B.Nup tm ω), Real.exp (P.r * (t - B.Tup i ω)) * B.Z (2, i) ω
        = (∑ i ∈ Finset.range (B.Nup tm ω), Real.exp (P.r * (tm - B.Tup i ω)) * B.Z (2, i) ω)
          * Real.exp (P.r * (t - tm)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hexp]; ring
    have hs2 : ∑ i ∈ Finset.range (B.Ndown tm ω), Real.exp (P.r * (t - B.Tdown i ω)) * B.Z (3, i) ω
        = (∑ i ∈ Finset.range (B.Ndown tm ω), Real.exp (P.r * (tm - B.Tdown i ω)) * B.Z (3, i) ω)
          * Real.exp (P.r * (t - tm)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hexp]; ring
    rw [hs1, hs2, hexp0]
    ring
  · obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
    have hlp : 0 < P.lamPlus := hS.2.2.1
    have hlm : 0 < P.lamMinus := hS.2.2.2.1
    have hneq : ∀ᵐ ω ∂B.P, ∀ n m, B.Tup n ω ≠ B.Tdown m ω := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
      rw [ae_iff]
      simpa using affRuin2_neq P hS B ⟨hprob, hm, hind, h0, h1, h2, h3⟩ n m
    filter_upwards [affRuin2_pos B hm _ hlp 0 h0, affRuin2_pos B hm _ hlm 1 h1,
      affRuin2_tendsto B hprob hm hind _ hlp 0 h0, affRuin2_tendsto B hprob hm hind _ hlm 1 h1,
      hneq] with ω hz0 hz1 hu hd hne
    exact affRuin2_path P B x ω hz0 hz1 hu hd hne

end Final

-- ==== inlined module Phi ====

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `ϱ` is nonnegative: the penalty `e^{-α τ + β X_τ - γ X_{τ-}}` is a positive exponential and
the ruin-horizon indicator is nonnegative, so both nested integrals are nonnegative. -/
theorem rho_nonneg (P : Params) (B : Basis Ω) (x : ℝ) : 0 ≤ rho B P x := by
  unfold rho
  refine integral_nonneg (fun s => ?_)
  refine integral_nonneg (fun ω => ?_)
  rw [Set.indicator_apply]
  split_ifs with h
  · exact (Real.exp_pos _).le
  · exact le_refl 0

/-- `φ(ϑ) ≥ 0` for `ϑ ≥ 0`. -/
theorem phi_nonneg (P : Params) (B : Basis Ω) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : 0 ≤ phi B P ϑ := by
  unfold phi
  refine integral_nonneg (fun x => ?_)
  have h1 : (0:ℝ) ≤ Real.exp (-(ϑ * x)) := (Real.exp_pos _).le
  have h2 : 0 ≤ rho B P x := rho_nonneg P B x
  exact mul_nonneg (mul_nonneg hϑ h1) h2

/-- `ϱ(x) ≤ 1` when the penalty is a.e. bounded by `1`. -/
theorem rho_le_one (P : Params) (B : Basis Ω) (hν : 0 < P.ν) [IsProbabilityMeasure B.P] (x : ℝ)
    (hpay : ∀ᵐ ω ∂B.P, B.payoff P x ω ≤ 1) : rho B P x ≤ 1 := by
  have hprob : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  have hpay0 : ∀ᵐ ω ∂B.P, 0 ≤ B.payoff P x ω := Filter.Eventually.of_forall fun ω =>
    (Real.exp_pos _).le
  unfold rho
  have hinner : ∀ s, (∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ∂B.P) ≤ 1 := by
    intro s
    set g : Ω → ℝ := Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) with hg
    have hg0 : ∀ᵐ ω ∂B.P, 0 ≤ g ω := by
      filter_upwards [hpay0] with ω hω
      rw [hg, Set.indicator_apply]
      split_ifs with h
      · exact hω
      · exact le_refl 0
    have hg1 : ∀ᵐ ω ∂B.P, g ω ≤ 1 := by
      filter_upwards [hpay] with ω hω
      rw [hg, Set.indicator_apply]
      split_ifs with h
      · exact hω
      · exact zero_le_one
    by_cases hm : AEStronglyMeasurable g B.P
    · have hint : Integrable g B.P :=
        Integrable.of_bound hm 1 (by
          filter_upwards [hg0, hg1] with ω h0 h1
          rwa [Real.norm_eq_abs, abs_of_nonneg h0])
      calc (∫ ω, g ω ∂B.P) ≤ ∫ ω, (1:ℝ) ∂B.P :=
            integral_mono_ae hint (integrable_const 1) hg1
        _ = 1 := by simp
    · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
      exact zero_le_one
  set I : ℝ → ℝ := fun s => ∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ∂B.P with hI
  have hI0 : ∀ᵐ s ∂(expMeasure P.ν), 0 ≤ I s := Filter.Eventually.of_forall fun s => by
    rw [hI]
    refine integral_nonneg (fun ω => ?_)
    rw [Set.indicator_apply]
    split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_refl 0
  have hI1 : ∀ᵐ s ∂(expMeasure P.ν), I s ≤ 1 := Filter.Eventually.of_forall hinner
  by_cases hm : AEStronglyMeasurable I (expMeasure P.ν)
  · have hint : Integrable I (expMeasure P.ν) :=
      Integrable.of_bound hm 1 (by
        filter_upwards [hI0, hI1] with s h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    calc (∫ s, I s ∂(expMeasure P.ν)) ≤ ∫ s, (1:ℝ) ∂(expMeasure P.ν) :=
          integral_mono_ae hint (integrable_const 1) hI1
      _ = 1 := by simp
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_le_one

/-- `φ(0) = 0`: the exponential density degenerates to `0`. -/
theorem phi_zero (P : Params) (B : Basis Ω) : phi B P 0 = 0 := by
  unfold phi
  simp

theorem abs_phi_le_one (P : Params) (B : Basis Ω) (hm : Measurable (rho B P))
    (hb : ∀ x, 0 ≤ x → |rho B P x| ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    |phi B P ϑ| ≤ 1 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  set F : ℝ → ℝ := fun x => ϑ * Real.exp (-(ϑ * x)) * rho B P x with hF
  set G : ℝ → ℝ := fun x => ϑ * Real.exp (-(ϑ * x)) with hG
  have hexp_int : (∫ x, Real.exp (-(ϑ * x)) ∂μ) = 1 / ϑ := by
    have h := integral_exp_mul_Ioi (a := -ϑ) (by linarith : (-ϑ:ℝ) < 0) (0:ℝ)
    rw [show ((-ϑ) * (0:ℝ)) = 0 by ring, Real.exp_zero] at h
    have h' : (∫ x in Set.Ioi (0:ℝ), Real.exp (-(ϑ * x))) = - 1 / (-ϑ) := by
      simpa only [neg_mul] using h
    simp only [hμ]
    rw [h']
    field_simp
  have hGint : Integrable G μ := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp ((-ϑ) * x)) (Set.Ioi (0:ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have h2 := h1.const_mul ϑ
    simp only [hG, hμ]
    rw [show (fun x : ℝ => ϑ * Real.exp (-(ϑ * x))) = (fun x => ϑ * Real.exp ((-ϑ) * x)) from by
      funext x; rw [neg_mul]]
    exact h2
  have hGint_val : (∫ x, G x ∂μ) = 1 := by
    simp only [hG, hμ]
    rw [integral_const_mul, hexp_int]
    field_simp
  have hFm : AEStronglyMeasurable F μ := by
    have hmeas : Measurable F := by
      simp only [hF]
      exact (measurable_const.mul (Real.measurable_exp.comp (by fun_prop))).mul hm
    exact hmeas.aestronglyMeasurable
  have hle : ∀ᵐ x ∂μ, ‖F x‖ ≤ G x := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx' : (0:ℝ) < x := hx
    have hpos : (0:ℝ) < ϑ * Real.exp (-(ϑ * x)) := by positivity
    simp only [hF, hG, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    calc ϑ * Real.exp (-(ϑ * x)) * |rho B P x| ≤ ϑ * Real.exp (-(ϑ * x)) * 1 :=
          mul_le_mul_of_nonneg_left (hb x hx'.le) hpos.le
      _ = ϑ * Real.exp (-(ϑ * x)) := mul_one _
  have hFint : Integrable F μ := Integrable.mono' hGint hFm hle
  have hbound : ∀ᵐ x ∂μ, |F x| ≤ G x := by
    simpa only [Real.norm_eq_abs] using hle
  calc |phi B P ϑ| = |∫ x, F x ∂μ| := by simp only [phi, hF, hμ]
    _ ≤ ∫ x, |F x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, G x ∂μ := integral_mono_ae hFint.norm hGint hbound
    _ = 1 := hGint_val

/-- **The probability bounds `0 ≤ ϱ(0) ≤ 1`**, from the model facts that the penalty is
nonnegative (unconditional) and that it is bounded by `1` a.e. (the statement that at ruin
`X_τ ≤ 0 ≤ X_{τ-}`, which is where `β, γ ≥ 0` is used). -/
theorem rho_zero_mem_unit_interval (P : Params) (B : Basis Ω) (hν : 0 < P.ν)
    [IsProbabilityMeasure B.P] (hpay : ∀ᵐ ω ∂B.P, B.payoff P 0 ω ≤ 1) :
    0 ≤ rho B P 0 ∧ rho B P 0 ≤ 1 :=
  ⟨rho_nonneg P B 0, rho_le_one P B hν 0 hpay⟩

/-- **Reduction of the first conjunct of the target to the regularity of `ϱ` at `0`.**
Granted that `ϱ` is measurable, bounded by `1` on `[0,∞)` and right-continuous at `0`, the
Laplace transform `φ` converges to `ϱ(0)`. -/
theorem phi_tendsto_of_regular (P : Params) (B : Basis Ω)
    (hm : Measurable (rho B P)) (hb : ∀ x, 0 ≤ x → |rho B P x| ≤ 1)
    (hc : ContinuousWithinAt (rho B P) (Set.Ici 0) 0) :
    Tendsto (phi B P) atTop (𝓝 (rho B P 0)) :=
  tendsto_laplace (rho B P) hm hb (rho B P 0) hc

/-- The same reduction with the right-continuity hypothesis stated as a limit. -/
theorem phi_tendsto_of_tendsto (P : Params) (B : Basis Ω)
    (hm : Measurable (rho B P)) (hb : ∀ x, 0 ≤ x → |rho B P x| ≤ 1)
    (hc : Tendsto (rho B P) (𝓝[Set.Ici 0] 0) (𝓝 (rho B P 0))) :
    Tendsto (phi B P) atTop (𝓝 (rho B P 0)) :=
  tendsto_laplace (rho B P) hm hb (rho B P 0) hc

/-- **Conditional form of the target theorem**: if `ϱ` is measurable, bounded by `1` on
`[0,∞)`, right-continuous at `0`, and `ϱ(0) ∈ (0,1)`, then the statement of
`phi_infty_eq_rho_zero` holds. -/
theorem phi_infty_eq_rho_zero_of_regular (P : Params) (B : Basis Ω)
    (hm : Measurable (rho B P)) (hb : ∀ x, 0 ≤ x → |rho B P x| ≤ 1)
    (hc : ContinuousWithinAt (rho B P) (Set.Ici 0) 0)
    (hpos : 0 < rho B P 0) (hlt : rho B P 0 < 1) :
    Tendsto (phi B P) atTop (𝓝 (rho B P 0)) ∧ 0 < rho B P 0 ∧ rho B P 0 < 1 :=
  ⟨phi_tendsto_of_regular P B hm hb hc, hpos, hlt⟩

end AffineStorage.Ruin

-- ==== inlined module PayOff ====

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### R2 — the ruin penalty is bounded by `1` on the ruin event

At ruin (`τ_x < ∞`) one has `X_τ ≤ 0 ≤ X_{τ-}`: the first by right-continuity of the surplus
path at the infimum-defining time `τ`, the second because `X_s > 0` for every `s ∈ (0, τ)`
(minimality of the infimum) and `X_{τ-}` is the left limit. With `α, β, γ ≥ 0` the exponent
`-α τ + β X_τ - γ X_{τ-}` is therefore `≤ 0`, so the penalty `e^{-ατ + βX_τ - γX_{τ-}} ≤ 1`.
On `{τ = ∞}` the indicator `1{τ < s}` vanishes, which is why the bound is stated only on
`{τ < ∞}` (for `x > 0` the unconditional a.e. bound `payoff ≤ 1` is false: on `{τ = ∞}` the
penalty reads `e^{(β-γ)x}`). -/

/-- For `s ∈ (0, τ_x)` the surplus is strictly positive: otherwise `s` would belong to the
infimum set defining `τ_x` and force `τ_x ≤ ofReal s < τ_x`. -/
lemma X_pos_of_lt_tau (P : Params) (B : Basis Ω) (x : ℝ) (ω : Ω)
    (hτ : B.tau P x ω < ⊤) {s : ℝ} (hs0 : 0 < s) (hst : s < (B.tau P x ω).toReal) :
    0 < B.X P x s ω := by
  by_contra h
  push Not at h -- h : B.X P x s ω ≤ 0
  have hmem : B.tau P x ω ≤ ENNReal.ofReal s := by
    have e : B.tau P x ω = ⨅ (s' : ℝ) (_ : 0 < s' ∧ B.X P x s' ω ≤ 0), ENNReal.ofReal s' := rfl
    rw [e]
    exact le_trans (iInf_le _ s) (iInf_le _ ⟨hs0, h⟩)
  have ht : B.tau P x ω = ENNReal.ofReal (B.tau P x ω).toReal :=
    (ENNReal.ofReal_toReal (ne_of_lt hτ)).symm
  rw [ht] at hmem
  have := (ENNReal.ofReal_le_ofReal_iff hs0.le).mp hmem
  linarith

/-- **R2 ingredient 1**: at a finite ruin time `τ`, the surplus satisfies `X_τ ≤ 0`.
Uses right-continuity of the path at every time (the a.s. fact supplied by `eq_2`): if `X_t > 0`
at `t = τ.toReal`, then `X > 0` on `[t, t+ε)` for some `ε > 0`, so the infimum set of `τ` avoids
`[t, t+ε)` entirely and `τ ≥ ofReal (t+ε) > ofReal t = τ`, a contradiction. -/
theorem X_tau_le_zero (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → B.X P x (B.tau P x ω).toReal ω ≤ 0 := by
  have hpath := (affRuin2_ae_path P hS B hB x).2
  filter_upwards [hpath] with ω hω
  intro hτ
  set t := (B.tau P x ω).toReal with ht_def
  have hτ' : B.tau P x ω = ENNReal.ofReal t := by
    rw [ht_def]; exact (ENNReal.ofReal_toReal (ne_of_lt hτ)).symm
  by_contra hneg
  push Not at hneg -- 0 < X_t
  -- right-continuity at t keeps X positive on a right-neighbourhood of t
  have hcont : ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t := hω.2.1 t
  have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, 0 < B.X P x s ω :=
    Filter.Tendsto.eventually hcont (isOpen_Ioi.mem_nhds hneg)
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_inf_iff.mp hev
  have hW' : Set.Ici t ⊆ W := by simpa using hW
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hV'⟩
  have hpos_on : ∀ s ∈ Set.Ico t (t + ε), 0 < B.X P x s ω := by
    intro s hs
    have hb : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hgoal : s ∈ {u | 0 < B.X P x u ω} := by
      rw [hVW]
      exact ⟨hV' hb, hW' hs.1⟩
    exact hgoal
  -- the infimum set of τ avoids [t, t+ε), hence τ ≥ ofReal (t+ε)
  have hlow : ENNReal.ofReal (t + ε) ≤ B.tau P x ω := by
    show ENNReal.ofReal (t + ε) ≤ ⨅ (s' : ℝ) (_ : 0 < s' ∧ B.X P x s' ω ≤ 0), ENNReal.ofReal s'
    refine le_iInf fun s' => le_iInf fun hs' => ?_
    have : t + ε ≤ s' := by
      by_contra hc
      push Not at hc -- s' < t + ε
      by_cases hst : s' < t
      · have := X_pos_of_lt_tau P B x ω hτ hs'.1 hst
        linarith [hs'.2]
      · exact absurd (hpos_on s' ⟨not_lt.mp hst, hc⟩) (not_lt.mpr hs'.2)
    exact ENNReal.ofReal_le_ofReal this
  rw [hτ'] at hlow
  have ht0 : 0 ≤ t := by rw [ht_def]; exact ENNReal.toReal_nonneg
  have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact absurd hlow (not_le.mpr hlt)

/-- **R2 ingredient 2**: at a finite ruin time `τ`, the left limit satisfies `0 ≤ X_{τ-}`
(for `x ≥ 0`). For `τ > 0` this is the left limit of a function that is positive on `(0, τ)`;
for `τ = 0`, `X_{0-}` degenerates to `X_0 = x ≥ 0`. -/
theorem Xminus_tau_ge_zero (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    (x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → 0 ≤ B.Xminus P x (B.tau P x ω).toReal ω := by
  have hpath := (affRuin2_ae_path P hS B hB x).2
  have hz0 := affRuin2_pos B hB.2.1 P.lamPlus hS.2.2.1 0 hB.2.2.2.1
  have hz1 := affRuin2_pos B hB.2.1 P.lamMinus hS.2.2.2.1 1 hB.2.2.2.2.1
  filter_upwards [hpath, hz0, hz1] with ω hω hz0ω hz1ω
  intro hτ
  set t := (B.tau P x ω).toReal with ht_def
  by_cases ht0 : t = 0
  · -- t = 0: no jump strictly before 0, so X_{0-} = X_0 = x ≥ 0
    have hTup0 : (0 : ℝ) ≤ B.Tup 0 ω := by
      simp only [Basis.Tup]
      exact Finset.sum_nonneg fun k _ => le_of_lt (hz0ω k)
    have hNup : B.NupBefore 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      simpa using hTup0
    have hTdown0 : (0 : ℝ) ≤ B.Tdown 0 ω := by
      simp only [Basis.Tdown]
      exact Finset.sum_nonneg fun k _ => le_of_lt (hz1ω k)
    have hNd : B.NdownBefore 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      simpa using hTdown0
    have hXm0 : B.Xminus P x 0 ω = x := by
      simp only [hNup, hNd, Basis.Xminus, Finset.sum_range_zero]
      rw [show Real.exp (P.r * 0) = 1 by rw [mul_zero, Real.exp_zero]]
      ring
    rw [ht0, hXm0]
    exact hx
  · -- t > 0: X_s > 0 on (0, t), and X_{t-} is the left limit there
    have htpos : 0 < t := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ht0)
    have hlim := hω.2.2.1 t
    have hev : ∀ᶠ s in 𝓝[<] t, 0 ≤ B.X P x s ω := by
      filter_upwards [Ioo_mem_nhdsLT (show t / 2 < t by linarith)] with s hs
      exact (X_pos_of_lt_tau P B x ω hτ (by linarith [htpos, hs.1])
        (by linarith [hs.2, ht_def])).le
    exact ge_of_tendsto_of_frequently hlim hev.frequently

/-- **R2, main statement**: on `{τ_x < ∞}` (and `x ≥ 0`) the penalty is at most `1`. -/
theorem ae_payoff_le_one (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → B.payoff P x ω ≤ 1 := by
  filter_upwards [X_tau_le_zero P hS B hB x, Xminus_tau_ge_zero P hS B hB x hx]
    with ω h1 h2
  intro hτ
  have hX := h1 hτ
  have hXm := h2 hτ
  have ht0 : 0 ≤ (B.tau P x ω).toReal := ENNReal.toReal_nonneg
  have hα : 0 ≤ P.α := hS.2.2.2.2.2.2.1
  have hβ : 0 ≤ P.β := hS.2.2.2.2.2.2.2.1
  have hγ : 0 ≤ P.γ := hS.2.2.2.2.2.2.2.2.1
  have e1 : -(P.α * (B.tau P x ω).toReal) ≤ 0 := neg_nonpos.mpr (mul_nonneg hα ht0)
  have e2 : P.β * B.X P x (B.tau P x ω).toReal ω ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ hX
  have e3 : -(P.γ * B.Xminus P x (B.tau P x ω).toReal ω) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hγ hXm)
  show Real.exp (-(P.α * (B.tau P x ω).toReal) + P.β * B.X P x (B.tau P x ω).toReal ω
      - P.γ * B.Xminus P x (B.tau P x ω).toReal ω) ≤ 1
  refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
  linarith

/-- The ruin-horizon indicator of the penalty is a.e. at most `1` for every horizon `s`:
outside `{τ < s}` the indicator vanishes, inside it the penalty is `≤ 1` by `ae_payoff_le_one`. -/
theorem indicator_payoff_le_one (P : Params) (hS : P.Standing) (B : Basis Ω)
    (hB : B.IsValid P) {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    ∀ᵐ ω ∂B.P, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ≤ 1 := by
  filter_upwards [ae_payoff_le_one P hS B hB hx] with ω hω
  rw [Set.indicator_apply]
  split_ifs with h
  · have h' : B.tau P x ω < ENNReal.ofReal s := h
    exact hω (lt_trans h' ENNReal.ofReal_lt_top)
  · exact zero_le_one

/-- `ϱ(x) ≤ 1` as soon as the *ruin indicator* `1{τ_x < T}·payoff` is a.e. at most `1` for
every horizon `T`. (Copy-forward of the asset proved in `attempt_eq5/rho_bound.lean`; the
statement is the form the model delivers.) -/
theorem rho_le_one_of_indicator_le_one (P : Params) (B : Basis Ω) (hν : 0 < P.ν)
    [IsProbabilityMeasure B.P] (x : ℝ)
    (hind : ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ≤ 1) :
    rho B P x ≤ 1 := by
  have hprob : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  have hpay0 : ∀ᵐ ω ∂B.P, 0 ≤ B.payoff P x ω :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  unfold rho
  have hinner : ∀ s, (∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s}
      (B.payoff P x) ω ∂B.P) ≤ 1 := by
    intro s
    set g : Ω → ℝ := Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) with hg
    have hg0 : ∀ᵐ ω ∂B.P, 0 ≤ g ω := by
      filter_upwards [hpay0] with ω hω
      rw [hg, Set.indicator_apply]
      split_ifs with h
      · exact hω
      · exact le_refl 0
    have hg1 : ∀ᵐ ω ∂B.P, g ω ≤ 1 := by
      filter_upwards [hind s] with ω hω
      rw [hg]
      exact hω
    by_cases hm : AEStronglyMeasurable g B.P
    · have hint : Integrable g B.P :=
        Integrable.of_bound hm 1 (by
          filter_upwards [hg0, hg1] with ω h0 h1
          rwa [Real.norm_eq_abs, abs_of_nonneg h0])
      calc (∫ ω, g ω ∂B.P) ≤ ∫ ω, (1:ℝ) ∂B.P :=
            integral_mono_ae hint (integrable_const 1) hg1
        _ = 1 := by simp
    · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
      exact zero_le_one
  set I : ℝ → ℝ := fun s =>
    ∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ∂B.P with hI
  have hI0 : ∀ᵐ s ∂(expMeasure P.ν), 0 ≤ I s := Filter.Eventually.of_forall fun s => by
    rw [hI]
    refine integral_nonneg (fun ω => ?_)
    rw [Set.indicator_apply]
    split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_refl 0
  have hI1 : ∀ᵐ s ∂(expMeasure P.ν), I s ≤ 1 := Filter.Eventually.of_forall hinner
  by_cases hm : AEStronglyMeasurable I (expMeasure P.ν)
  · have hint : Integrable I (expMeasure P.ν) :=
      Integrable.of_bound hm 1 (by
        filter_upwards [hI0, hI1] with s h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    calc (∫ s, I s ∂(expMeasure P.ν)) ≤ ∫ s, (1:ℝ) ∂(expMeasure P.ν) :=
          integral_mono_ae hint (integrable_const 1) hI1
      _ = 1 := by simp
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_le_one

/-- **R2 proved**: for `x ≥ 0`, `|ϱ(x)| ≤ 1` — lower bound unconditional (`rho_nonneg`),
upper bound from the penalty bound on the ruin event. -/
theorem abs_rho_le_one (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) :
    ∀ x, 0 ≤ x → |rho B P x| ≤ 1 := by
  intro x hx
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  rw [abs_of_nonneg (rho_nonneg P B x)]
  exact @rho_le_one_of_indicator_le_one Ω _ P B hν hB.1 x
    (fun s => indicator_payoff_le_one P hS B hB hx s)

end AffineStorage.Ruin
-- ==== inlined module R5 (the new proof) ====

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Wave 2, target R5: `rho B P 0 < 1` (child `AffineStorage.Ruin.rho_zero_lt_one`)

The ruin probability with zero initial capital is strictly below one. Structure:

1. On the a.e. event `E` that all inter-claim times and upward-jump sizes are nonnegative, if the
   first claim epoch is at least `s ≥ 0`, then the surplus started at `0` stays strictly positive
   on `(0, s)`: before the first claim no claim can be subtracted (`Ndown u = 0` because every
   claim epoch `Tdown m ≥ Tdown 0 = Z (1,0) ≥ s > u`), upward jumps only add, and the deterministic
   flow term `(p/r)(e^{ru} - 1)` is positive since `0 < p` and `0 < r`. Hence `τ_0 ≥ ofReal s`.
2. Contrapositively, `{τ_0 < ofReal s} ⊆ {Z (1,0) < s}` up to null sets, so with the penalty bound
   `payoff ≤ 1` on the ruin event (`ae_payoff_le_one`, wave 1) the indicator of the ruin event is
   a.e. dominated by the indicator of `{Z (1,0) < s}`.
3. Monotonicity of the inner Bochner integral (case-splitting on strong measurability, the
   wave-1 wall-breaker) gives `G(s) ≤ P(Z (1,0) < s) = cdf_{Exp(λ₋)}(s) = 1 - e^{-λ₋ s} < 1`
   for every `s > 0`.
4. Outer integral: case-split on `AEStronglyMeasurable G (expMeasure ν)`. In the non-measurable
   branch the integral vanishes (`integral_non_aestronglyMeasurable`) and `0 < 1`. In the
   measurable branch `G` is integrable (bounded by `1` under a probability measure), and
   `∫ (1 - G) > 0` by `integral_pos_iff_support_of_nonneg_ae` because `1 - G > 0` on `(0, 1]`,
   which has positive `expMeasure ν` mass (the exponential cdf at `1` minus the cdf at `0`).
   Since `∫ (1 - G) = 1 - ρ(0)`, we get `ρ(0) < 1`. -/

/-- The claim inter-arrival times and the upward-jump sizes are a.s. nonnegative
(exponential laws live on `[0, ∞)`). Countable family, collected with `ae_all_iff`. -/
lemma ae_nonneg_Z12 (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) :
    ∀ᵐ ω ∂B.P, ∀ k, 0 ≤ B.Z (1, k) ω ∧ 0 ≤ B.Z (2, k) ω := by
  have hlamM : 0 < P.lamMinus := hS.2.2.2.1
  have hμ : 0 < P.μ := hS.2.2.2.2.1
  -- an exponential measure charges nothing below 0
  have support_zero (r : ℝ) (hr : 0 < r) : (expMeasure r) (Set.Iio (0 : ℝ)) = 0 := by
    haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hne : (expMeasure r) (Set.Iic (0 : ℝ)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by rw [measure_univ]; exact ENNReal.one_lt_top))
    have hz : ENNReal.toReal ((expMeasure r) (Set.Iic (0 : ℝ))) = 0 := by
      calc ENNReal.toReal ((expMeasure r) (Set.Iic (0 : ℝ)))
        _ = cdf (expMeasure r) (0 : ℝ) := by rw [← measureReal_def, ← cdf_eq_real]
        _ = ENNReal.toReal (∫⁻ y in Set.Iic (0 : ℝ), exponentialPDF r y) :=
          cdf_expMeasure_eq_lintegral hr 0
        _ = ENNReal.toReal (ENNReal.ofReal (if 0 ≤ (0 : ℝ) then 1 - Real.exp (-(r * 0)) else 0)) := by
          rw [lintegral_exponentialPDF_eq_antiDeriv hr 0]
        _ = 0 := by simp [Real.exp_zero]
    refine le_antisymm (show (expMeasure r) (Set.Iio (0 : ℝ)) ≤ 0 from
      calc (expMeasure r) (Set.Iio (0 : ℝ))
        _ ≤ (expMeasure r) (Set.Iic (0 : ℝ)) := measure_mono Set.Iio_subset_Iic_self
        _ = 0 := Or.resolve_right ((ENNReal.toReal_eq_zero_iff _).mp hz) hne) (bot_le : (0 : ℝ≥0∞) ≤ _)
  have hZ1 : ∀ k, ∀ᵐ ω ∂B.P, 0 ≤ B.Z (1, k) ω := by
    intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ B.Z (1, k) ω} = (B.Z (1, k)) ⁻¹' Set.Iio (0 : ℝ) := by ext; simp
    rw [hset, ← Measure.map_apply (hB.2.1 (1, k)) measurableSet_Iio, hB.2.2.2.2.1 k]
    exact support_zero P.lamMinus hlamM
  have hZ2 : ∀ k, ∀ᵐ ω ∂B.P, 0 ≤ B.Z (2, k) ω := by
    intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ B.Z (2, k) ω} = (B.Z (2, k)) ⁻¹' Set.Iio (0 : ℝ) := by ext; simp
    rw [hset, ← Measure.map_apply (hB.2.1 (2, k)) measurableSet_Iio, hB.2.2.2.2.2.1 k]
    exact support_zero P.μ hμ
  exact ae_all_iff.mpr (fun k => Filter.Eventually.and (hZ1 k) (hZ2 k))

/-- If the first claim epoch is at least `s` and all primitives are nonnegative, the surplus
started at `0` is strictly positive at every time `u ∈ (0, s)`: before the first claim no claim
can be subtracted (`Ndown u = 0`), upward jumps only add, and the deterministic flow
`(p/r)(e^{ru} - 1)` is positive since `0 < p`, `0 < r`. -/
lemma X_zero_pos_of_Z10_ge (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {s u : ℝ} (hsu : 0 < u) (hus : u < s) {ω : Ω}
    (hE : ∀ k, 0 ≤ B.Z (1, k) ω ∧ 0 ≤ B.Z (2, k) ω)
    (hZ : s ≤ B.Z (1, 0) ω) :
    0 < B.X P 0 u ω := by
  have hp : 0 < P.p := hS.1
  have hr : 0 < P.r := hS.2.1
  -- no claims counted before u: every claim epoch dominates Tdown 0 = Z (1,0) ≥ s > u
  have hnd : B.Ndown u ω = 0 := by
    simp only [Basis.Ndown, Nat.sInf_eq_zero]
    refine Or.inl ?_
    show u < B.Tdown 0 ω
    have ht0 : B.Tdown 0 ω = B.Z (1, 0) ω := by
      simp only [Basis.Tdown, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [ht0]
    exact lt_of_lt_of_le hus hZ
  have hform : B.X P 0 u ω =
      0 * Real.exp (P.r * u) + P.p / P.r * (Real.exp (P.r * u) - 1)
      + ∑ n ∈ Finset.range (B.Nup u ω), Real.exp (P.r * (u - B.Tup n ω)) * B.Z (2, n) ω
      - ∑ n ∈ Finset.range (B.Ndown u ω), Real.exp (P.r * (u - B.Tdown n ω)) * B.Z (3, n) ω := rfl
  rw [hform, hnd, Finset.range_zero, Finset.sum_empty, zero_mul, zero_add, sub_zero]
  have hbase : 0 < P.p / P.r * (Real.exp (P.r * u) - 1) := by
    refine mul_pos (div_pos hp hr) ?_
    have : 1 < Real.exp (P.r * u) := Real.one_lt_exp_iff.mpr (mul_pos hr hsu)
    linarith
  have hsum : 0 ≤ ∑ n ∈ Finset.range (B.Nup u ω),
      Real.exp (P.r * (u - B.Tup n ω)) * B.Z (2, n) ω :=
    Finset.sum_nonneg fun n _ => mul_nonneg (Real.exp_pos _).le (hE n).2
  linarith

/-- Under the same hypotheses, the ruin time started at `0` is at least `ofReal s`: the infimum
set defining `τ_0` avoids `(0, s)`, so `ofReal s` is a lower bound of it (`le_iInf`, twice). -/
lemma tau_zero_ge_of_Z10_ge (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {s : ℝ} {ω : Ω}
    (hE : ∀ k, 0 ≤ B.Z (1, k) ω ∧ 0 ≤ B.Z (2, k) ω)
    (hZ : s ≤ B.Z (1, 0) ω) :
    ENNReal.ofReal s ≤ B.tau P 0 ω := by
  show ENNReal.ofReal s ≤ ⨅ (s' : ℝ) (_ : 0 < s' ∧ B.X P 0 s' ω ≤ 0), ENNReal.ofReal s'
  refine le_iInf fun s' => le_iInf fun hs' => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt -- s' < s
  have hX := X_zero_pos_of_Z10_ge P hS B hB hs'.1 hlt hE hZ
  exact absurd hs'.2 (not_le.mpr hX)

/-- Contrapositive form, almost surely: on `{τ_0 < ofReal s}` (with `s > 0`) the first claim
epoch is below `s`. -/
lemma ae_tau_zero_lt_imp_Z10_lt (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂B.P, B.tau P 0 ω < ENNReal.ofReal s → B.Z (1, 0) ω < s := by
  filter_upwards [ae_nonneg_Z12 P hS B hB] with ω hE
  intro hτ
  by_contra hge
  push Not at hge -- s ≤ Z (1,0) ω
  have hlow := tau_zero_ge_of_Z10_ge P hS B hB hE hge
  exact absurd hτ (not_lt.mpr hlow)

/-- The ruin-horizon indicator of the penalty is a.e. dominated by the indicator of
`{Z (1,0) < s}` (penalty `≤ 1` on the ruin event, wave-1 bound; inclusion from above). -/
lemma indicator_dominate (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂B.P, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω
      ≤ Set.indicator {ω | B.Z (1, 0) ω < s} (fun _ => (1 : ℝ)) ω := by
  classical
  filter_upwards [ae_tau_zero_lt_imp_Z10_lt P hS B hB hs,
    ae_payoff_le_one P hS B hB (le_refl 0)] with ω hinc hpay
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred]
  split_ifs with hτ hZ
  · exact hpay (lt_trans hτ ENNReal.ofReal_lt_top)
  · exact absurd (hinc hτ) hZ
  · exact zero_le_one
  · exact le_rfl

/-- The inner expectation at zero capital is at most `1` for every horizon `s`
(wave-1 monotonicity machinery, instantiated at `x = 0`). -/
lemma rho_inner_le_one (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (s : ℝ) :
    (∫ ω, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω ∂B.P) ≤ 1 := by
  haveI : IsProbabilityMeasure B.P := hB.1
  have hpay0 : ∀ᵐ ω ∂B.P, 0 ≤ B.payoff P 0 ω :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  set g : Ω → ℝ := Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) with hg
  have hg0 : ∀ᵐ ω ∂B.P, 0 ≤ g ω := by
    filter_upwards [hpay0] with ω hω
    rw [hg, Set.indicator_apply]
    split_ifs with h
    · exact hω
    · exact le_refl 0
  have hg1 : ∀ᵐ ω ∂B.P, g ω ≤ 1 := by
    filter_upwards [indicator_payoff_le_one P hS B hB (le_refl 0) s] with ω hω
    rw [hg]
    exact hω
  by_cases hm : AEStronglyMeasurable g B.P
  · have hint : Integrable g B.P :=
      Integrable.of_bound hm 1 (by
        filter_upwards [hg0, hg1] with ω h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    calc (∫ ω, g ω ∂B.P) ≤ ∫ ω, (1:ℝ) ∂B.P :=
          integral_mono_ae hint (integrable_const 1) hg1
      _ = 1 := by simp
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_le_one

/-- For every horizon `s > 0` the inner expectation at zero capital is strictly below `1`:
it is dominated by `P(Z (1,0) < s)`, whose exponential cdf value is `1 - e^{-λ₋ s} < 1`. -/
lemma rho_inner_lt_one (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {s : ℝ} (hs : 0 < s) :
    (∫ ω, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω ∂B.P) < 1 := by
  have hlamM : 0 < P.lamMinus := hS.2.2.2.1
  haveI : IsProbabilityMeasure B.P := hB.1
  haveI : IsProbabilityMeasure (expMeasure P.lamMinus) := isProbabilityMeasure_expMeasure hlamM
  classical
  set g₁ : Ω → ℝ := Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) with hg₁
  set g₂ : Ω → ℝ := Set.indicator {ω | B.Z (1, 0) ω < s} (fun _ => (1 : ℝ)) with hg₂
  have hincl : ∀ᵐ ω ∂B.P, g₁ ω ≤ g₂ ω := by
    filter_upwards [indicator_dominate P hS B hB hs] with ω hω
    simpa [hg₁, hg₂] using hω
  have hmeas₂ : MeasurableSet {ω | B.Z (1, 0) ω < s} := by
    have hset : {ω | B.Z (1, 0) ω < s} = (B.Z (1, 0)) ⁻¹' Set.Iio s := by ext; simp
    rw [hset]
    exact (hB.2.1 (1, 0)) measurableSet_Iio
  by_cases hm : AEStronglyMeasurable g₁ B.P
  · have hi₁ : Integrable g₁ B.P :=
      Integrable.of_bound hm 1 (by
        have hg₁0 : ∀ᵐ ω ∂B.P, 0 ≤ g₁ ω := by
          filter_upwards [Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le : ∀ ω, 0 ≤ B.payoff P 0 ω)]
            with ω hω
          rw [hg₁, Set.indicator_apply]
          split_ifs with h
          · exact hω
          · exact le_refl 0
        have hg₁1 : ∀ᵐ ω ∂B.P, g₁ ω ≤ 1 := by
          filter_upwards [hincl] with ω hω
          have h21 : g₂ ω ≤ 1 := by
            rw [hg₂, Set.indicator_apply]
            split_ifs <;> linarith
          exact hω.trans h21
        filter_upwards [hg₁0, hg₁1] with ω h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    have hi₂ : Integrable g₂ B.P :=
      Integrable.of_bound
        (by rw [hg₂, aestronglyMeasurable_indicator_iff hmeas₂]; exact aestronglyMeasurable_const)
        1 (by
          filter_upwards [Filter.Eventually.of_forall (fun ω =>
            (by rw [hg₂, Set.indicator_apply]; split_ifs <;> norm_num :
              0 ≤ g₂ ω ∧ g₂ ω ≤ 1))] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact hω.2)
    have hcdf : ENNReal.toReal ((expMeasure P.lamMinus) (Set.Iic s)) = 1 - Real.exp (-(P.lamMinus * s)) := by
      haveI : IsProbabilityMeasure (expMeasure P.lamMinus) := isProbabilityMeasure_expMeasure hlamM
      calc ENNReal.toReal ((expMeasure P.lamMinus) (Set.Iic s))
        _ = cdf (expMeasure P.lamMinus) s := by rw [← measureReal_def, ← cdf_eq_real]
        _ = ENNReal.toReal (∫⁻ y in Set.Iic s, exponentialPDF P.lamMinus y) :=
          cdf_expMeasure_eq_lintegral hlamM s
        _ = ENNReal.toReal (ENNReal.ofReal (if 0 ≤ s then 1 - Real.exp (-(P.lamMinus * s)) else 0)) := by
          rw [lintegral_exponentialPDF_eq_antiDeriv hlamM s]
        _ = 1 - Real.exp (-(P.lamMinus * s)) := by
          rw [if_pos hs.le, ENNReal.toReal_ofReal]
          exact sub_nonneg.mpr (by
            have : Real.exp (-(P.lamMinus * s)) ≤ Real.exp 0 :=
              Real.exp_le_exp.mpr (by linarith [mul_pos hlamM hs])
            simpa using this)
    calc (∫ ω, g₁ ω ∂B.P) ≤ ∫ ω, g₂ ω ∂B.P := integral_mono_ae hi₁ hi₂ hincl
      _ = ∫ ω in {ω | B.Z (1, 0) ω < s}, (1:ℝ) ∂B.P := by
        rw [hg₂, integral_indicator hmeas₂]
      _ = ENNReal.toReal (B.P {ω | B.Z (1, 0) ω < s}) := by
        rw [setIntegral_const, measureReal_def]
        have hsmul : ∀ t : ℝ, t • (1 : ℝ) = t := by
          intro t
          rw [Algebra.smul_def]
          have : algebraMap ℝ ℝ t = t := rfl
          rw [this, mul_one]
        rw [hsmul]
      _ = ENNReal.toReal ((expMeasure P.lamMinus) (Set.Iio s)) := by
        congr 1
        have hset : {ω | B.Z (1, 0) ω < s} = (B.Z (1, 0)) ⁻¹' Set.Iio s := by ext; simp
        rw [hset, ← Measure.map_apply (hB.2.1 (1, 0)) measurableSet_Iio, hB.2.2.2.2.1 0]
      _ ≤ ENNReal.toReal ((expMeasure P.lamMinus) (Set.Iic s)) :=
        (ENNReal.toReal_le_toReal
            (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
              (by rw [measure_univ]; exact ENNReal.one_lt_top)))
            (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
              (by rw [measure_univ]; exact ENNReal.one_lt_top)))).mpr
          (measure_mono Set.Iio_subset_Iic_self)
      _ = 1 - Real.exp (-(P.lamMinus * s)) := hcdf
      _ < 1 := by
        have := Real.exp_pos (-(P.lamMinus * s))
        linarith
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_lt_one

/-- **R5 proved**: `ϱ(0) < 1`. Case-split on the strong measurability of the outer integrand;
the measurable branch uses `∫ (1 - ρ-integrand) > 0` because `1 - G > 0` on `(0, 1]`, which has
positive exponential-horizon mass. -/
theorem rho_zero_lt_one_proof (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    rho B P 0 < 1 := by
  classical
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  haveI hprobν : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  set G : ℝ → ℝ := fun s =>
    ∫ ω, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω ∂B.P with hGdef
  have hrho : rho B P 0 = ∫ s, G s ∂(expMeasure P.ν) := by
    simp only [rho, hGdef]
  have hG0 : ∀ s, 0 ≤ G s := fun s => integral_nonneg (fun ω => by
    rw [Set.indicator_apply]
    split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_refl 0)
  have hG1 : ∀ s, G s ≤ 1 := fun s => rho_inner_le_one P hS B hB s
  by_cases hm : AEStronglyMeasurable G (expMeasure P.ν)
  · have hint : Integrable G (expMeasure P.ν) :=
      Integrable.of_bound hm 1 (by
        filter_upwards [Filter.Eventually.of_forall hG0, Filter.Eventually.of_forall hG1]
          with s h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    have hsub : Integrable (fun s => (1:ℝ) - G s) (expMeasure P.ν) :=
      (integrable_const (1:ℝ)).sub hint
    -- the exponential horizon charges `(0, 1]` positively
    have hIic0 : (expMeasure P.ν) (Set.Iic (0 : ℝ)) = 0 := by
      have hne : (expMeasure P.ν) (Set.Iic (0 : ℝ)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (by rw [measure_univ]; exact ENNReal.one_lt_top))
      have hz : ENNReal.toReal ((expMeasure P.ν) (Set.Iic (0 : ℝ))) = 0 := by
        calc ENNReal.toReal ((expMeasure P.ν) (Set.Iic (0 : ℝ)))
          _ = cdf (expMeasure P.ν) (0 : ℝ) := by rw [← measureReal_def, ← cdf_eq_real]
          _ = ENNReal.toReal (∫⁻ y in Set.Iic (0 : ℝ), exponentialPDF P.ν y) :=
            cdf_expMeasure_eq_lintegral hν 0
          _ = ENNReal.toReal (ENNReal.ofReal (if 0 ≤ (0 : ℝ) then 1 - Real.exp (-(P.ν * 0)) else 0)) := by
            rw [lintegral_exponentialPDF_eq_antiDeriv hν 0]
          _ = 0 := by simp [Real.exp_zero]
      exact Or.resolve_right ((ENNReal.toReal_eq_zero_iff ((expMeasure P.ν) (Set.Iic (0 : ℝ)))).mp hz) hne
    have hIic1 : ENNReal.toReal ((expMeasure P.ν) (Set.Iic (1 : ℝ))) = 1 - Real.exp (-(P.ν * 1)) := by
      calc ENNReal.toReal ((expMeasure P.ν) (Set.Iic (1 : ℝ)))
        _ = cdf (expMeasure P.ν) (1 : ℝ) := by rw [← measureReal_def, ← cdf_eq_real]
        _ = ENNReal.toReal (∫⁻ y in Set.Iic (1 : ℝ), exponentialPDF P.ν y) :=
          cdf_expMeasure_eq_lintegral hν 1
        _ = ENNReal.toReal (ENNReal.ofReal (if 0 ≤ (1 : ℝ) then 1 - Real.exp (-(P.ν * 1)) else 0)) := by
          rw [lintegral_exponentialPDF_eq_antiDeriv hν 1]
        _ = 1 - Real.exp (-(P.ν * 1)) := by
          rw [if_pos zero_le_one]
          refine ENNReal.toReal_ofReal ?_
          exact sub_nonneg.mpr (by
            have : Real.exp (-(P.ν * 1)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            simpa using this)
    have hunion : Set.Iic (1:ℝ) = Set.Iic (0:ℝ) ∪ Set.Ioc (0:ℝ) 1 := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases hx0 : x ≤ 0
        · exact Or.inl hx0
        · exact Or.inr ⟨lt_of_not_ge hx0, hx⟩
      · intro hx
        rcases hx with h | ⟨h1, h2⟩ <;> linarith
    have hdisj : Disjoint (Set.Iic (0:ℝ)) (Set.Ioc (0:ℝ) 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2
      linarith
    have hmu : (expMeasure P.ν) (Set.Iic (1:ℝ))
        = (expMeasure P.ν) (Set.Iic (0:ℝ)) + (expMeasure P.ν) (Set.Ioc (0:ℝ) 1) := by
      rw [hunion]
      exact measure_union hdisj measurableSet_Ioc
    have hIoc_toReal :
        ENNReal.toReal ((expMeasure P.ν) (Set.Ioc (0:ℝ) 1)) = 1 - Real.exp (-(P.ν * 1)) := by
      have h1 : (expMeasure P.ν) (Set.Iic (1:ℝ)) = (expMeasure P.ν) (Set.Ioc (0:ℝ) 1) := by
        rw [hmu, hIic0, zero_add]
      rw [← h1, hIic1]
    have hIoc : 0 < (expMeasure P.ν) (Set.Ioc (0:ℝ) 1) := by
      by_contra h
      push Not at h -- h : μ(Ioc) ≤ 0
      have h0 : (expMeasure P.ν) (Set.Ioc (0:ℝ) 1) = 0 := by
        rcases lt_trichotomy ((expMeasure P.ν) (Set.Ioc (0:ℝ) 1)) (0 : ℝ≥0∞)
            with hlt | heq | hgt
        · exfalso
          exact not_lt.mpr (bot_le : (0 : ℝ≥0∞) ≤ _) hlt
        · exact heq
        · exfalso
          exact not_lt.mpr h hgt
      rw [h0, ENNReal.toReal_zero] at hIoc_toReal -- 0 = 1 - e^{-ν}
      have hcontra : (0 : ℝ) < 1 - Real.exp (-(P.ν * 1)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
          have : (0 : ℝ) < P.ν * 1 := by simpa using hν
          linarith))
      linarith [hcontra]
    have hpos : 0 < ∫ s, ((1:ℝ) - G s) ∂(expMeasure P.ν) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun s => sub_nonneg.mpr (hG1 s)) hsub]
      have hsup : Set.Ioc (0:ℝ) 1 ⊆ Function.support (fun s => (1:ℝ) - G s) := by
        intro s hs
        show (1:ℝ) - G s ≠ 0
        have hlt := rho_inner_lt_one P hS B hB hs.1
        intro h
        linarith
      exact lt_of_lt_of_le hIoc (measure_mono hsup)
    have hone : ∫ s, (1:ℝ) ∂(expMeasure P.ν) = 1 := by
      rw [integral_const, measureReal_def, hprobν.measure_univ, ENNReal.toReal_one, one_smul]
    have hcalc : ∫ s, ((1:ℝ) - G s) ∂(expMeasure P.ν)
        = ∫ s, (1:ℝ) ∂(expMeasure P.ν) - ∫ s, G s ∂(expMeasure P.ν) :=
      integral_sub (integrable_const (1:ℝ)) hint
    linarith [hpos, hone, hcalc, hrho]
  · rw [hrho, MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_lt_one

end AffineStorage.Ruin

namespace AffineStorage.Ruin

/-- Namespaced bundle alias (mirrors the wave-1 submission shape). -/
theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    rho B P 0 < 1 :=
  @rho_zero_lt_one_proof P hS Ω _ B hB

end AffineStorage.Ruin

-- ### Root-level extraction alias (platform /verify extracts bare root names) --

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal
open AffineStorage.Ruin

theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    rho B P 0 < 1 :=
  @AffineStorage.Ruin.rho_zero_lt_one_proof P hS Ω _ B hB
