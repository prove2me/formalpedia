-- Prove2me | solution 1 for RhoArbitrage.proposition_3_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:24:34.548186+00:00
-- url     : https://prove2.me/submissions/2b74ac26-80ae-4f8e-9317-b44be789afe0

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_8d.hex_0e.Def_RhoArbitrage_HasFatouOn
import Definitions.hex_f8.hex_9e.Def_RhoArbitrage_SensitiveToLargeExpectedLossesOn
import Definitions.hex_99.hex_65.Def_RhoArbitrage_rhoInf
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market
import Definitions.hex_12.hex_51.Def_RhoArbitrage_Market_rhoNu
import Definitions.hex_53.hex_fc.Def_RhoArbitrage_Market_nuPlus
import Definitions.hex_20.hex_6b.Def_RhoArbitrage_IsSmallestPosHomMajorant
import Theorems.hex_e0.hex_e8.Thm_RhoArbitrage_display_2_1
import Theorems.hex_29.hex_51.Thm_RhoArbitrage_rhoInf_fatou_sensitivity
import Theorems.hex_f2.hex_b3.Thm_RhoArbitrage_proposition_C_1
import Theorems.hex_5a.hex_94.Thm_RhoArbitrage_theorem_3_8
import Theorems.hex_7a.hex_87.Thm_RhoArbitrage_proposition_3_9
import Theorems.hex_9c.hex_42.Thm_RhoArbitrage_proposition_C_2

open MeasureTheory Filter Topology RhoArbitrage
open scoped ENNReal

private lemma const_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (c : ℝ) : (fun _ : Ω => c) ∈ L :=
  hL.bounded_mem (fun _ => c) aestronglyMeasurable_const ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

private lemma R_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : M.R i ∈ L := by
  have h1 : M.R i = (M.S0 i)⁻¹ • (M.S1 i + (fun _ => -M.S0 i)) := by
    ext ω; simp [Market.R, sub_eq_add_neg, div_eq_inv_mul]
  rw [h1]
  exact hL.smul_mem _ _ (hL.add_mem _ (hM.S1_mem i) _ (const_mem_L hL (-M.S0 i)))

private lemma R_sub_r_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : (fun ω => M.R i ω - M.r) ∈ L := by
  have h1 : (fun ω => M.R i ω - M.r) = M.R i + (fun _ => -M.r) := by
    ext ω; simp [sub_eq_add_neg]
  rw [h1]
  exact hL.add_mem _ (R_mem_L hL hM i) _ (const_mem_L hL (-M.r))

private lemma finset_sum_mem_L {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) : (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => convert hL.zero_mem; simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + (fun ω => ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    exact hL.add_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma X_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) : M.X π ∈ L := by
  have h1 : M.X π = fun ω => ∑ i : Fin M.d, (π i • (fun ω => M.R i ω - M.r)) ω := by
    ext ω; simp [Market.X]
  rw [h1]
  exact finset_sum_mem_L hL Finset.univ _ fun i _ => hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i)

private lemma X_smul {Ω : Type*} (M : Market Ω) (t : ℝ) (π : Fin M.d → ℝ) :
    M.X (t • π) = t • M.X π := by
  ext ω; simp [Market.X, Finset.mul_sum, mul_assoc]

private lemma integral_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) :
    ∫ ω, M.X π ω ∂P = ∑ i : Fin M.d, π i * (M.mu P i - M.r) := by
  have hint : ∀ i : Fin M.d, Integrable (fun ω => π i * (M.R i ω - M.r)) P := fun i =>
    hL.integrable _ (hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i))
  calc
    ∫ ω, M.X π ω ∂P
        = ∑ i : Fin M.d, ∫ ω, π i * (M.R i ω - M.r) ∂P := by
          simpa [Market.X] using integral_finsetSum Finset.univ fun i _ => hint i
    _ = ∑ i : Fin M.d, π i * ∫ ω, (M.R i ω - M.r) ∂P := by
          refine Finset.sum_congr rfl fun i _ => integral_const_mul (π i) _
    _ = ∑ i : Fin M.d, π i * (M.mu P i - M.r) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_sub (hL.integrable _ (R_mem_L hL hM i)) (integrable_const M.r),
            integral_const, probReal_univ, one_smul, Market.mu]

private lemma continuous_integral_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Set (Ω → ℝ)} (hL : IsRieszL P L)
    {M : Market Ω} (hM : M.Standing P L) :
    Continuous (fun π : Fin M.d → ℝ => ∫ ω, M.X π ω ∂P) := by
  have hfun : (fun π : Fin M.d → ℝ => ∫ ω, M.X π ω ∂P) =
      fun π => ∑ i : Fin M.d, π i * (M.mu P i - M.r) := by
    ext π; exact integral_X P hL hM π
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const

private lemma eq_zero_of_X_ae_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} {M : Market Ω} (hM : M.Standing P L)
    {π : Fin M.d → ℝ} (h0 : M.X π =ᵐ[P] 0) : π = 0 := by
  let ϑ : Fin M.d → ℝ := fun i => π i / M.S0 i
  let ϑ₀ : ℝ := - ∑ i : Fin M.d, π i
  have ht0 : ϑ₀ + ∑ i : Fin M.d, ϑ i * M.S0 i = 0 := by
    have hsum : ∑ i : Fin M.d, ϑ i * M.S0 i = ∑ i : Fin M.d, π i := by
      refine Finset.sum_congr rfl fun i _ => div_mul_cancel₀ (π i) (hM.S0_pos i).ne'
    simp [ϑ₀, hsum]
  have ht1 : ∀ᵐ ω ∂P, ϑ₀ * (1 + M.r) + ∑ i : Fin M.d, ϑ i * M.S1 i ω = 0 := by
    filter_upwards [h0] with ω hω
    have hω' : ∑ i : Fin M.d, π i * ((M.S1 i ω - M.S0 i) / M.S0 i - M.r) = 0 := hω
    have hrewrite :
        ϑ₀ * (1 + M.r) + ∑ i : Fin M.d, ϑ i * M.S1 i ω =
          ∑ i : Fin M.d, π i * ((M.S1 i ω - M.S0 i) / M.S0 i - M.r) := by
      simp only [ϑ₀, ϑ, neg_mul, Finset.sum_mul]
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs0 : M.S0 i ≠ 0 := (hM.S0_pos i).ne'
      field_simp [hs0]
      ring
    rw [hrewrite, hω']
  have hϑ0 : ϑ = 0 := (hM.nonredundant ϑ₀ ϑ ht0 ht1).2
  ext i
  have hi : π i / M.S0 i = 0 := congr_fun hϑ0 i
  exact (div_eq_zero_iff.mp hi).resolve_right (hM.S0_pos i).ne'

private lemma lowerSemicontinuous_rho_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    {M : Market Ω} (hM : M.Standing P L) (hF : HasFatouOn P L M.excessSpace ρ) :
    LowerSemicontinuous (fun π : Fin M.d → ℝ => ρ (M.X π)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed ?_
  intro πs π hπs hlim
  have hbdd : Bornology.IsBounded (Set.range πs) := by
    rcases (Metric.tendsto_atTop.mp hlim 1 zero_lt_one) with ⟨N, hN⟩
    rw [Metric.isBounded_iff_subset_closedBall π]
    refine ⟨1 + ∑ k ∈ Finset.range N, dist (πs k) π, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall]
    by_cases hn : n < N
    · have hle : dist (πs n) π ≤ ∑ k ∈ Finset.range N, dist (πs k) π :=
        Finset.single_le_sum (fun k _ => dist_nonneg) (Finset.mem_range.mpr hn)
      linarith
    · push Not at hn
      have h1 : dist (πs n) π < 1 := hN n hn
      have h2 : 0 ≤ ∑ k ∈ Finset.range N, dist (πs k) π := Finset.sum_nonneg fun k _ => dist_nonneg
      linarith
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hnorm_le : ∀ n, ‖πs n‖ ≤ C' := fun n =>
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self n))
      (le_max_left C 0)
  let Y : Ω → ℝ := fun ω => ∑ i : Fin M.d, C' * |M.R i ω - M.r|
  have hY_mem : Y ∈ L :=
    finset_sum_mem_L hL Finset.univ _ fun i _ =>
      hL.smul_mem C' _ (hL.abs_mem _ (R_sub_r_mem_L hL hM i))
  have hlim_pw : ∀ᵐ ω ∂P, Tendsto (fun n => M.X (πs n) ω) atTop (𝓝 (M.X π ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hcoord : ∀ i : Fin M.d, Tendsto (fun n => πs n i) atTop (𝓝 (π i)) := fun i =>
      (continuous_apply i).continuousAt.tendsto.comp hlim
    exact tendsto_finsetSum Finset.univ fun i _ => (hcoord i).mul_const (M.R i ω - M.r)
  have hdom : ∀ n, ∀ᵐ ω ∂P, |M.X (πs n) ω| ≤ Y ω := by
    intro n
    refine Eventually.of_forall fun ω => ?_
    have hcoord_le : ∀ i : Fin M.d, |πs n i| ≤ C' := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (πs n) i) (hnorm_le n)
    calc
      |M.X (πs n) ω| = |∑ i : Fin M.d, πs n i * (M.R i ω - M.r)| := rfl
      _ ≤ ∑ i : Fin M.d, |πs n i * (M.R i ω - M.r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin M.d, |πs n i| * |M.R i ω - M.r| :=
        Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : Fin M.d, C' * |M.R i ω - M.r| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord_le i) (abs_nonneg _)
  have hfatou : ρ (M.X π) ≤ liminf (fun n => ρ (M.X (πs n))) atTop :=
    hF (fun n => M.X (πs n)) (M.X π) Y (fun n => ⟨πs n, rfl⟩) ⟨π, rfl⟩ hY_mem hlim_pw hdom
  exact le_trans hfatou (liminf_le_of_frequently_le' (Eventually.of_forall hπs).frequently)

private lemma lowerSemicontinuous_f_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Set (Ω → ℝ)} (hL : IsRieszL P L)
    {ρ : (Ω → ℝ) → EReal} {M : Market Ω} (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ) :
    LowerSemicontinuous (fun π : Fin M.d → ℝ => max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal)) := by
  have hlsc_rho := lowerSemicontinuous_rho_X P hL hM hF
  have hcont_abs : Continuous (fun π : Fin M.d → ℝ => |∫ ω, M.X π ω ∂P|) :=
    continuous_abs.comp (continuous_integral_X P hL hM)
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed ?_
  intro πs π hπs hlim
  cases y using EReal.rec with
  | bot =>
    exfalso
    have h0 : (0 : EReal) ≤ max (ρ (M.X (πs 0))) 0 + ((|∫ ω, M.X (πs 0) ω ∂P| : ℝ) : EReal) :=
      add_nonneg (le_max_right _ _) (EReal.coe_nonneg.mpr (abs_nonneg _))
    exact not_lt_of_ge (le_trans h0 (hπs 0)) EReal.bot_lt_zero
  | top => exact le_top (a := max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal))
  | coe r =>
    have hlim_a : Tendsto (fun n => |∫ ω, M.X (πs n) ω ∂P|) atTop (𝓝 |∫ ω, M.X π ω ∂P|) :=
      hcont_abs.continuousAt.tendsto.comp hlim
    have hmax_le : max (ρ (M.X π)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| : ℝ) : EReal) := by
      have hfor : ∀ ε : ℝ, 0 < ε → max (ρ (M.X π)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal) := by
        intro ε hε
        have hev : ∀ᶠ n in atTop, |∫ ω, M.X π ω ∂P| - ε < |∫ ω, M.X (πs n) ω ∂P| :=
          hlim_a.eventually (Ioi_mem_nhds (by linarith))
        have hev_le : ∀ᶠ n in atTop, max (ρ (M.X (πs n))) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal) := by
          filter_upwards [hev] with n hn
          have h1 : max (ρ (M.X (πs n))) 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) ≤ (r : EReal) := hπs n
          have h2 : max (ρ (M.X (πs n))) 0 ≤ ((r - |∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) := by
            cases hval : max (ρ (M.X (πs n))) 0 using EReal.rec with
            | bot => exact bot_le
            | top =>
              rw [hval, EReal.top_add_coe] at h1
              exact absurd h1 (not_le_of_gt (EReal.coe_lt_top r))
            | coe v =>
              rw [hval, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
              rw [EReal.coe_le_coe_iff]; linarith
          exact le_trans h2 (EReal.coe_le_coe_iff.mpr (by linarith))
        have hcl : IsClosed {q : Fin M.d → ℝ | max (ρ (M.X q)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} := by
          have hset : {q : Fin M.d → ℝ | max (ρ (M.X q)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} =
              {q : Fin M.d → ℝ | ρ (M.X q) ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} ∩
                {q : Fin M.d → ℝ | (0 : EReal) ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} := by
            ext q; simp
          rw [hset]
          exact (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_rho _).inter isClosed_const
        rcases Filter.eventually_atTop.mp hev_le with ⟨N, hN⟩
        exact hcl.mem_of_tendsto (hlim.comp (tendsto_add_atTop_nat N))
          (Eventually.of_forall fun k => hN (k + N) (Nat.le_add_left N k))
      cases hval : max (ρ (M.X π)) 0 using EReal.rec with
      | bot => exact bot_le
      | top =>
        have h1 := hfor 1 zero_lt_one
        rw [hval] at h1
        exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
      | coe v =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt; push Not at hlt
        let ε : ℝ := (v - (r - |∫ ω, M.X π ω ∂P|)) / 2
        have h1 := hfor ε (by positivity)
        rw [hval, EReal.coe_le_coe_iff] at h1; dsimp only [ε] at h1; linarith
    have hadd : max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) ≤
        ((r - |∫ ω, M.X π ω ∂P| : ℝ) : EReal) + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) :=
      add_le_add hmax_le le_rfl
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

private lemma lsc_comp_continuous {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : β → EReal} {φ : α → β} (hg : LowerSemicontinuous g) (hφ : Continuous φ) :
    LowerSemicontinuous (g ∘ φ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  exact (lowerSemicontinuous_iff_isClosed_preimage.mp hg y).preimage hφ

private lemma isCompact_sublevel_f_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Set (Ω → ℝ)} (hL : IsRieszL P L)
    {ρ : (Ω → ℝ) → EReal} (hρ : IsRiskFunctional P L ρ) {M : Market Ω} (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ)
    (hS : SensitiveToLargeExpectedLossesOn P M.excessSpace ρ)
    (δ : ℝ) (_hδ : 0 ≤ δ) :
    IsCompact {π : Fin M.d → ℝ | max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) ≤ (δ : EReal)} := by
  let f : (Fin M.d → ℝ) → EReal := fun π => max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal)
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_f_rho P hL hM hF
  have hf_star : ∀ π : Fin M.d → ℝ, ∀ lam : ℝ, 1 ≤ lam → (lam : EReal) * f π ≤ f (lam • π) := by
    intro π lam hlam
    have hlam0 : 0 ≤ lam := le_trans zero_le_one hlam
    have h1 : (lam : EReal) * max (ρ (M.X π)) 0 ≤ max (ρ (M.X (lam • π))) 0 := by
      have hst := hρ.star_shaped (M.X π) (X_mem_L hL hM π) lam hlam
      rw [← X_smul] at hst
      by_cases hle0 : ρ (M.X π) ≤ 0
      · rw [max_eq_right hle0, mul_zero]; exact le_max_right _ _
      · push Not at hle0; rw [max_eq_left hle0.le]; exact le_trans hst (le_max_left _ _)
    have h2 : (lam : EReal) * ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) = ((|∫ ω, M.X (lam • π) ω ∂P| : ℝ) : EReal) := by
      rw [← EReal.coe_mul]; congr 1
      have hint : ∫ ω, M.X (lam • π) ω ∂P = lam * ∫ ω, M.X π ω ∂P := by
        simpa [X_smul] using integral_const_mul lam (M.X π)
      rw [hint, abs_mul, abs_of_nonneg hlam0]
    have hdist : (lam : EReal) * f π =
        (lam : EReal) * max (ρ (M.X π)) 0 + (lam : EReal) * ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) :=
      EReal.left_distrib_of_nonneg (le_max_right _ _) (EReal.coe_nonneg.mpr (abs_nonneg _))
    rw [hdist, h2]; exact add_le_add h1 le_rfl
  let A : ℝ → Set (Fin M.d → ℝ) := fun d => {π | f π ≤ (d : EReal)}
  have hA_closed : ∀ d : ℝ, IsClosed (A d) := fun d =>
    lowerSemicontinuous_iff_isClosed_preimage.mp hf_lsc (d : EReal)
  have hA0_bdd : Bornology.IsBounded (A 0) := by
    by_contra hunb
    have hex : ∀ k : ℕ, ∃ π ∈ A 0, (k : ℝ) < ‖π‖ := by
      intro k; by_contra h; push Not at h; apply hunb
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨(k : ℝ), fun π hπ => by simpa [Metric.mem_closedBall, dist_zero_right] using h π hπ⟩
    choose πs hπs_mem hπs_norm using hex
    have hπs_unb : ¬ Bornology.IsBounded (Set.range πs) := by
      intro hb
      rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨C, hC⟩
      obtain ⟨k, hk⟩ := exists_nat_gt C
      have h1 : ‖πs k‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self k)
      linarith [hπs_norm k]
    have hπs_le : ∀ n, ρ (M.X (πs n)) ≤ ((0 : ℝ) : EReal) := fun n => by
      have hfn : f (πs n) ≤ 0 := hπs_mem n
      have hmax_le : max (ρ (M.X (πs n))) 0 ≤ 0 := by
        calc
          max (ρ (M.X (πs n))) 0 = max (ρ (M.X (πs n))) 0 + 0 := (add_zero _).symm
          _ ≤ f (πs n) := add_le_add le_rfl (EReal.coe_nonneg.mpr (abs_nonneg _))
          _ ≤ 0 := hfn
      exact le_trans (le_max_left _ _) hmax_le
    have hπs_int : ∀ n, ∫ ω, M.X (πs n) ω ∂P = 0 := fun n => by
      have hfn : f (πs n) ≤ 0 := hπs_mem n
      have habs_le : ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) ≤ 0 := by
        calc
          ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) = 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) := (zero_add _).symm
          _ ≤ f (πs n) := add_le_add (le_max_right _ _) le_rfl
          _ ≤ 0 := hfn
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at habs_le
      exact abs_nonpos_iff.mp habs_le
    rcases proposition_C_1 P L hL ρ hρ M hM hF 0 le_rfl πs hπs_unb hπs_le with
      ⟨π, hπ_ne, hπ_le, hπ_zero⟩
    rcases hS (M.X π) ⟨π, rfl⟩ (fun h0 => hπ_ne (eq_zero_of_X_ae_zero hM h0))
      (le_of_eq (hπ_zero hπs_int)) with ⟨lam, hlam, hpos⟩
    exact not_lt_of_ge (hπ_le lam hlam) hpos
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hA0_bdd with ⟨R0, hR0⟩
  let R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have hA0_sub : ∀ π ∈ A 0, ‖π‖ < R := fun π hπ => by
    have h1 : ‖π‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hπ
    have h2 : R0 ≤ max R0 0 := le_max_left R0 0
    linarith
  rcases hM.nondegenerate with ⟨i₀, _⟩
  let D : Set (Fin M.d → ℝ) := Metric.sphere 0 R
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_sphere 0 R)
  have : Nonempty D := ⟨⟨R • Pi.single i₀ (1 : ℝ), by
    simp [D, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Pi.norm_single]⟩⟩
  have hmin := (proposition_C_2 (K := D) (fun _ x => f x.1) (fun x => f x.1)
    (fun _ => lsc_comp_continuous hf_lsc continuous_subtype_val) (fun _ => monotone_const)
    (fun _ => tendsto_const_nhds)).1 0
  rcases hmin with ⟨x₀, hx₀_min⟩
  have hx₀_pos : 0 < f x₀.1 := by
    by_contra hle0; push Not at hle0
    have hnorm : ‖x₀.1‖ = R := by
      have hx := x₀.2
      simp only [D, Metric.mem_sphere, dist_zero_right] at hx
      exact hx
    linarith [hA0_sub x₀.1 hle0]
  have hm_ex : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ D, (m : EReal) ≤ f x := by
    cases hval : f x₀.1 using EReal.rec with
    | bot => rw [hval] at hx₀_pos; exact absurd hx₀_pos (not_lt_of_ge bot_le)
    | top =>
      refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      have h1 : f x₀.1 ≤ f x := hx₀_min (Set.mem_univ ⟨x, hx⟩)
      rw [hval] at h1; rw [top_le_iff.mp h1]; exact le_top
    | coe m =>
      rw [hval] at hx₀_pos
      refine ⟨m, by exact_mod_cast hx₀_pos, fun x hx => ?_⟩
      rw [← hval]; exact hx₀_min (Set.mem_univ ⟨x, hx⟩)
  rcases hm_ex with ⟨m, hm_pos, hm_le⟩
  have hA_bdd : Bornology.IsBounded (A δ) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R (δ * R / m), fun π hπ => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hlt : ‖π‖ < R
    · exact le_trans hlt.le (le_max_left _ _)
    · push Not at hlt
      let lam : ℝ := ‖π‖ / R
      have hlam1 : 1 ≤ lam := (one_le_div hR_pos).mpr hlt
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
      let x : Fin M.d → ℝ := lam⁻¹ • π
      have hxD : x ∈ D := by
        simp only [D, Metric.mem_sphere, dist_zero_right, x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hlam_pos), lam]
        field_simp [hR_pos.ne', (lt_of_lt_of_le hR_pos hlt).ne']
      have hstep : (lam : EReal) * (m : EReal) ≤ f π := by
        calc
          (lam : EReal) * (m : EReal) ≤ (lam : EReal) * f x :=
            mul_le_mul_of_nonneg_left (hm_le x hxD) (EReal.coe_nonneg.mpr hlam_pos.le)
          _ ≤ f (lam • x) := hf_star x lam hlam1
          _ = f π := by simp [x, smul_smul, mul_inv_cancel₀ hlam_pos.ne']
      have hle_δ : ((lam * m : ℝ) : EReal) ≤ (δ : EReal) := by
        rw [EReal.coe_mul]; exact le_trans hstep hπ
      rw [EReal.coe_le_coe_iff] at hle_δ
      have hnorm_le : ‖π‖ ≤ δ * R / m := by
        rw [le_div_iff₀ hm_pos]
        have : ‖π‖ * m / R ≤ δ := by simpa [lam, div_mul_eq_mul_div] using hle_δ
        exact (div_le_iff₀ hR_pos).mp this
      exact le_trans hnorm_le (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded (hA_closed δ) hA_bdd

private lemma scaled_mono_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    (hρ : IsRiskFunctional P L ρ) {X : Ω → ℝ} (hX : X ∈ L)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X) ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • X) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hlam : 1 ≤ t / s := (one_le_div hs).mpr hst
  have hstar := hρ.star_shaped (s • X) (hL.smul_mem s X hX) (t / s) hlam
  have hsmul : (t / s) • (s • X) = t • X := by rw [smul_smul, div_mul_cancel₀ t hs.ne']
  rw [hsmul] at hstar
  have hmul := mul_le_mul_of_nonneg_left hstar (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht.le))
  calc
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X)
        = (((t⁻¹ * (t / s) : ℝ) : EReal)) * ρ (s • X) := by
          congr 2; field_simp [hs.ne', ht.ne']
    _ = ((t⁻¹ : ℝ) : EReal) * (((t / s : ℝ) : EReal) * ρ (s • X)) := by
          rw [EReal.coe_mul, mul_assoc]
    _ ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • X) := hmul

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ)
    (hS : SensitiveToLargeExpectedLossesOn P M.excessSpace ρ) :
    (∀ ν : ℝ, 0 ≤ ν → M.rhoNu P ρ ν ≠ ⊥) ∧
    LowerSemicontinuousOn (M.rhoNu P ρ) (Set.Ici 0) ∧
    IsSmallestPosHomMajorant (M.rhoNu P ρ) (M.rhoNu P (rhoInf ρ)) ∧
    (0 < M.rhoNu P (rhoInf ρ) 1 ↔ M.nuPlus P ρ < ⊤) ∧
    (0 < M.rhoNu P (rhoInf ρ) 1 →
      M.nuMin P ρ < ⊤ ∧ M.rhoMin P ρ = M.rhoNu P ρ (M.nuMin P ρ).toReal ∧
        M.rhoMin P ρ ≠ ⊥ ∧ M.rhoMin P ρ ≤ 0) ∧
    (M.rhoNu P (rhoInf ρ) 1 = 0 → M.rhoMin P ρ ≤ 0) ∧
    (M.rhoNu P (rhoInf ρ) 1 < 0 → M.nuMin P ρ = ⊤ ∧ M.rhoMin P ρ = ⊥) := by
  have h21 := display_2_1 P L hL ρ hρ
  have hFS_inf := rhoInf_fatou_sensitivity P L hL ρ hρ M hM hF hS
  have h39 := proposition_3_9 P L hL ρ hρ M hM
  have hstar_nu := h39.1
  have hrho0_le : M.rhoNu P ρ 0 ≤ 0 := h39.2.1
  have hmaj_inf : IsPosHomMajorant (M.rhoNu P ρ) (M.rhoNu P (rhoInf ρ)) := h39.2.2
  have hlsc_rho := lowerSemicontinuous_rho_X P hL hM hF
  have hcont_int := continuous_integral_X P hL hM
  -- 1. M.rhoNu P ρ ν ≠ ⊥ for all ν ≥ 0
  have hne_bot : ∀ ν : ℝ, 0 ≤ ν → M.rhoNu P ρ ν ≠ ⊥ := by
    intro ν hν
    by_cases htop : M.rhoNu P ρ ν = ⊤
    · rw [htop]; exact top_ne_bot
    · have hfin : M.rhoNu P ρ ν < ⊤ := lt_top_iff_ne_top.mpr htop
      rcases (theorem_3_8 P L hL ρ hρ M hM hF hS ν hν hfin).1 with ⟨π, hπ_Pi, _, hπ_min⟩
      have heq : M.rhoNu P ρ ν = ρ (M.X π) :=
        le_antisymm (sInf_le ⟨π, hπ_Pi, rfl⟩) (le_sInf fun _ ⟨π', hπ', h⟩ => h ▸ hπ_min π' hπ')
      rw [heq]
      exact hρ.ne_bot (M.X π) (X_mem_L hL hM π)
  -- 2. LowerSemicontinuousOn (M.rhoNu P ρ) (Set.Ici 0)
  have hsublevel_closed : ∀ y : EReal, IsClosed {ν ∈ Set.Ici (0 : ℝ) | M.rhoNu P ρ ν ≤ y} := by
    intro y
    refine IsSeqClosed.isClosed ?_
    intro νs ν hνs hlim
    have hν0 : 0 ≤ ν := isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall fun n => (hνs n).1)
    refine ⟨hν0, ?_⟩
    cases y using EReal.rec with
    | bot =>
      exfalso
      exact hne_bot (νs 0) (hνs 0).1 (le_bot_iff.mp (hνs 0).2)
    | top => exact le_top (a := M.rhoNu P ρ ν)
    | coe r =>
      have hex_opt : ∀ n, ∃ π ∈ M.optSet P ρ (νs n), True := fun n => by
        have hfin : M.rhoNu P ρ (νs n) < ⊤ := lt_of_le_of_lt (hνs n).2 (EReal.coe_lt_top r)
        rcases (theorem_3_8 P L hL ρ hρ M hM hF hS (νs n) (hνs n).1 hfin).1 with ⟨π, hπ⟩
        exact ⟨π, hπ, trivial⟩
      choose πs hπs _ using hex_opt
      have hρ_πs : ∀ n, ρ (M.X (πs n)) ≤ (r : EReal) := fun n => by
        have heq : M.rhoNu P ρ (νs n) = ρ (M.X (πs n)) :=
          le_antisymm (sInf_le ⟨πs n, (hπs n).1, rfl⟩)
            (le_sInf fun _ ⟨π', hπ', h⟩ => h ▸ (hπs n).2.2 π' hπ')
        exact heq ▸ (hνs n).2
      have hbdd_ν : Bornology.IsBounded (Set.range νs) := by
        rcases (Metric.tendsto_atTop.mp hlim 1 zero_lt_one) with ⟨N, hN⟩
        rw [Metric.isBounded_iff_subset_closedBall ν]
        refine ⟨1 + ∑ k ∈ Finset.range N, dist (νs k) ν, ?_⟩
        rintro _ ⟨n, rfl⟩
        rw [Metric.mem_closedBall]
        by_cases hn : n < N
        · have hle : dist (νs n) ν ≤ ∑ k ∈ Finset.range N, dist (νs k) ν :=
            Finset.single_le_sum (fun k _ => dist_nonneg) (Finset.mem_range.mpr hn)
          linarith
        · push Not at hn
          have h1 : dist (νs n) ν < 1 := hN n hn
          have h2 : 0 ≤ ∑ k ∈ Finset.range N, dist (νs k) ν := Finset.sum_nonneg fun k _ => dist_nonneg
          linarith
      rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd_ν with ⟨C0, hC0⟩
      let C : ℝ := max C0 0
      have hC_nonneg : 0 ≤ C := le_max_right C0 0
      have hν_le : ∀ n, |νs n| ≤ C := fun n => by
        have h1 : |νs n| ≤ C0 := by
          simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
            hC0 (Set.mem_range_self n)
        exact le_trans h1 (le_max_left C0 0)
      let δ : ℝ := max r 0 + C
      have hδ : 0 ≤ δ := add_nonneg (le_max_right r 0) hC_nonneg
      have hK_compact := isCompact_sublevel_f_rho P hL hρ hM hF hS δ hδ
      have hπs_mem : ∀ n, πs n ∈ {π : Fin M.d → ℝ |
          max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) ≤ (δ : EReal)} := fun n => by
        have hmax : max (ρ (M.X (πs n))) 0 ≤ ((max r 0 : ℝ) : EReal) :=
          max_le (le_trans (hρ_πs n) (EReal.coe_le_coe_iff.mpr (le_max_left r 0)))
            (EReal.coe_nonneg.mpr (le_max_right r 0))
        have hint : |∫ ω, M.X (πs n) ω ∂P| ≤ C := by
          have heq : ∫ ω, M.X (πs n) ω ∂P = νs n := (hπs n).1
          rw [heq]; exact hν_le n
        calc
          max (ρ (M.X (πs n))) 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal)
              ≤ ((max r 0 : ℝ) : EReal) + (C : EReal) :=
                add_le_add hmax (EReal.coe_le_coe_iff.mpr hint)
          _ = (δ : EReal) := by simp [δ, EReal.coe_add]
      rcases hK_compact.tendsto_subseq hπs_mem with ⟨π, _, φ, hφ_mono, hφ_lim⟩
      have hπ_Pi : π ∈ M.Pi P ν := by
        have h1 : Tendsto (fun k => ∫ ω, M.X (πs (φ k)) ω ∂P) atTop (𝓝 (∫ ω, M.X π ω ∂P)) :=
          hcont_int.continuousAt.tendsto.comp hφ_lim
        have h2 : Tendsto (fun k => ∫ ω, M.X (πs (φ k)) ω ∂P) atTop (𝓝 ν) := by
          have heq : (fun k => ∫ ω, M.X (πs (φ k)) ω ∂P) = fun k => νs (φ k) := by
            ext k; exact (hπs (φ k)).1
          rw [heq]
          exact hlim.comp hφ_mono.tendsto_atTop
        exact tendsto_nhds_unique h1 h2
      have hπ_le : ρ (M.X π) ≤ (r : EReal) :=
        (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_rho (r : EReal)).mem_of_tendsto
          hφ_lim (Eventually.of_forall fun k => hρ_πs (φ k))
      exact le_trans (sInf_le ⟨π, hπ_Pi, rfl⟩) hπ_le
  have hlsc_nu : LowerSemicontinuousOn (M.rhoNu P ρ) (Set.Ici 0) := by
    intro x hx y hy
    have hcl := hsublevel_closed y
    have hmem : x ∈ {ν ∈ Set.Ici (0 : ℝ) | M.rhoNu P ρ ν ≤ y}ᶜ := fun h => not_lt_of_ge h.2 hy
    have hnhds : {ν ∈ Set.Ici (0 : ℝ) | M.rhoNu P ρ ν ≤ y}ᶜ ∈ 𝓝 x :=
      hcl.isOpen_compl.mem_nhds hmem
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with x' hx' hx'Ici
    by_contra hle
    push Not at hle
    exact hx' ⟨hx'Ici, hle⟩
  -- 3. IsSmallestPosHomMajorant (M.rhoNu P ρ) (M.rhoNu P (rhoInf ρ))
  have hrhoInf0 : M.rhoNu P (rhoInf ρ) 0 = 0 := by
    apply le_antisymm
    · have h0_mem : (0 : Fin M.d → ℝ) ∈ M.Pi P 0 := by
        show ∫ ω, M.X 0 ω ∂P = 0
        have hX0 : M.X 0 = 0 := by ext ω; simp [Market.X]
        rw [hX0]; simp
      have hle := sInf_le (s := (fun π => rhoInf ρ (M.X π)) '' M.Pi P 0) ⟨0, h0_mem, rfl⟩
      have hX0 : M.X 0 = 0 := by ext ω; simp [Market.X]
      dsimp only at hle
      rwa [hX0, h21.2.1.normalised] at hle
    · refine le_sInf ?_
      rintro _ ⟨π, hπ, rfl⟩
      by_cases hπ0 : π = 0
      · have hX0 : M.X 0 = 0 := by ext ω; simp [Market.X]
        dsimp only
        rw [hπ0, hX0, h21.2.1.normalised]
      · have hne : ¬ (M.X π =ᵐ[P] 0) := fun h0 => hπ0 (eq_zero_of_X_ae_zero hM h0)
        rcases hFS_inf.2 (M.X π) ⟨π, rfl⟩ hne (le_of_eq hπ) with ⟨lam, hlam, hpos⟩
        rw [h21.2.2.1 (M.X π) (X_mem_L hL hM π) lam hlam] at hpos
        by_contra hlt; push Not at hlt
        have hle0 := mul_le_mul_of_nonneg_left hlt.le (EReal.coe_nonneg.mpr hlam.le)
        rw [mul_zero] at hle0
        exact not_lt_of_ge hle0 hpos
  have hkey_sup : M.rhoNu P (rhoInf ρ) 1 ≤
      ⨆ n : ℕ, ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ ((n : ℝ) + 1) := by
    let m : EReal := ⨆ n : ℕ, ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ ((n : ℝ) + 1)
    change M.rhoNu P (rhoInf ρ) 1 ≤ m
    by_cases hm_top : m = ⊤
    · rw [hm_top]; exact le_top
    · have hm_lt_top : m < ⊤ := lt_top_iff_ne_top.mpr hm_top
      have hB_ex : ∃ B : ℝ, m < (B : EReal) := by
        cases hm_val : m using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | top => rw [hm_val] at hm_lt_top; exact absurd hm_lt_top (lt_irrefl _)
        | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      rcases hB_ex with ⟨B, hB⟩
      let δ : ℝ := max B 0 + 1
      have hδ : 0 ≤ δ := by positivity
      have hPi1_closed : IsClosed (M.Pi P 1) := isClosed_eq hcont_int continuous_const
      let K : Set (Fin M.d → ℝ) :=
        {π : Fin M.d → ℝ | max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) ≤ (δ : EReal)} ∩ M.Pi P 1
      have hK_compact : IsCompact K :=
        (isCompact_sublevel_f_rho P hL hρ hM hF hS δ hδ).inter_right hPi1_closed
      have hmem_K : ∀ π ∈ M.Pi P 1, ρ (M.X π) ≤ (B : EReal) → π ∈ K := fun π hπ hleB => by
        refine ⟨?_, hπ⟩
        have hmax : max (ρ (M.X π)) 0 ≤ ((max B 0 : ℝ) : EReal) :=
          max_le (le_trans hleB (EReal.coe_le_coe_iff.mpr (le_max_left B 0)))
            (EReal.coe_nonneg.mpr (le_max_right B 0))
        have hint : ∫ ω, M.X π ω ∂P = 1 := hπ
        calc
          max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal)
              = max (ρ (M.X π)) 0 + ((1 : ℝ) : EReal) := by rw [hint, abs_one]
          _ ≤ ((max B 0 : ℝ) : EReal) + ((1 : ℝ) : EReal) := add_le_add hmax le_rfl
          _ = (δ : EReal) := by simp [δ, EReal.coe_add]
      have h0_le_m : M.rhoNu P ρ 1 ≤ m := by
        have h1 := le_iSup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ ((n : ℝ) + 1)) 0
        simpa using h1
      rcases sInf_lt_iff.mp (lt_of_le_of_lt h0_le_m hB) with ⟨_, ⟨π₀, hπ₀_Pi, rfl⟩, hπ₀_lt⟩
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
      have : Nonempty K := ⟨⟨π₀, hmem_K π₀ hπ₀_Pi hπ₀_lt.le⟩⟩
      let tn : ℕ → ℝ := fun n => (n : ℝ) + 1
      have htn_pos : ∀ n, 0 < tn n := fun n => by positivity
      have htn_ge1 : ∀ n, 1 ≤ tn n := fun n => by simp [tn]
      let f : ℕ → K → EReal := fun n x => ((tn n)⁻¹ : ℝ) * ρ ((tn n) • M.X x.1)
      let F : K → EReal := fun x => rhoInf ρ (M.X x.1)
      have hf_lsc : ∀ n, LowerSemicontinuous (f n) := by
        intro n
        have h1 : LowerSemicontinuous (fun π : Fin M.d → ℝ => ρ (M.X (tn n • π))) :=
          lsc_comp_continuous (g := fun π => ρ (M.X π)) (φ := fun π => tn n • π) hlsc_rho
            (continuous_const_smul (tn n))
        have h2 : LowerSemicontinuous (fun π : Fin M.d → ℝ => (((tn n)⁻¹ : ℝ) : EReal) * ρ (M.X (tn n • π))) := by
          rw [lowerSemicontinuous_iff_isClosed_preimage]
          intro y
          have hset : (fun π : Fin M.d → ℝ => (((tn n)⁻¹ : ℝ) : EReal) * ρ (M.X (tn n • π))) ⁻¹' Set.Iic y =
              (fun π : Fin M.d → ℝ => ρ (M.X (tn n • π))) ⁻¹' Set.Iic ((tn n : EReal) * y) := by
            ext π; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h
            · have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (htn_pos n).le)
              rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
            · have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr (htn_pos n).le))
              rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
          rw [hset]
          exact lowerSemicontinuous_iff_isClosed_preimage.mp h1 _
        have heq : f n = (fun π : Fin M.d → ℝ => (((tn n)⁻¹ : ℝ) : EReal) * ρ (M.X (tn n • π))) ∘ Subtype.val := by
          ext x; simp [f, X_smul]
        rw [heq]
        exact lsc_comp_continuous h2 continuous_subtype_val
      have hf_mono : ∀ x : K, Monotone (fun n => f n x) := fun x a b hab =>
        scaled_mono_rho hL hρ (X_mem_L hL hM x.1) (htn_pos a) (by
          simp only [tn]; exact_mod_cast Nat.add_le_add_right hab 1)
      have hf_lim : ∀ x : K, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := fun x => by
        have htn_top : Tendsto tn atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact (h21.1 (M.X x.1) (X_mem_L hL hM x.1)).comp htn_top
      have hC2 := (proposition_C_2 f F hf_lsc hf_mono hf_lim).2.2.1
      have hinf_le : ∀ n, (⨅ x : K, f n x) ≤ m := by
        intro n
        have hstep : (((tn n)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ (tn n) ≤ m :=
          le_iSup (fun k : ℕ => ((((k : ℝ) + 1)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ ((k : ℝ) + 1)) n
        have hltB : (((tn n)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ (tn n) < (B : EReal) :=
          lt_of_le_of_lt hstep hB
        -- Show ⨅ x : K, f n x ≤ ((tn n)⁻¹) * M.rhoNu P ρ (tn n)
        have hle_scaled : (⨅ x : K, f n x) ≤ (((tn n)⁻¹ : ℝ) : EReal) * M.rhoNu P ρ (tn n) := by
          have hmul_le : (tn n : EReal) * (⨅ x : K, f n x) ≤ M.rhoNu P ρ (tn n) := by
            unfold Market.rhoNu
            refine le_sInf ?_
            rintro _ ⟨π, hπ_Pi, rfl⟩
            let π' : Fin M.d → ℝ := (tn n)⁻¹ • π
            have hπ'_Pi1 : π' ∈ M.Pi P 1 := by
              show ∫ ω, M.X π' ω ∂P = 1
              have h1 : ∫ ω, M.X π' ω ∂P = (tn n)⁻¹ * ∫ ω, M.X π ω ∂P := by
                simpa [π', X_smul] using integral_const_mul (tn n)⁻¹ (M.X π)
              rw [h1, hπ_Pi, inv_mul_cancel₀ (htn_pos n).ne']
            have hXeq : tn n • M.X π' = M.X π := by
              rw [← X_smul, smul_smul, mul_inv_cancel₀ (htn_pos n).ne', one_smul]
            by_cases hleB : (((tn n)⁻¹ : ℝ) : EReal) * ρ (M.X π) ≤ (B : EReal)
            · have hρ_leB : ρ (M.X π') ≤ (B : EReal) := by
                have hsc := scaled_mono_rho hL hρ (X_mem_L hL hM π') zero_lt_one (htn_ge1 n)
                simp only [inv_one, EReal.coe_one, one_mul, one_smul, hXeq] at hsc
                exact le_trans hsc hleB
              have hπ'_K : π' ∈ K := hmem_K π' hπ'_Pi1 hρ_leB
              have hle_i : (⨅ x : K, f n x) ≤ f n ⟨π', hπ'_K⟩ := iInf_le (fun x : K => f n x) ⟨π', hπ'_K⟩
              have hm := mul_le_mul_of_nonneg_left hle_i (EReal.coe_nonneg.mpr (htn_pos n).le)
              simpa only [f, hXeq, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (htn_pos n).ne',
                EReal.coe_one, one_mul] using hm
            · push Not at hleB
              -- First get some π_good ∈ K with f n ⟨π_good, _⟩ < B
              have hlt_tnB : M.rhoNu P ρ (tn n) < (tn n : EReal) * (B : EReal) := by
                by_contra hge; push Not at hge
                have hm := mul_le_mul_of_nonneg_left hge (EReal.coe_nonneg.mpr (inv_nonneg.mpr (htn_pos n).le))
                rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
                exact not_lt_of_ge hm hltB
              rcases sInf_lt_iff.mp hlt_tnB with ⟨_, ⟨πg, hπg_Pi, rfl⟩, hπg_lt⟩
              let πg' : Fin M.d → ℝ := (tn n)⁻¹ • πg
              have hπg'_Pi1 : πg' ∈ M.Pi P 1 := by
                show ∫ ω, M.X πg' ω ∂P = 1
                have h1 : ∫ ω, M.X πg' ω ∂P = (tn n)⁻¹ * ∫ ω, M.X πg ω ∂P := by
                  simpa [πg', X_smul] using integral_const_mul (tn n)⁻¹ (M.X πg)
                rw [h1, hπg_Pi, inv_mul_cancel₀ (htn_pos n).ne']
              have hXg_eq : tn n • M.X πg' = M.X πg := by
                rw [← X_smul, smul_smul, mul_inv_cancel₀ (htn_pos n).ne', one_smul]
              have hfg_leB : (((tn n)⁻¹ : ℝ) : EReal) * ρ (M.X πg) ≤ (B : EReal) := by
                have hm := mul_le_mul_of_nonneg_left hπg_lt.le (EReal.coe_nonneg.mpr (inv_nonneg.mpr (htn_pos n).le))
                rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
              have hρg_leB : ρ (M.X πg') ≤ (B : EReal) := by
                have hsc := scaled_mono_rho hL hρ (X_mem_L hL hM πg') zero_lt_one (htn_ge1 n)
                simp only [inv_one, EReal.coe_one, one_mul, one_smul, hXg_eq] at hsc
                exact le_trans hsc hfg_leB
              have hπg'_K : πg' ∈ K := hmem_K πg' hπg'_Pi1 hρg_leB
              have hle_B : (⨅ x : K, f n x) ≤ (B : EReal) :=
                le_trans (iInf_le (fun x : K => f n x) ⟨πg', hπg'_K⟩) (by simpa [f, hXg_eq] using hfg_leB)
              have hm := mul_le_mul_of_nonneg_left (le_trans hle_B hleB.le) (EReal.coe_nonneg.mpr (htn_pos n).le)
              rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
          have hm := mul_le_mul_of_nonneg_left hmul_le (EReal.coe_nonneg.mpr (inv_nonneg.mpr (htn_pos n).le))
          rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (htn_pos n).ne', EReal.coe_one, one_mul] at hm
        exact le_trans hle_scaled hstep
      have hF_le_m : (⨅ x : K, F x) ≤ m :=
        isClosed_Iic.mem_of_tendsto hC2 (Eventually.of_forall hinf_le)
      have hrhoInf_le_F : M.rhoNu P (rhoInf ρ) 1 ≤ ⨅ x : K, F x :=
        le_iInf fun x => sInf_le ⟨x.1, x.2.2, rfl⟩
      exact le_trans hrhoInf_le_F hF_le_m
  have hsmallest : IsSmallestPosHomMajorant (M.rhoNu P ρ) (M.rhoNu P (rhoInf ρ)) := by
    refine ⟨hmaj_inf, ?_⟩
    intro h' hh' ν hν
    rcases eq_or_lt_of_le hν with rfl | hν_pos
    · rw [hrhoInf0]
      have h0_eq : h' 0 = ((2 : ℝ) : EReal) * h' 0 := by
        have h1 := hh'.1 0 le_rfl 2 two_pos
        simpa using h1
      have h0_ne_bot : h' 0 ≠ ⊥ := by
        intro hbot
        have h1 := hh'.2 0 le_rfl
        rw [hbot] at h1
        exact hne_bot 0 le_rfl (le_bot_iff.mp h1)
      cases hval : h' 0 using EReal.rec with
      | bot => exact absurd hval h0_ne_bot
      | top => exact le_top
      | coe r =>
        rw [hval] at h0_eq
        have hr : r = 2 * r := by
          have : (r : EReal) = ((2 * r : ℝ) : EReal) := by
            rwa [← EReal.coe_mul] at h0_eq
          exact_mod_cast this
        have hr0 : r = 0 := by linarith
        simp [hr0]
    · have h1_le : M.rhoNu P (rhoInf ρ) 1 ≤ h' 1 := by
        refine le_trans hkey_sup (iSup_le fun n => ?_)
        have htn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle := hh'.2 ((n : ℝ) + 1) htn_pos.le
        have hhom := hh'.1 1 zero_le_one ((n : ℝ) + 1) htn_pos
        rw [mul_one] at hhom
        rw [hhom] at hle
        have hm := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (inv_nonneg.mpr htn_pos.le))
        rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ htn_pos.ne', EReal.coe_one, one_mul] at hm
      have hL_hom := hmaj_inf.1 1 zero_le_one ν hν_pos
      have hR_hom := hh'.1 1 zero_le_one ν hν_pos
      rw [mul_one] at hL_hom hR_hom
      rw [hL_hom, hR_hom]
      exact mul_le_mul_of_nonneg_left h1_le (EReal.coe_nonneg.mpr hν_pos.le)
  -- 4. 0 < M.rhoNu P (rhoInf ρ) 1 ↔ M.nuPlus P ρ < ⊤
  have hiff_nuPlus : 0 < M.rhoNu P (rhoInf ρ) 1 ↔ M.nuPlus P ρ < ⊤ := by
    constructor
    · intro hpos
      have hex : ∃ ν : ℝ, 0 ≤ ν ∧ 0 < M.rhoNu P ρ ν := by
        by_contra hno; push Not at hno
        have h0_maj : IsPosHomMajorant (M.rhoNu P ρ) (fun _ => (0 : EReal)) :=
          ⟨fun _ _ _ _ => (mul_zero _).symm, hno⟩
        have hle0 := hsmallest.2 (fun _ => (0 : EReal)) h0_maj 1 zero_le_one
        exact not_lt_of_ge hle0 hpos
      rcases hex with ⟨ν, hν0, hνpos⟩
      have hle : M.nuPlus P ρ ≤ ENNReal.ofReal ν :=
        sInf_le ⟨ν, ⟨hν0, hνpos⟩, rfl⟩
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    · intro hlt_top
      have hne : (ENNReal.ofReal '' {ν : ℝ | 0 ≤ ν ∧ 0 < M.rhoNu P ρ ν}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have htop : M.nuPlus P ρ = ⊤ := by unfold Market.nuPlus; rw [hempty, sInf_empty]
        exact not_lt_of_ge (le_of_eq htop.symm) hlt_top
      rcases hne with ⟨_, ⟨ν, ⟨hν0, hνpos⟩, rfl⟩⟩
      have hν_pos : 0 < ν := by
        rcases eq_or_lt_of_le hν0 with rfl | h
        · exact absurd hνpos (not_lt_of_ge hrho0_le)
        · exact h
      have hle : M.rhoNu P ρ ν ≤ (ν : EReal) * M.rhoNu P (rhoInf ρ) 1 := by
        have h1 := hmaj_inf.2 ν hν0
        have h2 := hmaj_inf.1 1 zero_le_one ν hν_pos
        rw [mul_one] at h2
        rwa [h2] at h1
      have hprod_pos : 0 < (ν : EReal) * M.rhoNu P (rhoInf ρ) 1 := lt_of_lt_of_le hνpos hle
      by_contra hle0; push Not at hle0
      have hm := mul_le_mul_of_nonneg_left hle0 (EReal.coe_nonneg.mpr hν_pos.le)
      rw [mul_zero] at hm
      exact not_lt_of_ge hm hprod_pos
  -- Common fact: M.rhoMin P ρ ≤ 0
  have hrhoMin_le0 : M.rhoMin P ρ ≤ 0 :=
    le_trans (sInf_le ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩) hrho0_le
  -- 5. Case (a): 0 < M.rhoNu P (rhoInf ρ) 1
  have hcase_a : 0 < M.rhoNu P (rhoInf ρ) 1 →
      M.nuMin P ρ < ⊤ ∧ M.rhoMin P ρ = M.rhoNu P ρ (M.nuMin P ρ).toReal ∧
        M.rhoMin P ρ ≠ ⊥ ∧ M.rhoMin P ρ ≤ 0 := by
    intro hpos
    have hnuP_lt : M.nuPlus P ρ < ⊤ := hiff_nuPlus.mp hpos
    let vp : ℝ := (M.nuPlus P ρ).toReal
    have hvp_nonneg : 0 ≤ vp := ENNReal.toReal_nonneg
    have hvp_eq : ENNReal.ofReal vp = M.nuPlus P ρ := ENNReal.ofReal_toReal hnuP_lt.ne
    have hgt_vp : ∀ ν : ℝ, vp < ν → 0 < M.rhoNu P ρ ν := by
      intro ν hν
      have hlt : M.nuPlus P ρ < ENNReal.ofReal ν := by
        rw [← hvp_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hvp_nonneg hν)).mpr hν
      rcases sInf_lt_iff.mp hlt with ⟨_, ⟨ν₀, ⟨hν₀0, hν₀pos⟩, rfl⟩, hν₀_lt⟩
      have hν₀_lt_ν : ν₀ < ν :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hvp_nonneg hν)).mp hν₀_lt
      have hν₀_pos : 0 < ν₀ := by
        rcases eq_or_lt_of_le hν₀0 with rfl | h
        · exact absurd hν₀pos (not_lt_of_ge hrho0_le)
        · exact h
      have hlam1 : 1 ≤ ν / ν₀ := (one_le_div hν₀_pos).mpr hν₀_lt_ν.le
      have hst := hstar_nu ν₀ hν₀0 (ν / ν₀) hlam1
      rw [div_mul_cancel₀ ν hν₀_pos.ne'] at hst
      have hprod_pos : 0 < ((ν / ν₀ : ℝ) : EReal) * M.rhoNu P ρ ν₀ := by
        have hlam_pos : (0 : ℝ) < ν / ν₀ := lt_of_lt_of_le zero_lt_one hlam1
        cases hv : M.rhoNu P ρ ν₀ using EReal.rec with
        | bot => rw [hv] at hν₀pos; exact absurd hν₀pos (not_lt_of_ge bot_le)
        | top =>
          rw [EReal.coe_mul_top_of_pos hlam_pos]
          exact EReal.zero_lt_top
        | coe r =>
          rw [hv] at hν₀pos
          have hr : 0 < r := by exact_mod_cast hν₀pos
          rw [← EReal.coe_mul]
          exact EReal.coe_pos.mpr (mul_pos hlam_pos hr)
      exact lt_of_lt_of_le hprod_pos hst
    let I : Set ℝ := Set.Icc 0 vp
    have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty I := ⟨⟨0, Set.left_mem_Icc.mpr hvp_nonneg⟩⟩
    have hlsc_I : LowerSemicontinuous (fun x : I => M.rhoNu P ρ x.1) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      have hpre : (fun x : I => M.rhoNu P ρ x.1) ⁻¹' Set.Iic y =
          Subtype.val ⁻¹' {ν ∈ Set.Ici (0 : ℝ) | M.rhoNu P ρ ν ≤ y} := by
        ext x; simp [x.2.1]
      rw [hpre]
      exact (hsublevel_closed y).preimage continuous_subtype_val
    rcases (proposition_C_2 (K := I) (fun _ x => M.rhoNu P ρ x.1) (fun x => M.rhoNu P ρ x.1)
      (fun _ => hlsc_I) (fun _ => monotone_const) (fun _ => tendsto_const_nhds)).1 0 with ⟨x₀, hx₀_min⟩
    let m : EReal := M.rhoNu P ρ x₀.1
    have hm_le0 : m ≤ 0 :=
      le_trans (hx₀_min (Set.mem_univ ⟨0, Set.left_mem_Icc.mpr hvp_nonneg⟩)) hrho0_le
    have hm_le_all : ∀ ν : ℝ, 0 ≤ ν → m ≤ M.rhoNu P ρ ν := by
      intro ν hν
      by_cases hle : ν ≤ vp
      · exact hx₀_min (Set.mem_univ ⟨ν, hν, hle⟩)
      · push Not at hle
        exact le_trans hm_le0 (hgt_vp ν hle).le
    have hrhoMin_eq_m : M.rhoMin P ρ = m :=
      le_antisymm (sInf_le ⟨x₀.1, x₀.2.1, rfl⟩) (le_sInf fun _ ⟨ν, hν, h⟩ => h ▸ hm_le_all ν hν)
    let Smin : Set ℝ := I ∩ {ν ∈ Set.Ici (0 : ℝ) | M.rhoNu P ρ ν ≤ m}
    have hSmin_ne : Smin.Nonempty := ⟨x₀.1, x₀.2, x₀.2.1, le_rfl⟩
    have hSmin_bdd : BddAbove Smin := ⟨vp, fun ν hν => hν.1.2⟩
    have hSmin_closed : IsClosed Smin := isClosed_Icc.inter (hsublevel_closed m)
    let νstar : ℝ := sSup Smin
    have hνstar_mem : νstar ∈ Smin := hSmin_closed.csSup_mem hSmin_ne hSmin_bdd
    have hνstar_eq : M.rhoNu P ρ νstar = m :=
      le_antisymm hνstar_mem.2.2 (hm_le_all νstar hνstar_mem.1.1)
    have hνstar_strict : ∀ ν' : ℝ, νstar < ν' → M.rhoNu P ρ νstar < M.rhoNu P ρ ν' := by
      intro ν' hν'
      rw [hνstar_eq]
      by_cases hle : ν' ≤ vp
      · by_contra hle_m; push Not at hle_m
        have hmem : ν' ∈ Smin := ⟨⟨le_trans hνstar_mem.1.1 hν'.le, hle⟩,
          le_trans hνstar_mem.1.1 hν'.le, hle_m⟩
        exact not_lt_of_ge (le_csSup hSmin_bdd hmem) hν'
      · push Not at hle
        exact lt_of_le_of_lt hm_le0 (hgt_vp ν' hle)
    have hnuMin_eq : M.nuMin P ρ = ENNReal.ofReal νstar := by
      apply le_antisymm
      · exact sInf_le ⟨νstar, ⟨hνstar_mem.1.1, hνstar_strict⟩, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨ν, ⟨hν0, hν_strict⟩, rfl⟩
        have hle : νstar ≤ ν := by
          by_contra hlt; push Not at hlt
          have h1 := hν_strict νstar hlt
          rw [hνstar_eq] at h1
          exact not_lt_of_ge (hm_le_all ν hν0) h1
        exact ENNReal.ofReal_le_ofReal hle
    refine ⟨?_, ?_, ?_, hrhoMin_le0⟩
    · rw [hnuMin_eq]; exact ENNReal.ofReal_lt_top
    · rw [hnuMin_eq, ENNReal.toReal_ofReal hνstar_mem.1.1, hνstar_eq, hrhoMin_eq_m]
    · rw [hrhoMin_eq_m]; exact hne_bot x₀.1 x₀.2.1
  -- 7. Case (c): M.rhoNu P (rhoInf ρ) 1 < 0
  have hcase_c : M.rhoNu P (rhoInf ρ) 1 < 0 → M.nuMin P ρ = ⊤ ∧ M.rhoMin P ρ = ⊥ := by
    intro hneg
    have hc_ex : ∃ c : ℝ, c < 0 ∧ M.rhoNu P (rhoInf ρ) 1 ≤ (c : EReal) := by
      cases hval : M.rhoNu P (rhoInf ρ) 1 using EReal.rec with
      | bot => exact ⟨-1, by linarith, bot_le⟩
      | top => rw [hval] at hneg; exact absurd hneg (not_lt_of_ge le_top)
      | coe r =>
        rw [hval] at hneg
        exact ⟨r, by exact_mod_cast hneg, le_rfl⟩
    rcases hc_ex with ⟨c, hc_neg, hc_ge⟩
    have hbound : ∀ ν : ℝ, 0 < ν → M.rhoNu P ρ ν ≤ ((ν * c : ℝ) : EReal) := fun ν hν => by
      have h1 := hmaj_inf.2 ν hν.le
      have h2 := hmaj_inf.1 1 zero_le_one ν hν
      rw [mul_one] at h2
      rw [h2] at h1
      calc
        M.rhoNu P ρ ν ≤ (ν : EReal) * M.rhoNu P (rhoInf ρ) 1 := h1
        _ ≤ (ν : EReal) * (c : EReal) := mul_le_mul_of_nonneg_left hc_ge (EReal.coe_nonneg.mpr hν.le)
        _ = ((ν * c : ℝ) : EReal) := (EReal.coe_mul ν c).symm
    have hnuMin_top : M.nuMin P ρ = ⊤ := by
      have hempty : {ν : ℝ | 0 ≤ ν ∧ ∀ ν' : ℝ, ν < ν' → M.rhoNu P ρ ν < M.rhoNu P ρ ν'} = ∅ := by
        ext ν
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_lt]
        intro hν0
        have hR_ex : ∃ R : ℝ, (R : EReal) ≤ M.rhoNu P ρ ν := by
          cases hval : M.rhoNu P ρ ν using EReal.rec with
          | bot => exact absurd hval (hne_bot ν hν0)
          | top => exact ⟨0, le_top⟩
          | coe r => exact ⟨r, le_rfl⟩
        rcases hR_ex with ⟨R, hR⟩
        let ν' : ℝ := max (ν + 1) ((|R| + 1) / (-c))
        have hν'_gt : ν < ν' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hν'_pos : 0 < ν' := lt_of_le_of_lt hν0 hν'_gt
        have hν'_ge : (|R| + 1) / (-c) ≤ ν' := le_max_right _ _
        have hprod : ν' * c ≤ R := by
          have hpos_negc : 0 < -c := by linarith
          have h1 : |R| + 1 ≤ ν' * (-c) := (div_le_iff₀ hpos_negc).mp hν'_ge
          have h2 : -|R| ≤ R := neg_abs_le R
          linarith
        refine ⟨ν', hν'_gt, le_trans (hbound ν' hν'_pos) (le_trans (EReal.coe_le_coe_iff.mpr hprod) hR)⟩
      unfold Market.nuMin
      rw [hempty, Set.image_empty, sInf_empty]
    have hrhoMin_bot : M.rhoMin P ρ = ⊥ := by
      rw [eq_bot_iff]
      by_contra hlt; push Not at hlt
      cases hval : M.rhoMin P ρ using EReal.rec with
      | bot => rw [hval] at hlt; exact lt_irrefl _ hlt
      | top => rw [hval] at hrhoMin_le0; exact absurd hrhoMin_le0 (not_le_of_gt EReal.zero_lt_top)
      | coe r =>
        let ν : ℝ := max 1 ((|r| + 1) / (-c))
        have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hν_ge : (|r| + 1) / (-c) ≤ ν := le_max_right _ _
        have hprod : ν * c < r := by
          have hpos_negc : 0 < -c := by linarith
          have h1 : |r| + 1 ≤ ν * (-c) := (div_le_iff₀ hpos_negc).mp hν_ge
          have h2 : -|r| ≤ r := neg_abs_le r
          linarith
        have hle : M.rhoMin P ρ ≤ ((ν * c : ℝ) : EReal) :=
          le_trans (sInf_le ⟨ν, hν_pos.le, rfl⟩) (hbound ν hν_pos)
        rw [hval, EReal.coe_le_coe_iff] at hle
        linarith
    exact ⟨hnuMin_top, hrhoMin_bot⟩
  exact ⟨hne_bot, hlsc_nu, hsmallest, hiff_nuPlus, hcase_a, fun _ => hrhoMin_le0, hcase_c⟩
