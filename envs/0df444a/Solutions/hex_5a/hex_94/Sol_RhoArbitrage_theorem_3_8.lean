-- Prove2me | solution 1 for RhoArbitrage.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:21:00.6584+00:00
-- url     : https://prove2.me/submissions/c682b89e-73a8-46e9-ba42-499929983448

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_8d.hex_0e.Def_RhoArbitrage_HasFatouOn
import Definitions.hex_f8.hex_9e.Def_RhoArbitrage_SensitiveToLargeExpectedLossesOn
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market
import Definitions.hex_12.hex_51.Def_RhoArbitrage_Market_rhoNu
import Theorems.hex_f2.hex_b3.Thm_RhoArbitrage_proposition_C_1

open MeasureTheory Filter Topology RhoArbitrage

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
    let C : ℝ := 1 + ∑ k ∈ Finset.range N, dist (πs k) π
    refine ⟨C, ?_⟩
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
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hnorm_le : ∀ n, ‖πs n‖ ≤ C' := fun n => by
    have h1 : ‖πs n‖ ≤ C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self n)
    exact le_trans h1 (le_max_left C 0)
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
      _ = ∑ i : Fin M.d, |πs n i| * |M.R i ω - M.r| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : Fin M.d, C' * |M.R i ω - M.r| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord_le i) (abs_nonneg _)
  have hfatou : ρ (M.X π) ≤ liminf (fun n => ρ (M.X (πs n))) atTop :=
    hF (fun n => M.X (πs n)) (M.X π) Y (fun n => ⟨πs n, rfl⟩) ⟨π, rfl⟩ hY_mem hlim_pw hdom
  have hle_y : liminf (fun n => ρ (M.X (πs n))) atTop ≤ y :=
    liminf_le_of_frequently_le' (Eventually.of_forall hπs).frequently
  exact le_trans hfatou hle_y

private lemma exists_isMinOn_of_lsc_compact {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) (hne : s.Nonempty)
    {g : α → EReal} (hg : LowerSemicontinuous g) :
    ∃ x ∈ s, IsMinOn g s x := by
  let m : EReal := sInf (g '' s)
  have hsub : ∀ b : EReal, m < b → (s ∩ {x | g x ≤ b}).Nonempty := by
    intro b hb
    rcases sInf_lt_iff.mp hb with ⟨y, ⟨x, hx, rfl⟩, hxb⟩
    exact ⟨x, hx, hxb.le⟩
  by_cases hm : m = ⊤
  · rcases hne with ⟨x, hx⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have hmle : m ≤ g y := sInf_le ⟨y, hy, rfl⟩
    rw [hm] at hmle
    show g x ≤ g y
    rw [top_le_iff.mp hmle]
    exact le_top
  · have hclosed : ∀ b : {b : EReal // m < b}, IsClosed {x | g x ≤ b.1} := fun b =>
      lowerSemicontinuous_iff_isClosed_preimage.mp hg b.1
    have hne_fin : ∀ t : Finset {b : EReal // m < b}, (s ∩ ⋂ b ∈ t, {x | g x ≤ b.1}).Nonempty := by
      intro t
      by_cases ht : t.Nonempty
      · let b0 : {b : EReal // m < b} :=
          Classical.choose (Finset.exists_min_image t (fun b => b.1) ht)
        have hb0_spec := Classical.choose_spec (Finset.exists_min_image t (fun b => b.1) ht)
        rcases hsub b0.1 b0.2 with ⟨x, hxs, hxb0⟩
        refine ⟨x, hxs, Set.mem_iInter₂.mpr fun b hb => le_trans hxb0 (hb0_spec.2 b hb)⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        simpa using hne
    have hinter := hs.inter_iInter_nonempty (fun b : {b : EReal // m < b} => {x | g x ≤ b.1})
      hclosed hne_fin
    rcases hinter with ⟨x, hxs, hx_all⟩
    refine ⟨x, hxs, fun y hy => ?_⟩
    have hxm : g x ≤ m := by
      by_contra hlt
      push Not at hlt
      rcases exists_between hlt with ⟨b, hmb, hbx⟩
      have hxb : g x ≤ b := Set.mem_iInter.mp hx_all ⟨b, hmb⟩
      exact not_lt_of_ge hxb hbx
    exact le_trans hxm (sInf_le ⟨y, hy, rfl⟩)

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
  | top =>
    exact le_top (a := max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal))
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
              rw [EReal.coe_le_coe_iff]
              linarith
          exact le_trans h2 (EReal.coe_le_coe_iff.mpr (by linarith))
        have hcl : IsClosed {q : Fin M.d → ℝ | max (ρ (M.X q)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} := by
          have hset : {q : Fin M.d → ℝ | max (ρ (M.X q)) 0 ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} =
              {q : Fin M.d → ℝ | ρ (M.X q) ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} ∩
                {q : Fin M.d → ℝ | (0 : EReal) ≤ ((r - |∫ ω, M.X π ω ∂P| + ε : ℝ) : EReal)} := by
            ext q; simp [max_le_iff]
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
        by_contra hlt
        push Not at hlt
        let ε : ℝ := (v - (r - |∫ ω, M.X π ω ∂P|)) / 2
        have hε : 0 < ε := by positivity
        have h1 := hfor ε hε
        rw [hval, EReal.coe_le_coe_iff] at h1
        dsimp only [ε] at h1
        linarith
    have hadd : max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) ≤
        ((r - |∫ ω, M.X π ω ∂P| : ℝ) : EReal) + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) :=
      add_le_add hmax_le le_rfl
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ)
    (hS : SensitiveToLargeExpectedLossesOn P M.excessSpace ρ) (ν : ℝ) (hν : 0 ≤ ν)
    (hfin : M.rhoNu P ρ ν < ⊤) :
    (M.optSet P ρ ν).Nonempty ∧ IsCompact (M.optSet P ρ ν) := by
  let f : (Fin M.d → ℝ) → EReal := fun π => max (ρ (M.X π)) 0 + ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal)
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_f_rho P hL hM hF
  have hlsc_rho : LowerSemicontinuous (fun π : Fin M.d → ℝ => ρ (M.X π)) :=
    lowerSemicontinuous_rho_X P hL hM hF
  have hf_star : ∀ π : Fin M.d → ℝ, ∀ lam : ℝ, 1 ≤ lam → (lam : EReal) * f π ≤ f (lam • π) := by
    intro π lam hlam
    have hlam0 : 0 ≤ lam := le_trans zero_le_one hlam
    have h1 : (lam : EReal) * max (ρ (M.X π)) 0 ≤ max (ρ (M.X (lam • π))) 0 := by
      have hst := hρ.star_shaped (M.X π) (X_mem_L hL hM π) lam hlam
      rw [← X_smul] at hst
      by_cases hle0 : ρ (M.X π) ≤ 0
      · rw [max_eq_right hle0, mul_zero]
        exact le_max_right _ _
      · push Not at hle0
        rw [max_eq_left hle0.le]
        exact le_trans hst (le_max_left _ _)
    have h2 : (lam : EReal) * ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) = ((|∫ ω, M.X (lam • π) ω ∂P| : ℝ) : EReal) := by
      rw [← EReal.coe_mul]
      congr 1
      have hint : ∫ ω, M.X (lam • π) ω ∂P = lam * ∫ ω, M.X π ω ∂P := by
        simpa [X_smul] using integral_const_mul lam (M.X π)
      rw [hint, abs_mul, abs_of_nonneg hlam0]
    have hdist : (lam : EReal) * f π =
        (lam : EReal) * max (ρ (M.X π)) 0 + (lam : EReal) * ((|∫ ω, M.X π ω ∂P| : ℝ) : EReal) :=
      EReal.left_distrib_of_nonneg (le_max_right _ _) (EReal.coe_nonneg.mpr (abs_nonneg _))
    rw [hdist, h2]
    exact add_le_add h1 le_rfl
  let A : ℝ → Set (Fin M.d → ℝ) := fun δ => {π | f π ≤ (δ : EReal)}
  have hA_closed : ∀ δ : ℝ, IsClosed (A δ) := fun δ =>
    lowerSemicontinuous_iff_isClosed_preimage.mp hf_lsc (δ : EReal)
  have hA0_bdd : Bornology.IsBounded (A 0) := by
    by_contra hunb
    have hex : ∀ k : ℕ, ∃ π ∈ A 0, (k : ℝ) < ‖π‖ := by
      intro k
      by_contra h
      push Not at h
      apply hunb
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
    have hπs_le : ∀ n, ρ (M.X (πs n)) ≤ ((0 : ℝ) : EReal) := by
      intro n
      have hfn : f (πs n) ≤ 0 := hπs_mem n
      have hmax_le : max (ρ (M.X (πs n))) 0 ≤ 0 := by
        calc
          max (ρ (M.X (πs n))) 0 = max (ρ (M.X (πs n))) 0 + 0 := (add_zero _).symm
          _ ≤ max (ρ (M.X (πs n))) 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) :=
            add_le_add le_rfl (EReal.coe_nonneg.mpr (abs_nonneg _))
          _ ≤ 0 := hfn
      exact le_trans (le_max_left _ _) hmax_le
    have hπs_int : ∀ n, ∫ ω, M.X (πs n) ω ∂P = 0 := by
      intro n
      have hfn : f (πs n) ≤ 0 := hπs_mem n
      have habs_le : ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) ≤ 0 := by
        calc
          ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) = 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) := (zero_add _).symm
          _ ≤ max (ρ (M.X (πs n))) 0 + ((|∫ ω, M.X (πs n) ω ∂P| : ℝ) : EReal) :=
            add_le_add (le_max_right _ _) le_rfl
          _ ≤ 0 := hfn
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at habs_le
      exact abs_nonpos_iff.mp habs_le
    rcases proposition_C_1 P L hL ρ hρ M hM hF 0 le_rfl πs hπs_unb hπs_le with
      ⟨π, hπ_ne, hπ_le, hπ_zero⟩
    have hX_ne : ¬ (M.X π =ᵐ[P] 0) := fun h0 => hπ_ne (eq_zero_of_X_ae_zero hM h0)
    have hX_int : ∫ ω, M.X π ω ∂P ≤ 0 := le_of_eq (hπ_zero hπs_int)
    rcases hS (M.X π) ⟨π, rfl⟩ hX_ne hX_int with ⟨lam, hlam, hpos⟩
    exact not_lt_of_ge (hπ_le lam hlam) hpos
  have hA_compact : ∀ δ : ℝ, 0 ≤ δ → IsCompact (A δ) := by
    intro δ hδ
    rcases (Metric.isBounded_iff_subset_closedBall 0).mp hA0_bdd with ⟨R0, hR0⟩
    let R : ℝ := max R0 0 + 1
    have hR_pos : 0 < R := by positivity
    have hA0_sub : ∀ π ∈ A 0, ‖π‖ < R := fun π hπ => by
      have h1 : ‖π‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hπ
      have h2 : R0 ≤ max R0 0 := le_max_left R0 0
      linarith
    rcases hM.nondegenerate with ⟨i₀, _⟩
    let D : Set (Fin M.d → ℝ) := Metric.sphere 0 R
    have hD_compact : IsCompact D := isCompact_sphere 0 R
    have hD_ne : D.Nonempty := by
      refine ⟨R • Pi.single i₀ (1 : ℝ), ?_⟩
      simp [D, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Pi.norm_single]
    rcases exists_isMinOn_of_lsc_compact hD_compact hD_ne hf_lsc with ⟨x₀, hx₀D, hx₀_min⟩
    have hx₀_pos : 0 < f x₀ := by
      by_contra hle0
      push Not at hle0
      have hx₀_mem : x₀ ∈ A 0 := hle0
      have hnorm : ‖x₀‖ = R := by simpa [D, Metric.mem_sphere, dist_zero_right] using hx₀D
      linarith [hA0_sub x₀ hx₀_mem]
    have hm_ex : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ D, (m : EReal) ≤ f x := by
      cases hval : f x₀ using EReal.rec with
      | bot =>
        rw [hval] at hx₀_pos
        exact absurd hx₀_pos (not_lt_of_ge bot_le)
      | top =>
        refine ⟨1, zero_lt_one, fun x hx => ?_⟩
        have h1 : f x₀ ≤ f x := hx₀_min hx
        rw [hval] at h1
        rw [top_le_iff.mp h1]
        exact le_top
      | coe m =>
        rw [hval] at hx₀_pos
        have hm_pos : 0 < m := by exact_mod_cast hx₀_pos
        refine ⟨m, hm_pos, fun x hx => ?_⟩
        rw [← hval]
        exact hx₀_min hx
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
          rw [EReal.coe_mul]
          exact le_trans hstep hπ
        rw [EReal.coe_le_coe_iff] at hle_δ
        have hnorm_le : ‖π‖ ≤ δ * R / m := by
          rw [le_div_iff₀ hm_pos]
          have : ‖π‖ * m / R ≤ δ := by simpa [lam, div_mul_eq_mul_div] using hle_δ
          exact (div_le_iff₀ hR_pos).mp this
        exact le_trans hnorm_le (le_max_right _ _)
    exact Metric.isCompact_of_isClosed_isBounded (hA_closed δ) hA_bdd
  have hB_ex : ∃ B : ℝ, M.rhoNu P ρ ν < (B : EReal) := by
    cases hval : M.rhoNu P ρ ν using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => rw [hval] at hfin; exact absurd hfin (lt_irrefl _)
    | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  rcases hB_ex with ⟨B, hB⟩
  let δ : ℝ := max B 0 + ν
  have hδ : 0 ≤ δ := add_nonneg (le_max_right B 0) hν
  have hPi_closed : IsClosed (M.Pi P ν) :=
    isClosed_eq (continuous_integral_X P hL hM) continuous_const
  let K : Set (Fin M.d → ℝ) := A δ ∩ M.Pi P ν
  have hK_compact : IsCompact K := (hA_compact δ hδ).inter_right hPi_closed
  have hmem_K : ∀ π ∈ M.Pi P ν, ρ (M.X π) ≤ (B : EReal) → π ∈ K := by
    intro π hπ hleB
    refine ⟨?_, hπ⟩
    have hmax : max (ρ (M.X π)) 0 ≤ ((max B 0 : ℝ) : EReal) := by
      apply max_le
      · exact le_trans hleB (EReal.coe_le_coe_iff.mpr (le_max_left B 0))
      · exact EReal.coe_nonneg.mpr (le_max_right B 0)
    have hint : ∫ ω, M.X π ω ∂P = ν := hπ
    have habs : |∫ ω, M.X π ω ∂P| = ν := by rw [hint, abs_of_nonneg hν]
    calc
      f π = max (ρ (M.X π)) 0 + (ν : EReal) := by simp [f, habs]
      _ ≤ ((max B 0 : ℝ) : EReal) + (ν : EReal) := add_le_add hmax le_rfl
      _ = (δ : EReal) := by simp [δ, EReal.coe_add]
  rcases sInf_lt_iff.mp hB with ⟨y, ⟨π₀, hπ₀_Pi, rfl⟩, hπ₀_lt⟩
  have hK_ne : K.Nonempty := ⟨π₀, hmem_K π₀ hπ₀_Pi hπ₀_lt.le⟩
  rcases exists_isMinOn_of_lsc_compact hK_compact hK_ne hlsc_rho with ⟨πstar, hπstar_K, hπstar_min⟩
  have hπstar_ltB : ρ (M.X πstar) < (B : EReal) :=
    lt_of_le_of_lt (hπstar_min (hmem_K π₀ hπ₀_Pi hπ₀_lt.le)) hπ₀_lt
  have hπstar_opt : πstar ∈ M.optSet P ρ ν := by
    refine ⟨hπstar_K.2, lt_trans hπstar_ltB (EReal.coe_lt_top B), ?_⟩
    intro π' hπ'_Pi
    by_cases hleB : ρ (M.X π') ≤ (B : EReal)
    · exact hπstar_min (hmem_K π' hπ'_Pi hleB)
    · push Not at hleB
      exact (lt_trans hπstar_ltB hleB).le
  refine ⟨⟨πstar, hπstar_opt⟩, ?_⟩
  have hopt_eq : M.optSet P ρ ν = K ∩ {π | ρ (M.X π) ≤ ρ (M.X πstar)} := by
    ext π
    constructor
    · intro hπ
      have hle_star : ρ (M.X π) ≤ ρ (M.X πstar) := hπ.2.2 πstar hπstar_K.2
      exact ⟨hmem_K π hπ.1 (le_trans hle_star hπstar_ltB.le), hle_star⟩
    · rintro ⟨hπK, hle_star⟩
      exact ⟨hπK.2, lt_of_le_of_lt hle_star hπstar_opt.2.1,
        fun π' hπ'_Pi => le_trans hle_star (hπstar_opt.2.2 π' hπ'_Pi)⟩
  rw [hopt_eq]
  exact hK_compact.inter_right (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_rho _)
