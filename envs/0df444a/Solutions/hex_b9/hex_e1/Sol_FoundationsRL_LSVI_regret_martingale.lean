-- Prove2me | solution 1 for FoundationsRL.LSVI.regret_martingale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:42:18.836176+00:00
-- url     : https://prove2.me/submissions/bfaf8103-9ed7-457f-b387-1ce93887fe4e

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_b0.hex_c9.Thm_FoundationsRL_LSVI_supermart_tail
import Theorems.hex_ac.hex_13.Thm_FoundationsRL_LSVI_run_trans_facts
import Theorems.hex_57.hex_99.Thm_FoundationsRL_LSVI_run_init_facts
import Theorems.hex_b2.hex_8e.Thm_FoundationsRL_LSVI_gapClip_measurable

open MeasureTheory ProbabilityTheory
open FoundationsRL.LSVI

lemma RM_pmf_bound {S : Type*} (p : PMF S) (f : S → ℝ) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∀ y, f y ≤ 1) :
    0 ≤ ∑' y, (p y).toReal * f y ∧ ∑' y, (p y).toReal * f y ≤ 1 := by
  have hs : Summable fun y => (p y).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hs2 : Summable fun y => (p y).toReal * f y :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (h0 y))
      (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 y)) hs
  refine ⟨tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (h0 y), ?_⟩
  calc ∑' y, (p y).toReal * f y ≤ ∑' y, (p y).toReal :=
        hs2.tsum_le_tsum (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 y)) hs
    _ = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun y => p.apply_ne_top y), p.tsum_coe]; simp

lemma RM_clip_bound (x : ℝ) : 0 ≤ clip01 x ∧ clip01 x ≤ 1 := by
  unfold clip01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma RM_reindex (H T : ℕ) (hH : 0 < H) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.range (T * H), f (n / H) (n % H) =
      ∑ t ∈ Finset.range T, ∑ h ∈ Finset.range H, f t h := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x < H := Finset.mem_range.1 hx
    have e1 : (T * H + x) / H = T := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hx', zero_add]
    have e2 : (T * H + x) % H = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
    rw [e1, e2]

lemma RM_Icc (T : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, g t = ∑ t ∈ Finset.range T, g (1 + t) := by
  rw [show Finset.Icc 1 T = Finset.Ico 1 (T + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range] <;> simp

lemma RM_idx (H n : ℕ) : timeIdx H (1 + n / H) (n % H) = n + n / H := by
  unfold timeIdx
  have h := Nat.div_add_mod n H
  rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_one, Nat.mul_comm (n / H) H]
  generalize n / H = q at *
  generalize H * q = a at *
  omega

lemma RM_idx_succ (H t h : ℕ) : timeIdx H t (h + 1) = timeIdx H t h + 1 := by
  unfold timeIdx; ring

lemma RM_idx_zero_le (H t h : ℕ) : timeIdx H t 0 ≤ timeIdx H t h := by
  unfold timeIdx; simp

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ δ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol) :
    μ {ω | Real.sqrt (2 * T * H * Real.log (2 / δ)) <
        ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H,
          regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
            (fun j k => θhat j k ω) t h} ≤ ENNReal.ofReal (δ / 2) := by
  rcases Nat.eq_zero_or_pos H with hH0 | hH
  · subst hH0
    refine le_trans (measure_mono (fun ω hω => ?_ : _ ⊆ (∅ : Set Ω))) (by simp)
    simp only [Set.mem_ofPred_eq, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero] at hω
    exact absurd hω (not_lt.2 (Real.sqrt_nonneg _))
  rcases Nat.eq_zero_or_pos T with hT0 | hT
  · subst hT0
    refine le_trans (measure_mono (fun ω hω => ?_ : _ ⊆ (∅ : Set Ω))) (by simp)
    have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    simp only [Set.mem_ofPred_eq, he, Finset.sum_empty] at hω
    exact absurd hω (not_lt.2 (Real.sqrt_nonneg _))

  let gcf : ℕ → ℕ → S → Ω → ℝ := fun t h x ω => gapClip M ϕ R H (fun j k => st j k ω)
    (fun j k y => pol j k y ω) (fun j k => θhat j k ω) t h x
  let Ep : ℕ → ℕ → Ω → ℝ := fun t h ω => if h = 0 then
      ∑' y, (M.d1 y).toReal * gcf t 1 y ω
    else ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * gcf t (h + 1) y ω
  have hgb : ∀ t h x ω, 0 ≤ gcf t h x ω ∧ gcf t h x ω ≤ 1 := fun t h x ω =>
    RM_clip_bound _
  have hgabs : ∀ t h x ω, |gcf t h x ω| ≤ 1 := fun t h x ω =>
    abs_le.2 ⟨by linarith [(hgb t h x ω).1], (hgb t h x ω).2⟩
  have hreg : ∀ t h ω, regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
      (fun j k => θhat j k ω) t h = Ep t h ω - gcf t (h + 1) (st t (h + 1) ω) ω := by
    intro t h ω
    by_cases h0 : h = 0
    · subst h0; simp [regMart, Ep, gcf]
    · simp [regMart, Ep, gcf, h0]
  have hEb : ∀ t h ω, 0 ≤ Ep t h ω ∧ Ep t h ω ≤ 1 := by
    intro t h ω
    by_cases h0 : h = 0
    · simp only [Ep, if_pos h0]
      exact RM_pmf_bound _ _ (fun y => (hgb _ _ _ _).1) (fun y => (hgb _ _ _ _).2)
    · simp only [Ep, if_neg h0]
      exact RM_pmf_bound _ _ (fun y => (hgb _ _ _ _).1) (fun y => (hgb _ _ _ _).2)
  have hgm : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x,
      Measurable[𝓕 (timeIdx H t 0)] (gcf t h x) := fun t ht h hh x =>
    gapClip_measurable M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun t ht h hh x

  have key : ∀ t ∈ Finset.Icc 1 T, ∀ h < H,
      Measurable[𝓕 (timeIdx H t h)] (Ep t h) ∧
      Measurable[𝓕 (timeIdx H t (h + 1))] (fun ω => gcf t (h + 1) (st t (h + 1) ω) ω) ∧
      (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
        ∫ ω, Y ω * (gcf t (h + 1) (st t (h + 1) ω) ω - Ep t h ω) ∂μ = 0) := by
    intro t ht h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨le_rfl, hH⟩
      have hI := run_init_facts M ϕ R ρ μ 𝓕 st rw θhat pol hrun hH t ht
        (fun x ω => gcf t 1 x ω) (fun x => hgm t ht 1 h1 x) (fun x ω => hgabs _ _ _ _)
      have hE : Ep t 0 = fun ω => ∑' y, (M.d1 y).toReal * gcf t 1 y ω := by
        funext ω; simp [Ep]
      rw [hE]
      exact ⟨hI.1, hI.2.1, hI.2.2⟩
    · have hIco : h ∈ Finset.Ico 1 H := Finset.mem_Ico.2 ⟨hpos, hh⟩
      have h1 : h + 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hI := run_trans_facts M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun t h ht hIco
        (fun x ω => gcf t (h + 1) x ω)
        (fun x => (hgm t ht (h + 1) h1 x).mono (𝓕.mono (RM_idx_zero_le H t h)) le_rfl)
        (fun x ω => hgabs _ _ _ _)
      have hE : Ep t h = fun ω =>
          ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * gcf t (h + 1) y ω := by
        funext ω; simp [Ep, (show h ≠ 0 by omega)]
      rw [hE]
      exact ⟨hI.1, hI.2.1, hI.2.2⟩

  let G : ℕ → MeasurableSpace Ω := fun n => 𝓕 (n + n / H)
  have hG : ∀ n, G n ≤ ‹MeasurableSpace Ω› := fun n => 𝓕.le _
  have hmono : Monotone G := fun a b hab =>
    𝓕.mono (Nat.add_le_add hab (Nat.div_le_div_right hab))
  let N := T * H
  let η : ℕ → Ω → ℝ := fun n ω => regMart M ϕ R H (fun j k => st j k ω)
    (fun j k y => pol j k y ω) (fun j k => θhat j k ω) (1 + n / H) (n % H)
  let b : ℕ → Ω → ℝ := fun _ _ => 1
  let m : ℕ → Ω → ℝ := fun n ω => Ep (1 + n / H) (n % H) ω - 1
  have hslot : ∀ n < N, 1 + n / H ∈ Finset.Icc 1 T ∧ n % H < H := by
    intro n hn
    refine ⟨Finset.mem_Icc.2 ⟨Nat.le_add_right 1 _, ?_⟩, Nat.mod_lt n hH⟩
    have : n / H < T := (Nat.div_lt_iff_lt_mul hH).2 hn
    omega
  have hidx1 : ∀ n, timeIdx H (1 + n / H) (n % H + 1) ≤ (n + 1) + (n + 1) / H := by
    intro n
    rw [RM_idx_succ, RM_idx]
    have := Nat.div_le_div_right (c := H) (Nat.le_add_right n 1)
    omega
  have hηeq : ∀ n, η n = fun ω => Ep (1 + n / H) (n % H) ω -
      gcf (1 + n / H) (n % H + 1) (st (1 + n / H) (n % H + 1) ω) ω := by
    intro n; funext ω; exact hreg _ _ _
  have hb : ∀ n < N, Measurable[G n] (b n) := fun n _ => measurable_const
  have hbB : ∀ n < N, ∀ ω, |b n ω| ≤ 2 := fun n _ ω => by norm_num [b]
  have hm : ∀ n < N, Measurable[G n] (m n) := by
    intro n hn
    obtain ⟨ht, hh⟩ := hslot n hn
    have := (key _ ht _ hh).1
    rw [RM_idx] at this
    exact this.sub_const 1
  have hmB : ∀ n < N, ∀ ω, |m n ω| ≤ 2 := by
    intro n _ ω
    have := hEb (1 + n / H) (n % H) ω
    simp only [m]
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hη : ∀ n < N, Measurable[G (n + 1)] (η n) := by
    intro n hn
    obtain ⟨ht, hh⟩ := hslot n hn
    obtain ⟨k1, k2, -⟩ := key _ ht _ hh
    rw [RM_idx] at k1
    rw [hηeq]
    exact (k1.mono (hmono (Nat.le_succ n)) le_rfl).sub (k2.mono (𝓕.mono (hidx1 n)) le_rfl)
  have hrange : ∀ n < N, ∀ᵐ ω ∂μ, m n ω ≤ η n ω ∧ η n ω ≤ m n ω + 2 := by
    intro n _
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [hηeq]
    have := hgb (1 + n / H) (n % H + 1) (st (1 + n / H) (n % H + 1) ω) ω
    simp only [m]
    constructor <;> linarith [this.1, this.2]
  have hmean : ∀ n < N, ∀ Y : Ω → ℝ, Measurable[G n] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * η n ω ∂μ = 0 := by
    intro n hn Y hY hYb
    obtain ⟨ht, hh⟩ := hslot n hn
    obtain ⟨-, -, k3⟩ := key _ ht _ hh
    rw [RM_idx] at k3
    have := k3 Y hY hYb
    rw [hηeq]
    have e : (fun ω => Y ω * (Ep (1 + n / H) (n % H) ω -
        gcf (1 + n / H) (n % H + 1) (st (1 + n / H) (n % H + 1) ω) ω)) =
        fun ω => -(Y ω * (gcf (1 + n / H) (n % H + 1) (st (1 + n / H) (n % H + 1) ω) ω -
          Ep (1 + n / H) (n % H) ω)) := by funext ω; ring
    simp only at e ⊢
    rw [e, integral_neg, this, neg_zero]

  set ℓ := Real.log (2 / δ) with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hTH : (0 : ℝ) < (T : ℝ) * H := by positivity
  set s := Real.sqrt (2 * T * H * ℓ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * T * H * ℓ := Real.sq_sqrt (by positivity)
  set lam := s / ((T : ℝ) * H) with hlamdef
  have hlam : 0 < lam := div_pos hs hTH
  have hst := supermart_tail μ G hG hmono N η b m 2 hb hbB hm hmB hη hrange hmean lam ℓ hlam
  have hconst : lam / 2 * ∑ n ∈ Finset.range N, (1 : ℝ) ^ 2 + ℓ / lam = s := by
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, N]
    push_cast
    rw [hlamdef]
    field_simp
    nlinarith [hs2]
  have hexp : Real.exp (-ℓ) = δ / 2 := by
    rw [Real.exp_neg, hℓdef, Real.exp_log (by positivity), inv_div]
  rw [← hexp]
  refine le_trans (measure_mono (fun ω hω => ?_)) hst
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H,
      regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
        (fun j k => θhat j k ω) t h = ∑ n ∈ Finset.range N, b n ω * η n ω := by
    rw [RM_Icc]
    simp only [b, one_mul, η, N]
    rw [RM_reindex H T hH (fun t h => regMart M ϕ R H (fun j k => st j k ω)
      (fun j k y => pol j k y ω) (fun j k => θhat j k ω) (1 + t) h)]
  have hb2 : ∑ n ∈ Finset.range N, b n ω ^ 2 = ∑ n ∈ Finset.range N, (1 : ℝ) ^ 2 := rfl
  rw [hb2, hconst, ← hsum]
  exact hω
