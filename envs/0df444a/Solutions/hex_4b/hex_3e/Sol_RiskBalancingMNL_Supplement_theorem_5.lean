-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:19:43.240479+00:00
-- url     : https://prove2.me/submissions/484e3e87-5c3f-47f8-ac1a-ce5b1e4581bd

import Mathlib
import Definitions.hex_2c.hex_9b.Def_RiskBalancingMNL_lambertW
import Definitions.hex_e8.hex_8b.Def_RiskBalancingMNL_Supplement_NLParams
import Definitions.hex_da.hex_74.Def_RiskBalancingMNL_Supplement_NLParams_mass

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

open NLParams

/-- **Theorem 5 (nested logit with common `b` and `τ`)**, Li & Webster, *Optimizing Risk-balancing
Return under Discrete Choice Models*, SSRN 3959428 (PDF of 2021-11-14), p.24. Suppose `bₖ = b` and
`τₖ = τ > 0` for every nest. Write `S = Σₖ (Σⱼ e^{aⱼₖ − bcⱼₖ})^τ`, `λ̄ = S/(1 + S)` and
`m̂(Q₀) = (1/(bτ))[log S + log(Q₀/(1 − Q₀))]`.
* (E) Equal markup holds: for `λ ∈ [0, 1)` every optimal markup vector is constant across all
  products and nests, with a positive value when `λ < λ̄`. The problem is equivalent to optimizing
  (30): an equal markup `t` is feasible iff `t ≥ 0`; `Q₀(t) = 1/(1 + Se^{−bτt})` and `m̂(Q₀(t)) = t`;
  `π = t(1 − Q₀)`, `g = t²(1 − Q₀)` and `L = t²(1 − Q₀)(1 − Q₀ − λ)`.
* (i) For `λ ∈ [0, λ̄)`, the first-order equation (left side `foc`) has exactly one root `x` in
  `(0, 1 − λ)`, and `L̃` is strictly increasing on `[1 − λ̄, x]` and strictly decreasing on
  `[x, 1 − λ)`. For `λ ∈ [λ̄, 1)`, `L̃` is strictly decreasing on `(0, 1 − λ)`.
* (ii) At `λ = 0` the markup `m*(0) = (1/(bτ))[1 + W(e^{−1}S)]` is optimal and maximizes the
  expected profit over all markup vectors. For `λ ∈ (0, λ̄)` the printed equation
  `m̂(Q₀) − 1/(bτQ₀) + m̂(Q₀)/(2[(1 − Q₀)/λ − 1]) = 0` has exactly one root `Q₀*(λ)` in
  `(0, 1 − λ)`, its left side is strictly increasing there, and the markup (31) `m̂(Q₀*(λ))` is
  optimal with no-purchase probability `Q₀*(λ)`. For `λ ∈ [λ̄, 1)`, `m = 0` is optimal.
  The optimal solution is unique for every `λ ∈ [0, 1)`.
* (iii) `Q₀*(λ)` and `m*(λ)` decrease in `λ` on `[0, 1)`, strictly on `[0, λ̄)`.

**Formalization Note** Products are `Σ k, Fin (M k)`, `K ≥ 1`, every nest nonempty. Optimality is
over all markup vectors under `π ≥ 0`. `lambertW` is the principal branch on `[0, ∞)`. The printed
middle expression of (30), `m²(1 − Q₀)² − λm²(1 − Q₀)²`, is a typo for `m²(1 − Q₀)² − λm²(1 − Q₀)`
and is not stated. For `λ < λ̄`, (i) is stated on the feasible range `Q₀ ≥ 1 − λ̄`, as the published
`RiskBalancingMNL.lemma_3`: on `[0, 1 − λ)` the printed claim is false there. For `λ ≥ λ̄` the
printed claim holds on `(0, 1 − λ)` (`L̃` is strictly decreasing, its peak at the left end) and is
stated there; `Q₀ = 0`, where `m̂` is undefined, is excluded. -/
theorem solution {K : ℕ} [NeZero K] {M : Fin K → ℕ} (P : NLParams K M) (b τ : ℝ)
    (hbk : ∀ k, P.b k = b) (hτk : ∀ k, P.τ k = τ) (hτ : 0 < τ) :
    -- (E) equal markup and the reduction (30)
    ((∀ lam : ℝ, 0 ≤ lam → lam < 1 → ∀ m, P.IsOptimal lam m → ∃ t : ℝ, m = constM t) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam < P.lamBar → ∀ m, P.IsOptimal lam m →
        ∃ t : ℝ, 0 < t ∧ m = constM t) ∧
      (∀ t : ℝ, P.Feasible (constM t) ↔ 0 ≤ t) ∧
      (∀ t : ℝ, P.noPurchase (constM t) = 1 / (1 + P.mass * Real.exp (-(b * τ * t)))) ∧
      (∀ t : ℝ, P.mHat b τ (P.noPurchase (constM t)) = t) ∧
      (∀ lam t : ℝ,
        P.profit (constM t) = t * (1 - P.noPurchase (constM t)) ∧
        P.spread (constM t) = t ^ 2 * (1 - P.noPurchase (constM t)) ∧
        P.objective lam (constM t) =
          t ^ 2 * (1 - P.noPurchase (constM t)) * (1 - P.noPurchase (constM t) - lam))) ∧
    -- (i) unimodality of L̃ (corrected range)
    (∀ lam : ℝ, 0 ≤ lam → lam < P.lamBar →
      (∃! x : ℝ, x ∈ Set.Ioo 0 (1 - lam) ∧ P.foc b τ lam x = 0) ∧
      ∀ x ∈ Set.Ioo 0 (1 - lam), P.foc b τ lam x = 0 →
        StrictMonoOn (P.LTilde b τ lam) (Set.Icc (1 - P.lamBar) x) ∧
        StrictAntiOn (P.LTilde b τ lam) (Set.Ico x (1 - lam))) ∧
    -- (i) for λ ∈ [λ̄, 1): L̃ is strictly decreasing on (0, 1 − λ) (unimodal, peak at the left end)
    (∀ lam : ℝ, P.lamBar ≤ lam → lam < 1 →
      StrictAntiOn (P.LTilde b τ lam) (Set.Ioo 0 (1 - lam))) ∧
    -- (ii) λ = 0: the Lambert W markup
    (P.IsOptimal 0
        (constM ((1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) / (b * τ))) ∧
      ∀ m' : (Σ k, Fin (M k)) → ℝ, P.profit m' ≤
        P.profit (constM ((1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) / (b * τ)))) ∧
    -- (ii) λ ∈ (0, λ̄): the root of the printed equation and the markup (31)
    (∀ lam : ℝ, 0 < lam → lam < P.lamBar →
      (∃! x : ℝ, x ∈ Set.Ioo 0 (1 - lam) ∧
        P.mHat b τ x - 1 / (b * τ * x) + P.mHat b τ x / (2 * ((1 - x) / lam - 1)) = 0) ∧
      StrictMonoOn (fun x => P.mHat b τ x - 1 / (b * τ * x) +
        P.mHat b τ x / (2 * ((1 - x) / lam - 1))) (Set.Ioo 0 (1 - lam)) ∧
      ∀ x ∈ Set.Ioo 0 (1 - lam),
        P.mHat b τ x - 1 / (b * τ * x) + P.mHat b τ x / (2 * ((1 - x) / lam - 1)) = 0 →
        P.IsOptimal lam (constM (P.mHat b τ x)) ∧ P.noPurchase (constM (P.mHat b τ x)) = x) ∧
    -- (ii) λ ∈ [λ̄, 1): sell at cost
    (∀ lam : ℝ, P.lamBar ≤ lam → lam < 1 → P.IsOptimal lam (constM 0)) ∧
    -- uniqueness of the optimal solution
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 → ∀ m m' : (Σ k, Fin (M k)) → ℝ,
      P.IsOptimal lam m → P.IsOptimal lam m' → m = m') ∧
    -- (iii) Q₀*(λ) and m*(λ) decrease in λ, strictly below λ̄
    (∀ lam lam' t t' : ℝ, 0 ≤ lam → lam < lam' → lam' < 1 →
      P.IsOptimal lam (constM t) → P.IsOptimal lam' (constM t') →
      t' ≤ t ∧ P.noPurchase (constM t') ≤ P.noPurchase (constM t)) ∧
    (∀ lam lam' t t' : ℝ, 0 ≤ lam → lam < lam' → lam' < P.lamBar →
      P.IsOptimal lam (constM t) → P.IsOptimal lam' (constM t') →
      t' < t ∧ P.noPurchase (constM t') < P.noPurchase (constM t)) := by
        have hb : 0 < b := hbk (0 : Fin K) ▸ P.hb 0
        have hbτ : 0 < b * τ := mul_pos hb hτ
        -- Gibbs inequality
        have gibbs : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (w z : ι → ℝ), (∀ i, 0 < w i) →
            (∀ i, 0 < z i) →
            (∑ i, w i * (Real.log (z i) - Real.log (w i)) ≤
                (∑ i, w i) * (Real.log (∑ i, z i) - Real.log (∑ i, w i))) ∧
            (∑ i, w i * (Real.log (z i) - Real.log (w i)) =
                (∑ i, w i) * (Real.log (∑ i, z i) - Real.log (∑ i, w i)) →
              ∀ i, z i * (∑ i, w i) = w i * ∑ i, z i) := by
          intro ι _ _ w z hw hz
          have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
          have hZ : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
          set W := ∑ i, w i with hWdef
          set Z := ∑ i, z i with hZdef
          have hy : ∀ i, 0 < z i * W / (w i * Z) := fun i => by have := hw i; have := hz i; positivity
          have hlogy : ∀ i, Real.log (z i * W / (w i * Z)) =
              Real.log (z i) - Real.log (w i) + (Real.log W - Real.log Z) := fun i => by
            have := hw i; have := hz i
            rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]; ring
          have hsum1 : ∑ i, w i * (z i * W / (w i * Z) - 1) = 0 := by
            have : ∀ i, w i * (z i * W / (w i * Z) - 1) = z i * (W / Z) - w i := fun i => by
              have := hw i; field_simp
            rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← hZdef, ← hWdef]; field_simp; ring
          have hsum2 : ∑ i, w i * Real.log (z i * W / (w i * Z)) =
              ∑ i, w i * (Real.log (z i) - Real.log (w i)) + W * (Real.log W - Real.log Z) := by
            simp_rw [hlogy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          have hterm : ∀ i, 0 ≤ w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) :=
            fun i => mul_nonneg (hw i).le (by linarith [Real.log_le_sub_one_of_pos (hy i)])
          have hsum3 : ∑ i, w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) =
              - (∑ i, w i * (Real.log (z i) - Real.log (w i)) + W * (Real.log W - Real.log Z)) := by
            have e : ∀ i, w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) =
                w i * (z i * W / (w i * Z) - 1) - w i * Real.log (z i * W / (w i * Z)) := fun i => by ring
            rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, hsum1, hsum2]; ring
          have hnn : 0 ≤ ∑ i, w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) :=
            Finset.sum_nonneg (fun i _ => hterm i)
          refine ⟨by nlinarith, fun heq => ?_⟩
          have h0 : ∑ i, w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) = 0 := by
            rw [hsum3]; linarith
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)] at h0
          intro i
          have hi := h0 i (Finset.mem_univ _)
          have hyi : z i * W / (w i * Z) = 1 := by
            by_contra hne
            have := Real.log_lt_sub_one_of_pos (hy i) hne
            have : 0 < w i * ((z i * W / (w i * Z) - 1) - Real.log (z i * W / (w i * Z))) :=
              mul_pos (hw i) (by linarith)
            linarith
          have := hw i
          field_simp at hyi
          linarith
        have hNe : ∀ k, Nonempty (Fin (M k)) := fun k => ⟨⟨0, P.hM k⟩⟩
        have hAeq : ∀ m k i, P.attraction m k i =
            Real.exp (P.a k i - b * P.c k i) * Real.exp (-(b * m ⟨k, i⟩)) := by
          intro m k i
          unfold attraction; rw [hbk, ← Real.exp_add]; ring_nf
        have hApos : ∀ m k i, 0 < P.attraction m k i := fun _ _ _ => Real.exp_pos _
        have hVpos : ∀ m k, 0 < ∑ i, P.attraction m k i := fun m k => by
          have := hNe k; exact Finset.sum_pos (fun i _ => hApos m k i) Finset.univ_nonempty
        have hEpos : ∀ k, 0 < ∑ i, Real.exp (P.a k i - b * P.c k i) := fun k => by
          have := hNe k; exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
        have hTpos : ∀ m, 0 < ∑ k, Real.exp (τ * P.inclusive m k) := fun m =>
          Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
        have hns : ∀ m k, P.nestShare m k =
            Real.exp (τ * P.inclusive m k) / (1 + ∑ k', Real.exp (τ * P.inclusive m k')) := by
          intro m k; unfold nestShare; simp only [hτk]
        have hQ0 : ∀ m, P.noPurchase m = 1 / (1 + ∑ k, Real.exp (τ * P.inclusive m k)) := by
          intro m; unfold noPurchase; simp only [hns]; rw [← Finset.sum_div]
          have := hTpos m
          field_simp; ring
        have hns_pos : ∀ m k, 0 < P.nestShare m k := fun m k => by
          rw [hns]; have := hTpos m; positivity
        have hsharepos : ∀ m x, 0 < P.share m x := fun m x => by
          unfold share condShare; have := hApos m x.1 x.2; have := hVpos m x.1
          have := hns_pos m x.1; positivity
        have hsumshare : ∀ m, ∑ x, P.share m x = 1 - P.noPurchase m := by
          intro m; unfold share noPurchase; rw [Fintype.sum_sigma]; simp only [sub_sub_cancel]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.sum_mul]; unfold condShare; rw [← Finset.sum_div, div_self (hVpos m k).ne']
          ring
        have hQ0pos : ∀ m, 0 < P.noPurchase m := fun m => by rw [hQ0]; have := hTpos m; positivity
        have hQ0lt : ∀ m, P.noPurchase m < 1 := fun m => by
          rw [hQ0]; have := hTpos m; rw [div_lt_one (by linarith)]; linarith
        have hS : 0 < P.mass := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
        have hmass : P.mass = ∑ k, Real.exp (τ * Real.log (∑ i, Real.exp (P.a k i - b * P.c k i))) := by
          unfold mass; simp only [hτk, hbk]
        -- constant markups
        have hinc : ∀ t k, P.inclusive (constM t) k =
            Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) - b * t := by
          intro t k; unfold inclusive
          have : ∑ i, P.attraction (constM t) k i =
              (∑ i, Real.exp (P.a k i - b * P.c k i)) * Real.exp (-(b * t)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by rw [hAeq]; rfl)
          rw [this, Real.log_mul (hEpos k).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        have hTc : ∀ t, ∑ k, Real.exp (τ * P.inclusive (constM t) k) =
            P.mass * Real.exp (-(b * τ * t)) := by
          intro t; rw [hmass, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hinc, ← Real.exp_add]; congr 1; ring
        have hQ0c : ∀ t, P.noPurchase (constM t) = 1 / (1 + P.mass * Real.exp (-(b * τ * t))) := by
          intro t; rw [hQ0, hTc]
        have hprofc : ∀ t, P.profit (constM t) = t * (1 - P.noPurchase (constM t)) := by
          intro t; unfold profit; rw [← hsumshare, Finset.mul_sum]; rfl
        have hspreadc : ∀ t, P.spread (constM t) = t ^ 2 * (1 - P.noPurchase (constM t)) := by
          intro t; unfold spread; rw [← hsumshare, Finset.mul_sum]; rfl
        have hobjc : ∀ lam t, P.objective lam (constM t) =
            t ^ 2 * (1 - P.noPurchase (constM t)) * (1 - P.noPurchase (constM t) - lam) := by
          intro lam t; unfold objective; rw [hprofc, hspreadc]; ring
        have hmHatc : ∀ t, P.mHat b τ (P.noPurchase (constM t)) = t := by
          intro t; unfold mHat; rw [hQ0c]
          have hX : 0 < P.mass * Real.exp (-(b * τ * t)) := by positivity
          have : 1 / (1 + P.mass * Real.exp (-(b * τ * t))) / (1 - 1 / (1 + P.mass * Real.exp (-(b * τ * t))))
              = 1 / (P.mass * Real.exp (-(b * τ * t))) := by field_simp; ring
          rw [this, one_div, Real.log_inv, Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
          field_simp; ring
        have hQ0hat : ∀ u, 0 < u → u < 1 → P.noPurchase (constM (P.mHat b τ u)) = u := by
          intro u hu0 hu1
          rw [hQ0c]; unfold mHat
          have e : -(b * τ * ((Real.log P.mass + Real.log (u / (1 - u))) / (b * τ))) =
              Real.log (1 / P.mass) + Real.log ((1 - u) / u) := by
            rw [Real.log_div (by norm_num) hS.ne', Real.log_div (by linarith) hu0.ne',
              Real.log_div hu0.ne' (by linarith), Real.log_one]
            field_simp; ring
          rw [e, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by apply div_pos <;> linarith)]
          field_simp; ring
        have hlogA : ∀ m k i, Real.log (Real.exp (P.a k i - b * P.c k i)) -
            Real.log (P.attraction m k i) = b * m ⟨k, i⟩ := by
          intro m k i; unfold attraction; rw [hbk, Real.log_exp, Real.log_exp]; ring
        have hprof : ∀ m, P.profit m = ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
            ∑ i, P.attraction m k i * (Real.log (Real.exp (P.a k i - b * P.c k i)) -
              Real.log (P.attraction m k i)) := by
          intro m; unfold profit share condShare; rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [hlogA]
          have := hVpos m k
          field_simp
        have hmHatQ : ∀ m, (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) =
            (∑ k, Real.exp (τ * P.inclusive m k)) * (Real.log P.mass -
              Real.log (∑ k, Real.exp (τ * P.inclusive m k))) /
              (b * τ * (1 + ∑ k, Real.exp (τ * P.inclusive m k))) := by
          intro m; clear gibbs; unfold mHat; rw [hQ0]
          have hT := hTpos m
          set T := ∑ k, Real.exp (τ * P.inclusive m k)
          have hT0 : T ≠ 0 := hT.ne'
          have : 1 / (1 + T) / (1 - 1 / (1 + T)) = 1 / T := by field_simp; simp [hT0]
          rw [this, Real.log_div one_ne_zero hT0, Real.log_one]
          field_simp; ring
        have hbound : ∀ m, P.profit m ≤ (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) ∧
            (P.profit m = (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) →
              ∃ t, m = constM t) := by
          intro m
          have hT := hTpos m
          set T := ∑ k, Real.exp (τ * P.inclusive m k) with hTdef
          -- inner Gibbs
          have hin := fun k => @gibbs (Fin (M k)) _ (hNe k) (fun i => P.attraction m k i)
            (fun i => Real.exp (P.a k i - b * P.c k i)) (fun i => hApos m k i) (fun i => Real.exp_pos _)
          have hc : ∀ k, 0 < P.nestShare m k / (b * ∑ i, P.attraction m k i) := fun k => by
            have := hns_pos m k; have := hVpos m k; positivity
          have hX12 : P.profit m ≤ ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
              ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i))) := by
            rw [hprof]
            exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hin k).1 (hc k).le)
          have hX2 : ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
              ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i))) =
              (∑ k, Real.exp (τ * P.inclusive m k) * (Real.log (Real.exp (τ * Real.log
                (∑ i, Real.exp (P.a k i - b * P.c k i)))) - Real.log (Real.exp (τ * P.inclusive m k))))
                / (b * τ * (1 + T)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            have hinc_m : P.inclusive m k = Real.log (∑ i, P.attraction m k i) := rfl
            rw [hns, Real.log_exp, Real.log_exp, ← hTdef, hinc_m]
            have := hVpos m k
            field_simp
          have hout := gibbs (fun k => Real.exp (τ * P.inclusive m k))
            (fun k => Real.exp (τ * Real.log (∑ i, Real.exp (P.a k i - b * P.c k i))))
            (fun k => Real.exp_pos _) (fun k => Real.exp_pos _)
          rw [← hmass, ← hTdef] at hout
          have hden : 0 < b * τ * (1 + T) := mul_pos hbτ (by linarith)
          have hX3 : (∑ k, Real.exp (τ * P.inclusive m k) * (Real.log (Real.exp (τ * Real.log
                (∑ i, Real.exp (P.a k i - b * P.c k i)))) - Real.log (Real.exp (τ * P.inclusive m k))))
                / (b * τ * (1 + T)) ≤ (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) := by
            rw [hmHatQ]; exact div_le_div_of_nonneg_right hout.1 hden.le
          refine ⟨hX12.trans (hX2.trans_le hX3), fun heq => ?_⟩
          -- equality case
          have e3 : (∑ k, Real.exp (τ * P.inclusive m k) * (Real.log (Real.exp (τ * Real.log
                (∑ i, Real.exp (P.a k i - b * P.c k i)))) - Real.log (Real.exp (τ * P.inclusive m k))))
                = T * (Real.log P.mass - Real.log T) := by
            have h1 := hX12.trans (le_of_eq hX2)
            rw [heq, hmHatQ, ← hTdef] at h1
            have h2 := (div_le_div_iff_of_pos_right hden).1 h1
            linarith [hout.1]
          have hYW := hout.2 e3
          have e1 : ∀ k, ∑ i, P.attraction m k i * (Real.log (Real.exp (P.a k i - b * P.c k i)) -
              Real.log (P.attraction m k i)) = (∑ i, P.attraction m k i) *
                (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) - Real.log (∑ i, P.attraction m k i)) := by
            have hle : ∀ k ∈ Finset.univ, 0 ≤ P.nestShare m k / (b * ∑ i, P.attraction m k i) *
                ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i)) - ∑ i, P.attraction m k i * (Real.log (Real.exp
                  (P.a k i - b * P.c k i)) - Real.log (P.attraction m k i))) := fun k _ =>
              mul_nonneg (hc k).le (by linarith [(hin k).1])
            have hsum0 : ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
                ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i)) - ∑ i, P.attraction m k i * (Real.log (Real.exp
                  (P.a k i - b * P.c k i)) - Real.log (P.attraction m k i))) = 0 := by
              have h1 := hX2.trans_le hX3
              rw [← heq] at h1
              have h2 : ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
                ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i)) - ∑ i, P.attraction m k i * (Real.log (Real.exp
                  (P.a k i - b * P.c k i)) - Real.log (P.attraction m k i))) =
                ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
                ((∑ i, P.attraction m k i) * (Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) -
                Real.log (∑ i, P.attraction m k i))) - ∑ k, P.nestShare m k / (b * ∑ i, P.attraction m k i) *
                ∑ i, P.attraction m k i * (Real.log (Real.exp
                  (P.a k i - b * P.c k i)) - Real.log (P.attraction m k i)) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
              rw [h2, ← hprof]
              linarith
            intro k
            have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 hsum0 k (Finset.mem_univ _)
            rcases mul_eq_zero.1 this with h | h
            · exact absurd h (hc k).ne'
            · linarith
          refine ⟨(Real.log P.mass - Real.log T) / (b * τ), funext fun x => ?_⟩
          obtain ⟨k, i⟩ := x
          have hZV := (hin k).2 (e1 k) i
          try simp only at hZV
          have hYWk := hYW k
          try simp only at hYWk
          rw [hAeq] at hZV
          have hE := hEpos k
          have hV := hVpos m k
          -- from hZV: V = exp(-b m) E
          have h1 : Real.log (∑ i, P.attraction m k i) =
              -(b * m ⟨k, i⟩) + Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) := by
            have : ∑ i, P.attraction m k i =
                Real.exp (-(b * m ⟨k, i⟩)) * ∑ i, Real.exp (P.a k i - b * P.c k i) := by
              have hz := Real.exp_pos (P.a k i - b * P.c k i)
              exact mul_left_cancel₀ hz.ne' (hZV.trans (mul_assoc _ _ _))
            rw [this, Real.log_mul (Real.exp_pos _).ne' hE.ne', Real.log_exp]
          have h2 : τ * Real.log (∑ i, Real.exp (P.a k i - b * P.c k i)) + Real.log T =
              τ * P.inclusive m k + Real.log P.mass := by
            have := congrArg Real.log hYWk
            rw [Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_mul (Real.exp_pos _).ne' hS.ne',
              Real.log_exp, Real.log_exp] at this
            exact this
          unfold inclusive at h2
          rw [h1] at h2
          show m ⟨k, i⟩ = (Real.log P.mass - Real.log T) / (b * τ)
          field_simp
          linarith
        have focA : ∀ (S k lam : ℝ) (hS : 0 < S) (hk : 0 < k) (hl0 : 0 ≤ lam) (hl : lam < S / (1 + S)),
            StrictMonoOn (fun u : ℝ => (Real.log S + Real.log (u / (1 - u))) / k - 1 / (k * u) +
            lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam)))
            (Set.Ioo 0 (1 - lam)) := by
          intro S k lam hS hk hl0 hl
          clear * - hS hk hl0 hl
          have hl' : 0 < S - lam * (1 + S) := by
            have := (lt_div_iff₀ (show (0:ℝ) < 1 + S by linarith only [hS])).mp hl; linarith only [this]
          have hd : ∀ u ∈ Set.Ioo 0 (1 - lam), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u : ℝ => (Real.log S + Real.log (u / (1 - u))) / k - 1 / (k * u) +
              lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam))) d u := by
            intro u hu
            obtain ⟨hu0, hu1⟩ := hu
            have h1u : 0 < 1 - u := by linarith only [hu1, hl0]
            have hDp : 0 < 1 - u - lam := by linarith only [hu1]
            have hq0 : HasDerivAt (fun u : ℝ => u / (1 - u)) ((1 * (1 - u) - u * (0 - 1)) / (1 - u) ^ 2) u :=
              (hasDerivAt_id u).div ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) h1u.ne'
            have hg := ((hq0.log (div_ne_zero hu0.ne' h1u.ne')).const_add (Real.log S)).div_const k
            have h2 : HasDerivAt (fun u : ℝ => 1 / (k * u)) ((0 * (k * u) - 1 * (k * 1)) / (k * u) ^ 2) u :=
              (hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id u).const_mul k) (by positivity)
            have h3 : HasDerivAt (fun u : ℝ => 2 * (1 - u - lam)) (2 * ((0 - 1) - 0)) u :=
              (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).sub (hasDerivAt_const u lam)).const_mul 2
            have hfull := (hg.sub h2).add ((hg.const_mul lam).div h3 (by positivity))
            set D := 1 - u - lam with hDdef
            set g := Real.log S + Real.log (u / (1 - u)) with hgdef
            -- log bound: S*u - (1-u) ≤ g * (S*u)
            have hlog : S * u - (1 - u) ≤ g * (S * u) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (1 - u) / (S * u) by positivity)
              rw [Real.log_div h1u.ne' (by positivity), Real.log_mul hS.ne' hu0.ne'] at h
              rw [hgdef, Real.log_div hu0.ne' h1u.ne']
              have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ S * u by positivity)
              rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
              linarith only [h']
            have hQ0 : 0 ≤ lam * (D + g * (u * (1 - u))) + D ^ 2 := by
              have hSQ : S * (lam * (D + g * (u * (1 - u))) + D ^ 2) = lam * (1 - u) * (g * (S * u) - (S * u - (1 - u))) + (1 - u) ^ 2 * (S - lam * (1 + S)) := by
                rw [hDdef]; ring
              have : 0 ≤ S * (lam * (D + g * (u * (1 - u))) + D ^ 2) := by
                rw [hSQ]
                exact add_nonneg (mul_nonneg (mul_nonneg hl0 h1u.le) (sub_nonneg.mpr hlog))
                  (mul_nonneg (sq_nonneg _) hl'.le)
              exact nonneg_of_mul_nonneg_right this hS
            refine ⟨(D ^ 2 * (2 - u) + u * (lam * (D + g * (u * (1 - u))) + D ^ 2)) / (2 * k * u ^ 2 * (1 - u) * D ^ 2), ?_, hfull.congr_deriv ?_⟩
            · apply div_pos _ (by positivity)
              exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hDp 2) (by linarith only [h1u, hu0]))
                (mul_nonneg hu0.le hQ0)
            · field_simp; ring
          apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          · exact fun u hu => (hd u hu).choose_spec.2.continuousAt.continuousWithinAt
          · intro u hu
            rw [interior_Ioo] at hu
            rw [(hd u hu).choose_spec.2.deriv]
            exact (hd u hu).choose_spec.1
        have focB : ∀ (S k lam : ℝ) (hS : 0 < S) (hk : 0 < k) (hl0 : 0 ≤ lam) (hl : lam < S / (1 + S)),
            ∃ x ∈ Set.Ioo (1 / (1 + S)) (1 - lam),
            (Real.log S + Real.log (x / (1 - x))) / k - 1 / (k * x) +
            lam * ((Real.log S + Real.log (x / (1 - x))) / k) / (2 * (1 - x - lam)) = 0 := by
          intro S k lam hS hk hl0 hl
          clear * - hS hk hl0 hl
          have h1S : 0 < 1 + S := by linarith only [hS]
          have hl' : lam * (1 + S) < S := by
            have := (lt_div_iff₀ h1S).mp hl; linarith only [this]
          set f := fun u : ℝ => (Real.log S + Real.log (u / (1 - u))) / k - 1 / (k * u) +
              lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam)) with hf
          set G := fun u : ℝ => Real.log S + Real.log (u / (1 - u)) with hG
          have hcont : ∀ u ∈ Set.Ioo 0 (1 - lam), ContinuousAt f u := by
            intro u hu
            obtain ⟨hu0, hu1⟩ := hu
            have h1u : (1 - u) ≠ 0 := by linarith only [hu1, hl0]
            have hD : 2 * (1 - u - lam) ≠ 0 := by linarith only [hu1]
            have hq : ContinuousAt (fun u : ℝ => u / (1 - u)) u :=
              continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1u
            have hg : ContinuousAt (fun u : ℝ => (Real.log S + Real.log (u / (1 - u))) / k) u :=
              (continuousAt_const.add (hq.log (div_ne_zero hu0.ne' h1u))).div_const k
            exact (hg.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hk hu0).ne')).add
              ((continuousAt_const.mul hg).div (continuousAt_const.mul
                ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)) hD)
          set a := 1 / (1 + S) with ha
          have ha0 : 0 < a := by positivity
          have haS : a * (1 + S) = 1 := div_mul_cancel₀ _ h1S.ne'
          have ha1 : a < 1 - lam := by
            have : a * (1 + S) < (1 - lam) * (1 + S) := by linarith only [haS, hl']
            exact lt_of_mul_lt_mul_right this h1S.le
          have hpos : ∀ u, a < u → u < 1 → 0 < G u := by
            intro u hau hu1
            have h1u : 0 < 1 - u := by linarith only [hu1]
            have hu0 : 0 < u := by linarith only [hau, ha0]
            have : 1 < u * (1 + S) := by
              have := mul_lt_mul_of_pos_right hau h1S; linarith only [this, haS]
            show 0 < Real.log S + Real.log (u / (1 - u))
            rw [← Real.log_mul hS.ne' (div_ne_zero hu0.ne' h1u.ne'), ← mul_div_assoc]
            exact Real.log_pos ((one_lt_div h1u).mpr (by linarith only [this]))
          have hfa : f a < 0 := by
            have h1a : 0 < 1 - a := by linarith only [ha1, hl0]
            have e : Real.log S + Real.log (a / (1 - a)) = 0 := by
              rw [← Real.log_mul hS.ne' (div_ne_zero ha0.ne' h1a.ne'), ← mul_div_assoc,
                (div_eq_one_iff_eq h1a.ne').mpr (by linarith only [haS]), Real.log_one]
            have : f a = 0 / k - 1 / (k * a) + lam * (0 / k) / (2 * (1 - a - lam)) := by
              rw [hf]; dsimp only; rw [e]
            rw [this, zero_div, mul_zero, zero_div, add_zero, zero_sub]
            exact neg_neg_of_pos (by positivity)
          have hsuf : ∀ u, a < u → u < 1 - lam → 1 + S < G u + lam * G u / (2 * (1 - u - lam)) → 0 < f u := by
            intro u hau hu1 hlt
            have hu0 : 0 < u := by linarith only [hau, ha0]
            have e : f u = (G u + lam * G u / (2 * (1 - u - lam))) / k - (1 / u) / k := by
              rw [hf, hG]; dsimp only; ring
            have h1 : 1 / u < 1 + S := (one_div_lt hu0 h1S).mpr hau
            have h2 := div_lt_div_of_pos_right h1 hk
            have h3 := div_lt_div_of_pos_right hlt hk
            rw [e]; linarith only [h2, h3]
          have hex : ∃ u1, a < u1 ∧ u1 < 1 - lam ∧ 0 < f u1 := by
            rcases hl0.lt_or_eq with hlp | hle
            · set u0 := (a + (1 - lam)) / 2 with hu0
              have hau0 : a < u0 := by linarith only [ha1, hu0]
              have hu01 : u0 < 1 - lam := by linarith only [ha1, hu0]
              have hh0p : 0 < G u0 := hpos u0 hau0 (by linarith only [hu01, hl0])
              set D := min ((1 - lam - u0) / 2) (lam * G u0 / (2 * (1 + S))) with hDdef
              have hDp : 0 < D := lt_min (by linarith only [hu01]) (div_pos (mul_pos hlp hh0p) (by linarith only [hS]))
              have hD1 : D ≤ (1 - lam - u0) / 2 := min_le_left _ _
              have hD2 : D ≤ lam * G u0 / (2 * (1 + S)) := min_le_right _ _
              refine ⟨1 - lam - D, by linarith only [hD1, hau0, hu01], by linarith only [hDp], hsuf _ (by linarith only [hD1, hau0, hu01]) (by linarith only [hDp]) ?_⟩
              have hu1 : 0 < 1 - (1 - lam - D) := by linarith only [hDp, hlp]
              have hu0p : 0 < u0 := by linarith only [hau0, ha0]
              clear_value u0 D
              have hgu : G u0 ≤ G (1 - lam - D) := by
                show Real.log S + Real.log (u0 / (1 - u0)) ≤ Real.log S + Real.log ((1 - lam - D) / (1 - (1 - lam - D)))
                have hdd : u0 / (1 - u0) ≤ (1 - lam - D) / (1 - (1 - lam - D)) :=
                  div_le_div₀ (show (0:ℝ) ≤ 1 - lam - D by linarith only [hD1, hu0p, hu01])
                    (show u0 ≤ 1 - lam - D by linarith only [hD1, hu01]) hu1
                    (show 1 - (1 - lam - D) ≤ 1 - u0 by linarith only [hD1, hu01])
                have := Real.log_le_log (div_pos hu0p (by linarith only [hu01, hl0])) hdd
                linarith only [this]
              rw [show 1 - (1 - lam - D) - lam = D by ring]
              have hb1 : 1 + S ≤ lam * G u0 / (2 * D) := by
                rw [le_div_iff₀ (by linarith only [hDp])]
                have := (le_div_iff₀ (by linarith only [hS] : (0:ℝ) < 2 * (1 + S))).mp hD2
                linarith only [this]
              have hb2 : lam * G u0 / (2 * D) ≤ lam * G (1 - lam - D) / (2 * D) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgu hl0) (by linarith only [hDp])
              linarith only [hb1, hb2, hgu, hh0p]
            · subst hle
              set y := Real.exp (2 + S) / S with hy
              have hy0 : 0 < y := by positivity
              have hyS : y * S = Real.exp (2 + S) := div_mul_cancel₀ _ hS.ne'
              have hE : 1 < Real.exp (2 + S) := Real.one_lt_exp_iff.mpr (by linarith only [hS])
              have h1y : 0 < 1 + y := by linarith only [hy0]
              have hu1 : y / (1 + y) < 1 := (div_lt_one h1y).mpr (by linarith only)
              have hau : a < y / (1 + y) := by
                rw [ha, div_lt_div_iff₀ h1S h1y]; linarith only [hyS, hE]
              refine ⟨y / (1 + y), hau, by linarith only [hu1], hsuf _ hau (by linarith only [hu1]) ?_⟩
              have e1 : y / (1 + y) / (1 - y / (1 + y)) = y := by field_simp; ring
              show 1 + S < Real.log S + Real.log (y / (1 + y) / (1 - y / (1 + y))) + 0 * _ / _
              rw [e1, zero_mul, zero_div, add_zero, hy, Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
              linarith only
          obtain ⟨u1, hau1, hu11, hfu1⟩ := hex
          have hcon : ContinuousOn f (Set.Icc a u1) := fun u hu =>
            (hcont u ⟨by linarith only [hu.1, ha0], by linarith only [hu.2, hu11]⟩).continuousWithinAt
          obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hau1.le hcon ⟨hfa, hfu1⟩
          exact ⟨x, ⟨hx.1, by linarith only [hx.2, hu11]⟩, hfx⟩
        have LTC : ∀ (S k lam : ℝ) (hS : 0 < S) (hk : 0 < k) (hl0 : 0 ≤ lam) (hl : lam < S / (1 + S)) (hA : StrictMonoOn (fun u : ℝ => (Real.log S + Real.log (u / (1 - u))) / k - 1 / (k * u) +
            lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam)))
            (Set.Ioo 0 (1 - lam))) (x : ℝ) (hx : x ∈ Set.Ioo 0 (1 - lam)) (hfoc : (Real.log S + Real.log (x / (1 - x))) / k - 1 / (k * x) +
            lam * ((Real.log S + Real.log (x / (1 - x))) / k) / (2 * (1 - x - lam)) = 0),
            StrictMonoOn (fun u : ℝ => ((Real.log S + Real.log (u / (1 - u))) / k) ^ 2 * (1 - u) * (1 - u - lam))
              (Set.Icc (1 - S / (1 + S)) x) ∧
          StrictAntiOn (fun u : ℝ => ((Real.log S + Real.log (u / (1 - u))) / k) ^ 2 * (1 - u) * (1 - u - lam))
              (Set.Ico x (1 - lam)) := by
          intro S k lam hS hk hl0 hl hA x hx hfoc
          clear * - hS hk hl0 hl hA hx hfoc
          obtain ⟨hx0, hx1⟩ := hx
          have h1S : 0 < 1 + S := add_pos one_pos hS
          have hend : 1 - S / (1 + S) = 1 / (1 + S) := by
            rw [eq_div_iff h1S.ne', sub_mul, div_mul_cancel₀ _ h1S.ne']; ring
          rw [hend]
          have hlS : lam * (1 + S) < S := (lt_div_iff₀ h1S).mp hl
          have hlb : 1 / (1 + S) < 1 - lam := by
            rw [div_lt_iff₀ h1S]; linarith only [hlS]
          have hlb0 : 0 < 1 / (1 + S) := one_div_pos.mpr h1S
          have hpos : ∀ v, 1 / (1 + S) < v → v < 1 → 0 < Real.log S + Real.log (v / (1 - v)) := by
            intro v hv0 hv1
            have hv0' := (div_lt_iff₀ h1S).mp hv0
            have hvp : 0 < v := lt_trans hlb0 hv0
            have h1v : 0 < 1 - v := sub_pos.mpr hv1
            rw [← Real.log_mul hS.ne' (div_pos hvp h1v).ne']
            apply Real.log_pos
            rw [mul_div_assoc', one_lt_div h1v]
            linarith only [hv0']
          have hxS : 1 / (1 + S) < x := by
            by_contra hle
            have hle' : x * (1 + S) ≤ 1 := (le_div_iff₀ h1S).mp (not_lt.mp hle)
            have h1x : 0 < 1 - x := by linarith only [hx1, hl0]
            have hv : Real.log S + Real.log (x / (1 - x)) ≤ 0 := by
              rw [← Real.log_mul hS.ne' (div_pos hx0 h1x).ne']
              apply Real.log_nonpos (mul_pos hS (div_pos hx0 h1x)).le
              rw [mul_div_assoc', div_le_one h1x]
              linarith only [hle']
            have hD : 0 < 2 * (1 - x - lam) := by linarith only [hx1]
            have t1 : (Real.log S + Real.log (x / (1 - x))) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv hk.le
            have t2 : lam * ((Real.log S + Real.log (x / (1 - x))) / k) / (2 * (1 - x - lam)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl0 t1) hD.le
            have t3 : 0 < 1 / (k * x) := one_div_pos.mpr (mul_pos hk hx0)
            exact absurd hfoc (ne_of_lt (add_neg_of_neg_of_nonpos (sub_neg.mpr (lt_of_le_of_lt t1 t3)) t2))
          have hder : ∀ u ∈ Set.Ioo 0 (1 - lam), HasDerivAt
              (fun u : ℝ => ((Real.log S + Real.log (u / (1 - u))) / k) ^ 2 * (1 - u) * (1 - u - lam))
              (-2 * ((Real.log S + Real.log (u / (1 - u))) / k) * (1 - u - lam) *
                ((Real.log S + Real.log (u / (1 - u))) / k - 1 / (k * u) +
                  lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam)))) u := by
            intro u ⟨hu0, hu1⟩
            have hu1' : 0 < 1 - u := by linarith only [hu1, hl0]
            have hD : 0 < 1 - u - lam := by linarith only [hu1]
            have hd1 : HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - u) ^ 2) u := by
              refine ((hasDerivAt_id' u).fun_div ((hasDerivAt_id' u).const_sub (1:ℝ))
                hu1'.ne').congr_deriv ?_
              congr 1; ring
            have hd4 := (((((hd1.log (div_pos hu0 hu1').ne').const_add (Real.log S)).div_const k).fun_pow
              2).fun_mul ((hasDerivAt_id' u).const_sub (1:ℝ))).fun_mul
              (((hasDerivAt_id' u).const_sub (1:ℝ)).sub_const lam)
            refine hd4.congr_deriv ?_
            have e1 : 1 / (1 - u) ^ 2 / (u / (1 - u)) / k * (1 - u) = 1 / (k * u) := by
              have := hu0.ne'; have := hu1'.ne'; have := hk.ne'
              field_simp
            have e2 : lam * ((Real.log S + Real.log (u / (1 - u))) / k) / (2 * (1 - u - lam)) *
                (2 * (1 - u - lam)) = lam * ((Real.log S + Real.log (u / (1 - u))) / k) :=
              div_mul_cancel₀ _ (by positivity)
            simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
            generalize (Real.log S + Real.log (u / (1 - u))) / k = a at e2 ⊢
            generalize 1 / (1 - u) ^ 2 / (u / (1 - u)) / k = X at e1 ⊢
            generalize 1 / (k * u) = B at e1 ⊢
            generalize lam * a / (2 * (1 - u - lam)) = E at e2 ⊢
            linear_combination (2 * a * (1 - u - lam)) * e1 + a * e2
          constructor
          · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
            · intro u hu
              exact (hder u ⟨lt_of_lt_of_le hlb0 hu.1, lt_of_le_of_lt hu.2 hx1⟩).continuousAt.continuousWithinAt
            · intro u hu
              rw [interior_Icc] at hu
              have hu' : u ∈ Set.Ioo 0 (1 - lam) := ⟨lt_trans hlb0 hu.1, lt_trans hu.2 hx1⟩
              rw [(hder u hu').deriv]
              have hH := div_pos (hpos u hu.1 (by linarith only [hu'.2, hl0])) hk
              have hf := lt_of_lt_of_eq (hA hu' ⟨hx0, hx1⟩ hu.2) hfoc
              exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hH)
                (sub_pos.mpr (lt_sub_comm.mp hu'.2))) hf
          · apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
            · intro u hu
              exact (hder u ⟨lt_of_lt_of_le hx0 hu.1, hu.2⟩).continuousAt.continuousWithinAt
            · intro u hu
              rw [interior_Ico] at hu
              have hu' : u ∈ Set.Ioo 0 (1 - lam) := ⟨lt_trans hx0 hu.1, hu.2⟩
              rw [(hder u hu').deriv]
              have hH := div_pos (hpos u (lt_trans hxS hu.1) (by linarith only [hu'.2, hl0])) hk
              have hf := lt_of_eq_of_lt hfoc.symm (hA ⟨hx0, hx1⟩ hu' hu.1)
              exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hH)
                (sub_pos.mpr (lt_sub_comm.mp hu'.2))) hf
        have LTD : ∀ (S k lam : ℝ) (hS : 0 < S) (hk : 0 < k) (hl0 : S / (1 + S) ≤ lam) (hl : lam < 1),
            StrictAntiOn (fun u : ℝ => ((Real.log S + Real.log (u / (1 - u))) / k) ^ 2 * (1 - u) * (1 - u - lam))
              (Set.Ioo 0 (1 - lam)) := by
          intro S k lam hS hk hl0 hl
          clear * - hS hk hl0 hl
          have h1S : 0 < 1 + S := add_pos one_pos hS
          have hSl : S ≤ lam * (1 + S) := (div_le_iff₀ h1S).mp hl0
          intro u hu v hv huv
          obtain ⟨hu0, hu1⟩ := hu
          obtain ⟨hv0, hv1⟩ := hv
          have hlam0 : 0 ≤ lam := by
            by_contra h
            have : lam * (1 + S) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) h1S
            linarith only [this, hSl, hS]
          have h1v : 0 < 1 - v := by linarith only [hv1, hlam0]
          have h1u : 0 < 1 - u := by linarith only [hu1, hlam0]
          have hp2 : 0 < 1 - v - lam := by linarith only [hv1]
          have hvS : v * (1 + S) < 1 := by
            have := mul_lt_mul_of_pos_right hv1 h1S
            linarith only [this, hSl]
          have hB : Real.log S + Real.log (v / (1 - v)) < 0 := by
            rw [← Real.log_mul hS.ne' (div_pos hv0 h1v).ne']
            apply Real.log_neg (mul_pos hS (div_pos hv0 h1v))
            rw [mul_div_assoc', div_lt_one h1v]
            linarith only [hvS]
          have hm : Real.log (u / (1 - u)) < Real.log (v / (1 - v)) :=
            Real.log_lt_log (div_pos hu0 h1u) ((div_lt_div_iff₀ h1u h1v).mpr (by linarith only [huv]))
          have hAB : Real.log S + Real.log (u / (1 - u)) < Real.log S + Real.log (v / (1 - v)) :=
            (add_lt_add_iff_left _).mpr hm
          beta_reduce
          generalize Real.log S + Real.log (u / (1 - u)) = A at hAB ⊢
          generalize Real.log S + Real.log (v / (1 - v)) = B at hAB hB ⊢
          have hBk : B / k < 0 := div_neg_of_neg_of_pos hB hk
          have hABk : A / k < B / k := div_lt_div_of_pos_right hAB hk
          have hsq := sq_lt_sq' (by rw [neg_neg]; exact hABk) (by linarith only [hBk, hABk] : B / k < -(A / k))
          rw [neg_sq] at hsq
          calc (B / k) ^ 2 * (1 - v) * (1 - v - lam)
              < (A / k) ^ 2 * (1 - v) * (1 - v - lam) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsq h1v) hp2
            _ ≤ (A / k) ^ 2 * (1 - u) * (1 - u - lam) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left huv.le 1) (sq_nonneg _))
                  (sub_le_sub_right (sub_le_sub_left huv.le 1) lam)
                  hp2.le (mul_nonneg (sq_nonneg _) h1u.le)
        clear gibbs hNe hAeq hApos hVpos hEpos hTpos hns hQ0 hns_pos hmass hinc hTc hlogA hprof hmHatQ
        -- Cauchy–Schwarz and spread facts
        have hCS : ∀ m, P.profit m ^ 2 ≤ P.spread m * (1 - P.noPurchase m) := by
          intro m; unfold profit spread; rw [← hsumshare]
          exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
            (fun x _ => mul_nonneg (sq_nonneg _) (hsharepos m x).le) (fun x _ => (hsharepos m x).le)
            (fun x _ => le_of_eq (by ring))
        have hspread_nn : ∀ m, 0 ≤ P.spread m := fun m =>
          Finset.sum_nonneg (fun x _ => mul_nonneg (sq_nonneg _) (hsharepos m x).le)
        have hspread0 : ∀ m, P.spread m = 0 → m = constM 0 := by
          intro m h0
          have := (Finset.sum_eq_zero_iff_of_nonneg
            (fun x _ => mul_nonneg (sq_nonneg (m x)) (hsharepos m x).le)).1 h0
          funext x
          have hx := this x (Finset.mem_univ _)
          rcases mul_eq_zero.1 hx with h | h
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
          · exact absurd h (hsharepos m x).ne'
        -- one-dimensional facts
        have hS1 : (0 : ℝ) < 1 + P.mass := by linarith only [hS]
        have hq0 : (0 : ℝ) < 1 / (1 + P.mass) := by positivity
        have hq1 : 1 / (1 + P.mass) < 1 := by rw [div_lt_one hS1]; linarith only [hS]
        have hlb1 : 1 - P.lamBar = 1 / (1 + P.mass) := by
          unfold lamBar; clear * - hS1; field_simp; ring
        have hlbpos : 0 < P.lamBar := div_pos hS hS1
        have hhmono : StrictMonoOn (P.mHat b τ) (Set.Ioo 0 1) := by
          intro u hu v hv huv
          unfold mHat
          apply div_lt_div_of_pos_right _ hbτ
          have h1 : u / (1 - u) < v / (1 - v) := by
            rw [div_lt_div_iff₀ (sub_pos.2 hu.2) (sub_pos.2 hv.2)]
            ring_nf; linarith only [huv]
          have := Real.log_lt_log (div_pos hu.1 (sub_pos.2 hu.2)) h1
          linarith only [this]
        have hh_at : P.mHat b τ (1 / (1 + P.mass)) = 0 := by
          unfold mHat
          have : 1 / (1 + P.mass) / (1 - 1 / (1 + P.mass)) = P.mass⁻¹ := by
            clear * - hS1 hS; field_simp; simp [hS.ne']
          rw [this, Real.log_inv]; simp
        have hh_le : ∀ u, 0 < u → u ≤ 1 / (1 + P.mass) → P.mHat b τ u ≤ 0 := by
          intro u h0 h1
          rcases eq_or_lt_of_le h1 with h | h
          · rw [h, hh_at]
          · rw [← hh_at]; exact (hhmono ⟨h0, h.trans hq1⟩ ⟨hq0, hq1⟩ h).le
        have hh_pos : ∀ u, 1 / (1 + P.mass) < u → u < 1 → 0 < P.mHat b τ u := by
          intro u h0 h1
          rw [← hh_at]; exact hhmono ⟨hq0, hq1⟩ ⟨hq0.trans h0, h1⟩ h0
        have hA' : ∀ lam, 0 ≤ lam → lam < P.lamBar →
            StrictMonoOn (P.foc b τ lam) (Set.Ioo 0 (1 - lam)) :=
          fun lam h0 h1 => focA P.mass (b * τ) lam hS hbτ h0 h1
        -- objective bounds
        have hobj_le : ∀ lam, 0 ≤ lam → ∀ m, P.objective lam m * (1 - P.noPurchase m) ≤
            P.profit m ^ 2 * (1 - P.noPurchase m - lam) := by
          intro lam hl m; unfold objective
          have h1 := mul_le_mul_of_nonneg_left (hCS m) hl
          have e : (P.profit m ^ 2 - lam * P.spread m) * (1 - P.noPurchase m) =
              P.profit m ^ 2 * (1 - P.noPurchase m - lam) +
                (lam * P.profit m ^ 2 - lam * (P.spread m * (1 - P.noPurchase m))) := by ring
          rw [e]; linarith only [h1]
        have hfeas_bound : ∀ lam, 0 ≤ lam → ∀ m, P.Feasible m → 0 < 1 - P.noPurchase m - lam →
            P.objective lam m ≤ P.LTilde b τ lam (P.noPurchase m) ∧
            (P.profit m < (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) →
              P.objective lam m < P.LTilde b τ lam (P.noPurchase m)) := by
          intro lam hl m hm hD
          have hu1 : 0 < 1 - P.noPurchase m := sub_pos.2 (hQ0lt m)
          have hp0 : 0 ≤ P.profit m := hm
          have hp := (hbound m).1
          have hob := hobj_le lam hl m
          have eL : P.LTilde b τ lam (P.noPurchase m) * (1 - P.noPurchase m) =
              ((1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m)) ^ 2 *
                (1 - P.noPurchase m - lam) := by unfold LTilde; ring
          constructor
          · have h2 := pow_le_pow_left₀ hp0 hp 2
            have h3 := mul_le_mul_of_nonneg_right h2 hD.le
            refine le_of_mul_le_mul_right ?_ hu1
            rw [eL]; exact hob.trans h3
          · intro hlt
            have h2 := pow_lt_pow_left₀ hlt hp0 (by norm_num : (2 : ℕ) ≠ 0)
            have h3 := mul_lt_mul_of_pos_right h2 hD
            refine lt_of_mul_lt_mul_right ?_ hu1.le
            rw [eL]; exact hob.trans_lt h3
        have hnonpos : ∀ lam, 0 ≤ lam → ∀ m, 1 - P.noPurchase m - lam ≤ 0 →
            P.objective lam m ≤ 0 := by
          intro lam hl m hD
          have hu1 : 0 < 1 - P.noPurchase m := sub_pos.2 (hQ0lt m)
          have h1 := (hobj_le lam hl m).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD)
          by_contra hc; push_neg at hc
          linarith only [mul_pos hc hu1, h1]
        have hfeas_q : ∀ m, P.Feasible m → 1 / (1 + P.mass) ≤ P.noPurchase m := by
          intro m hm
          by_contra hlt; push_neg at hlt
          have h1 : P.mHat b τ (P.noPurchase m) < 0 := by
            rw [← hh_at]; exact hhmono ⟨hQ0pos m, hQ0lt m⟩ ⟨hq0, hq1⟩ hlt
          have h2 : (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.2 (hQ0lt m)) h1
          have h3 : (0 : ℝ) ≤ P.profit m := hm
          linarith only [(hbound m).1, h2, h3]
        -- the maximum of L̃
        have hmax : ∀ lam, 0 ≤ lam → lam < P.lamBar → ∀ x ∈ Set.Ioo 0 (1 - lam),
            P.foc b τ lam x = 0 → 1 / (1 + P.mass) < x ∧ 0 < P.LTilde b τ lam x ∧
            ∀ u ∈ Set.Icc (1 / (1 + P.mass)) (1 - lam), u ≠ x →
              P.LTilde b τ lam u < P.LTilde b τ lam x := by
          intro lam hl0 hl x hx hfoc
          have hx1 : x < 1 := by linarith only [hx.2, hl0]
          have hxq : 1 / (1 + P.mass) < x := by
            by_contra hc; push_neg at hc
            have h1 := hh_le x hx.1 hc
            have hD : 0 < 1 - x - lam := by linarith only [hx.2]
            have h2 : lam * P.mHat b τ x / (2 * (1 - x - lam)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hl0 h1) (by linarith only [hD])
            have h3 : 0 < 1 / (b * τ * x) := one_div_pos.2 (mul_pos hbτ hx.1)
            unfold foc at hfoc; linarith only [hfoc, h1, h2, h3]
          have hC := LTC P.mass (b * τ) lam hS hbτ hl0 hl (hA' lam hl0 hl) x hx hfoc
          have hmo : StrictMonoOn (P.LTilde b τ lam) (Set.Icc (1 / (1 + P.mass)) x) := by
            have := hC.1; rw [show 1 - P.mass / (1 + P.mass) = 1 / (1 + P.mass) from hlb1] at this
            exact this
          have han : StrictAntiOn (P.LTilde b τ lam) (Set.Ico x (1 - lam)) := hC.2
          have hLq : P.LTilde b τ lam (1 / (1 + P.mass)) = 0 := by unfold LTilde; rw [hh_at]; ring
          have hLx : 0 < P.LTilde b τ lam x := by
            rw [← hLq]; exact hmo ⟨le_rfl, hxq.le⟩ ⟨hxq.le, le_rfl⟩ hxq
          refine ⟨hxq, hLx, fun u hu hne => ?_⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact hmo ⟨hu.1, h.le⟩ ⟨hxq.le, le_rfl⟩ h
          · rcases eq_or_lt_of_le hu.2 with h' | h'
            · have : P.LTilde b τ lam u = 0 := by unfold LTilde; rw [h']; ring
              rw [this]; exact hLx
            · exact han ⟨le_rfl, hx.2⟩ ⟨h.le, h'⟩ h
        -- optimality below λ̄
        have hopt_lt : ∀ lam, 0 ≤ lam → lam < P.lamBar → ∀ x ∈ Set.Ioo 0 (1 - lam),
            P.foc b τ lam x = 0 → P.IsOptimal lam (constM (P.mHat b τ x)) ∧
              ∀ m, P.IsOptimal lam m → m = constM (P.mHat b τ x) := by
          intro lam hl0 hl x hx hfoc
          obtain ⟨hxq, hLx, hstrict⟩ := hmax lam hl0 hl x hx hfoc
          have hx1 : x < 1 := by linarith only [hx.2, hl0]
          have hQx : P.noPurchase (constM (P.mHat b τ x)) = x := hQ0hat x hx.1 hx1
          have hobjx : P.objective lam (constM (P.mHat b τ x)) = P.LTilde b τ lam x := by
            rw [hobjc, hQx]; rfl
          have hhx : 0 < P.mHat b τ x := hh_pos x hxq hx1
          have hfeasx : P.Feasible (constM (P.mHat b τ x)) := by
            unfold Feasible; rw [hprofc, hQx]; exact mul_nonneg hhx.le (by linarith only [hx.2, hl0])
          have hub : ∀ m, P.Feasible m → P.objective lam m ≤ P.LTilde b τ lam x := by
            intro m hm
            by_cases hD : 0 < 1 - P.noPurchase m - lam
            · have hu := (hfeas_bound lam hl0 m hm hD).1
              have hq := hfeas_q m hm
              rcases eq_or_ne (P.noPurchase m) x with he | hne
              · rw [he] at hu; exact hu
              · exact hu.trans (hstrict _ ⟨hq, by linarith only [hD]⟩ hne).le
            · push_neg at hD; exact (hnonpos lam hl0 m hD).trans hLx.le
          refine ⟨⟨hfeasx, fun m' hm' => hobjx ▸ hub m' hm'⟩, fun m hm => ?_⟩
          obtain ⟨hmf, hmopt⟩ := hm
          have hge : P.LTilde b τ lam x ≤ P.objective lam m := hobjx ▸ hmopt _ hfeasx
          have hD : 0 < 1 - P.noPurchase m - lam := by
            by_contra hD; push_neg at hD; linarith only [hnonpos lam hl0 m hD, hge, hLx]
          have hq := hfeas_q m hmf
          have hLu : P.LTilde b τ lam (P.noPurchase m) ≤ P.LTilde b τ lam x := by
            rcases eq_or_ne (P.noPurchase m) x with he | hne'
            · rw [he]
            · exact (hstrict _ ⟨hq, by linarith only [hD]⟩ hne').le
          have hpeq : P.profit m = (1 - P.noPurchase m) * P.mHat b τ (P.noPurchase m) := by
            by_contra hne
            have hlt := lt_of_le_of_ne (hbound m).1 hne
            have := (hfeas_bound lam hl0 m hmf hD).2 hlt
            linarith only [this, hLu, hge]
          obtain ⟨t, rfl⟩ := (hbound m).2 hpeq
          have ht : t = P.mHat b τ (P.noPurchase (constM t)) := (hmHatc t).symm
          have hobjm : P.objective lam (constM t) = P.LTilde b τ lam (P.noPurchase (constM t)) := by
            rw [hobjc]; unfold LTilde; rw [← ht]
          have hux : P.noPurchase (constM t) = x := by
            by_contra hne
            have := hstrict _ ⟨hq, by linarith only [hD]⟩ hne
            linarith only [this, hge, hobjm]
          rw [ht, hux]
        -- optimality above λ̄
        have hopt_ge : ∀ lam, P.lamBar ≤ lam → lam < 1 → P.IsOptimal lam (constM 0) ∧
            ∀ m, P.IsOptimal lam m → m = constM 0 := by
          intro lam hl hl1
          have hl0 : 0 ≤ lam := by linarith only [hl, hlbpos]
          have hneg : ∀ m, P.Feasible m → 0 < P.profit m → P.objective lam m < 0 := by
            intro m hm hp
            have hu1 : 0 < 1 - P.noPurchase m := sub_pos.2 (hQ0lt m)
            have hh : 0 < P.mHat b τ (P.noPurchase m) := by
              by_contra hc; push_neg at hc
              have := mul_nonpos_of_nonneg_of_nonpos hu1.le hc
              linarith only [(hbound m).1, this, hp]
            have hqu : 1 / (1 + P.mass) < P.noPurchase m := by
              by_contra hc; push_neg at hc
              linarith only [hh_le _ (hQ0pos m) hc, hh]
            have hD : 1 - P.noPurchase m - lam < 0 := by linarith only [hqu, hlb1, hl]
            have h1 := (hobj_le lam hl0 m).trans_lt (mul_neg_of_pos_of_neg (pow_pos hp 2) hD)
            by_contra hc; push_neg at hc
            linarith only [mul_nonneg hc hu1.le, h1]
          have hp0obj : ∀ m, P.profit m = 0 → P.objective lam m = -(lam * P.spread m) := by
            intro m h; unfold objective; rw [h]; ring
          have hle0 : ∀ m, P.Feasible m → P.objective lam m ≤ 0 := by
            intro m hm
            rcases eq_or_lt_of_le (show (0 : ℝ) ≤ P.profit m from hm) with h | h
            · rw [hp0obj m h.symm]; linarith only [mul_nonneg hl0 (hspread_nn m)]
            · exact (hneg m hm h).le
          have hobj0 : P.objective lam (constM 0) = 0 := by rw [hobjc]; ring
          have hfeas0 : P.Feasible (constM 0) := by unfold Feasible; rw [hprofc]; simp
          refine ⟨⟨hfeas0, fun m' hm' => by rw [hobj0]; exact hle0 m' hm'⟩, fun m hm => ?_⟩
          have hge : 0 ≤ P.objective lam m := by have := hm.2 _ hfeas0; rw [hobj0] at this; exact this
          have hp : P.profit m = 0 := by
            rcases eq_or_lt_of_le (show (0 : ℝ) ≤ P.profit m from hm.1) with h | h
            · exact h.symm
            · linarith only [hneg m hm.1 h, hge]
          have hg : P.spread m = 0 := by
            have h1 := hp0obj m hp
            have h2 := hspread_nn m
            have h4 := mul_nonneg hl0 h2
            have h3 : lam * P.spread m = 0 := by linarith only [h1, hge, h4]
            rcases mul_eq_zero.1 h3 with h | h
            · linarith only [h, hlbpos, hl]
            · exact h
          exact hspread0 m hg
        -- existence of roots
        have hroot : ∀ lam, 0 ≤ lam → lam < P.lamBar → ∃ x ∈ Set.Ioo 0 (1 - lam),
            P.foc b τ lam x = 0 := by
          intro lam h0 h1
          obtain ⟨x, hx, hfx⟩ := focB P.mass (b * τ) lam hS hbτ h0 h1
          exact ⟨x, ⟨hq0.trans hx.1, hx.2⟩, hfx⟩
        -- comparison of roots
        have hroot_cmp : ∀ lam lam', 0 ≤ lam → lam < lam' → lam' < P.lamBar →
            ∀ x ∈ Set.Ioo 0 (1 - lam), P.foc b τ lam x = 0 →
            ∀ x' ∈ Set.Ioo 0 (1 - lam'), P.foc b τ lam' x' = 0 → x' < x := by
          intro lam lam' hl0 hll hl' x hx hfx x' hx' hfx'
          obtain ⟨hxq, -, -⟩ := hmax lam hl0 (hll.trans hl') x hx hfx
          by_cases hc : 1 - lam' ≤ x
          · linarith only [hx'.2, hc]
          push_neg at hc
          have hhx : 0 < P.mHat b τ x := hh_pos x hxq (by linarith only [hx.2, hl0])
          have hD' : 0 < 1 - x - lam' := by linarith only [hc]
          have hfr : lam / (2 * (1 - x - lam)) < lam' / (2 * (1 - x - lam')) := by
            calc lam / (2 * (1 - x - lam)) ≤ lam / (2 * (1 - x - lam')) :=
                  div_le_div_of_nonneg_left hl0 (by linarith only [hD']) (by linarith only [hll])
              _ < lam' / (2 * (1 - x - lam')) := div_lt_div_of_pos_right hll (by linarith only [hD'])
          have hgt : 0 < P.foc b τ lam' x := by
            have e1 : P.foc b τ lam' x = P.foc b τ lam x +
                P.mHat b τ x * (lam' / (2 * (1 - x - lam')) - lam / (2 * (1 - x - lam))) := by
              unfold foc; ring
            rw [e1, hfx]
            linarith only [mul_pos hhx (sub_pos.2 hfr)]
          by_contra hc2; push_neg at hc2
          rcases eq_or_lt_of_le hc2 with h | h
          · rw [← h] at hfx'; linarith only [hfx', hgt]
          · have := hA' lam' (hl0.trans hll.le) hl' ⟨hx.1, hc⟩ hx' h; linarith only [this, hgt, hfx']
        -- characterization of optimal solutions
        have hchar : ∀ lam, 0 ≤ lam → lam < 1 → ∀ m, P.IsOptimal lam m →
            (lam < P.lamBar ∧ ∃ x ∈ Set.Ioo 0 (1 - lam), P.foc b τ lam x = 0 ∧
              m = constM (P.mHat b τ x)) ∨ (P.lamBar ≤ lam ∧ m = constM 0) := by
          intro lam h0 h1 m hm
          by_cases hl : lam < P.lamBar
          · obtain ⟨x, hx, hfx⟩ := hroot lam h0 hl
            exact Or.inl ⟨hl, x, hx, hfx, (hopt_lt lam h0 hl x hx hfx).2 m hm⟩
          · push_neg at hl; exact Or.inr ⟨hl, (hopt_ge lam hl h1).2 m hm⟩
        have hpt : (⟨0, ⟨0, P.hM 0⟩⟩ : Σ k, Fin (M k)) = ⟨0, ⟨0, P.hM 0⟩⟩ := rfl
        have hconst_inj : ∀ s t : ℝ, (constM s : (Σ k, Fin (M k)) → ℝ) = constM t → s = t := by
          intro s t h; exact congrFun h ⟨0, ⟨0, P.hM 0⟩⟩
        have hQ0mono : ∀ s t : ℝ, s < t → P.noPurchase (constM s) < P.noPurchase (constM t) := by
          intro s t hst
          rw [hQ0c, hQ0c]
          apply one_div_lt_one_div_of_lt (add_pos one_pos (mul_pos hS (Real.exp_pos _)))
          have : Real.exp (-(b * τ * t)) < Real.exp (-(b * τ * s)) :=
            Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hst hbτ))
          have := mul_lt_mul_of_pos_left this hS
          linarith only [this]
        have hfeasc : ∀ t : ℝ, P.Feasible (constM t) ↔ 0 ≤ t := by
          intro t; unfold Feasible; rw [hprofc]
          have h1 : 0 < 1 - P.noPurchase (constM t) := sub_pos.2 (hQ0lt (constM t))
          constructor
          · intro h; by_contra hc; push_neg at hc; linarith only [mul_neg_of_neg_of_pos hc h1, h]
          · intro h; exact mul_nonneg h h1.le
        -- Lambert W
        have hWex : ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = Real.exp (-1) * P.mass := by
          have hy : 0 < Real.exp (-1) * P.mass := mul_pos (Real.exp_pos _) hS
          have hc : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 (Real.exp (-1) * P.mass)) :=
            (continuous_id.mul Real.continuous_exp).continuousOn
          have hmem : Real.exp (-1) * P.mass ∈ Set.Icc ((fun w : ℝ => w * Real.exp w) 0)
              ((fun w : ℝ => w * Real.exp w) (Real.exp (-1) * P.mass)) := by
            refine ⟨by simp [hy.le], ?_⟩
            exact le_mul_of_one_le_right hy.le (Real.one_le_exp hy.le)
          obtain ⟨w, hw, hwv⟩ := intermediate_value_Icc hy.le hc hmem
          exact ⟨w, hw.1, hwv⟩
        have hWdef : RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass) = Classical.choose hWex := by
          unfold RiskBalancingMNL.lambertW; rw [dif_pos hWex]
        obtain ⟨hW0, hWe⟩ := Classical.choose_spec hWex
        rw [← hWdef] at hW0 hWe
        have hWpos : 0 < RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass) := by
          rcases eq_or_lt_of_le hW0 with h | h
          · rw [← h, zero_mul] at hWe; linarith only [hWe, mul_pos (Real.exp_pos (-1)) hS]
          · exact h
        have hx0 : 0 < 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) :=
          one_div_pos.2 (add_pos one_pos hWpos)
        have hx01 : 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) < 1 := by
          rw [div_lt_one (add_pos one_pos hWpos)]; linarith only [hWpos]
        have hhx0 : P.mHat b τ (1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) =
            (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) / (b * τ) := by
          unfold mHat
          have hW := hWpos
          have e1 : 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) /
              (1 - 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) =
              (RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))⁻¹ := by
            clear * - hW; field_simp; simp [hW.ne']
          have e2 : P.mass = RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass) *
              Real.exp (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) := by
            rw [Real.exp_add, ← mul_assoc, mul_comm _ (Real.exp 1), mul_assoc, hWe, ← mul_assoc,
              ← Real.exp_add]; simp
          have hlogS : Real.log P.mass = Real.log (RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) +
              (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) := by
            have := congrArg Real.log e2
            rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp] at this; exact this
          rw [e1, Real.log_inv, hlogS]
          congr 1; ring
        have hfoc0 : P.foc b τ 0 (1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) = 0 := by
          unfold foc; rw [hhx0]
          have := hbτ.ne'
          have h2 := (add_pos one_pos hWpos).ne'
          clear * - this h2
          field_simp; ring
        -- printed equation
        have hprint : ∀ lam, 0 < lam → ∀ x, x < 1 - lam →
            P.mHat b τ x - 1 / (b * τ * x) + P.mHat b τ x / (2 * ((1 - x) / lam - 1)) =
              P.foc b τ lam x := by
          intro lam hl x hx
          unfold foc
          have h2 : 1 - x - lam ≠ 0 := by linarith only [hx]
          have hl' := hl.ne'
          clear * - h2 hl'
          have h1 : (1 - x) / lam - 1 = (1 - x - lam) / lam := by field_simp
          rw [h1]; field_simp
        refine ⟨⟨fun lam h0 h1 m hm => ?_, fun lam h0 hl m hm => ?_, hfeasc, hQ0c, hmHatc,
          fun lam t => ⟨hprofc t, hspreadc t, hobjc lam t⟩⟩, fun lam h0 hl => ⟨?_, ?_⟩,
          fun lam hl h1 => LTD P.mass (b * τ) lam hS hbτ hl h1, ⟨?_, ?_⟩,
          fun lam h0 hl => ⟨?_, ?_, ?_⟩, fun lam hl h1 => (hopt_ge lam hl h1).1, ?_, ?_, ?_⟩
        · rcases hchar lam h0 h1 m hm with ⟨-, x, -, -, rfl⟩ | ⟨-, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · obtain ⟨x, hx, hfx⟩ := hroot lam h0 hl
          obtain ⟨hxq, -, -⟩ := hmax lam h0 hl x hx hfx
          exact ⟨_, hh_pos x hxq (by linarith only [hx.2, h0]), (hopt_lt lam h0 hl x hx hfx).2 m hm⟩
        · obtain ⟨x, hx, hfx⟩ := hroot lam h0 hl
          exact ⟨x, ⟨hx, hfx⟩, fun y hy => (hA' lam h0 hl).injOn hy.1 hx (hy.2.trans hfx.symm)⟩
        · intro x hx hfx
          exact LTC P.mass (b * τ) lam hS hbτ h0 hl (hA' lam h0 hl) x hx hfx
        · have := (hopt_lt 0 le_rfl hlbpos _ ⟨hx0, by rw [sub_zero]; exact hx01⟩ hfoc0).1
          rw [hhx0] at this; exact this
        · intro m'
          have hQx : P.noPurchase (constM ((1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) /
              (b * τ))) = 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass)) := by
            rw [← hhx0]; exact hQ0hat _ hx0 hx01
          rw [hprofc, hQx, ← hhx0]
          have hxq := (hmax 0 le_rfl hlbpos _ ⟨hx0, by rw [sub_zero]; exact hx01⟩ hfoc0).1
          have hstr := (hmax 0 le_rfl hlbpos _ ⟨hx0, by rw [sub_zero]; exact hx01⟩ hfoc0).2.2
          have hpos : 0 < P.mHat b τ (1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) *
              (1 - 1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) :=
            mul_pos (hh_pos _ hxq hx01) (sub_pos.2 hx01)
          refine (hbound m').1.trans ?_
          by_cases hψ : (1 - P.noPurchase m') * P.mHat b τ (P.noPurchase m') ≤ 0
          · linarith only [hψ, hpos]
          push_neg at hψ
          have hu1 : 0 < 1 - P.noPurchase m' := sub_pos.2 (hQ0lt m')
          have hhu : 0 < P.mHat b τ (P.noPurchase m') := pos_of_mul_pos_right hψ hu1.le
          have hqu : 1 / (1 + P.mass) ≤ P.noPurchase m' := by
            by_contra hc; push_neg at hc
            linarith only [hh_le _ (hQ0pos m') hc.le, hhu]
          have hle : P.LTilde b τ 0 (P.noPurchase m') ≤
              P.LTilde b τ 0 (1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) := by
            rcases eq_or_ne (P.noPurchase m')
              (1 / (1 + RiskBalancingMNL.lambertW (Real.exp (-1) * P.mass))) with he | hne
            · rw [he]
            · exact (hstr _ ⟨hqu, by rw [sub_zero]; exact (hQ0lt m').le⟩ hne).le
          unfold LTilde at hle
          rw [← pow_le_pow_iff_left₀ hψ.le hpos.le (by norm_num : (2 : ℕ) ≠ 0)]
          have e1 : ((1 - P.noPurchase m') * P.mHat b τ (P.noPurchase m')) ^ 2 =
              P.mHat b τ (P.noPurchase m') ^ 2 * (1 - P.noPurchase m') * (1 - P.noPurchase m' - 0) := by
            ring
          rw [e1]; refine hle.trans (le_of_eq ?_); ring
        · obtain ⟨x, hx, hfx⟩ := hroot lam h0.le hl
          refine ⟨x, ⟨hx, (hprint lam h0 x hx.2).trans hfx⟩, fun y hy => ?_⟩
          have hy' : P.foc b τ lam y = 0 := (hprint lam h0 y hy.1.2).symm.trans hy.2
          exact (hA' lam h0.le hl).injOn hy.1 hx (hy'.trans hfx.symm)
        · exact (hA' lam h0.le hl).congr (fun x hx => (hprint lam h0 x hx.2).symm)
        · intro x hx hpx
          have hfx : P.foc b τ lam x = 0 := (hprint lam h0 x hx.2).symm.trans hpx
          exact ⟨(hopt_lt lam h0.le hl x hx hfx).1, hQ0hat x hx.1 (by linarith only [hx.2, h0])⟩
        · intro lam h0 h1 m m' hm hm'
          rcases hchar lam h0 h1 m hm with ⟨hl, x, hx, hfx, rfl⟩ | ⟨hl, rfl⟩
          · exact ((hopt_lt lam h0 hl x hx hfx).2 m' hm').symm
          · exact ((hopt_ge lam hl h1).2 m' hm').symm
        · intro lam lam' t t' h0 hll hl1 hm hm'
          rcases hchar lam' (h0.trans hll.le) hl1 _ hm' with ⟨hl', x', hx', hfx', he'⟩ | ⟨hl', he'⟩
          · rcases hchar lam h0 (hll.trans hl1) _ hm with ⟨hl, x, hx, hfx, he⟩ | ⟨hl, he⟩
            · have hlt := hroot_cmp lam lam' h0 hll hl' x hx hfx x' hx' hfx'
              have ht := hconst_inj _ _ he
              have ht' := hconst_inj _ _ he'
              have hx1 : x < 1 := by linarith only [hx.2, h0]
              have hmt := hhmono ⟨hx'.1, by linarith only [hx'.2, h0, hll]⟩ ⟨hx.1, hx1⟩ hlt
              rw [ht, ht']
              exact ⟨hmt.le, (hQ0mono _ _ hmt).le⟩
            · exact absurd (hl.trans_lt (hll.trans hl')) (lt_irrefl _)
          · have ht' := hconst_inj _ _ he'
            have ht : 0 ≤ t := (hfeasc t).1 hm.1
            rw [ht']
            refine ⟨ht, ?_⟩
            rcases eq_or_lt_of_le ht with h | h
            · rw [← h]
            · exact (hQ0mono _ _ h).le
        · intro lam lam' t t' h0 hll hl' hm hm'
          have hl : lam < P.lamBar := hll.trans hl'
          obtain ⟨x, hx, hfx⟩ := hroot lam h0 hl
          obtain ⟨x', hx', hfx'⟩ := hroot lam' (h0.trans hll.le) hl'
          have he := (hopt_lt lam h0 hl x hx hfx).2 _ hm
          have he' := (hopt_lt lam' (h0.trans hll.le) hl' x' hx' hfx').2 _ hm'
          have hlt := hroot_cmp lam lam' h0 hll hl' x hx hfx x' hx' hfx'
          have ht := hconst_inj _ _ he
          have ht' := hconst_inj _ _ he'
          have hx1 : x < 1 := by linarith only [hx.2, h0]
          have hmt := hhmono ⟨hx'.1, by linarith only [hx'.2, h0, hll]⟩ ⟨hx.1, hx1⟩ hlt
          rw [ht, ht']
          exact ⟨hmt, hQ0mono _ _ hmt⟩
