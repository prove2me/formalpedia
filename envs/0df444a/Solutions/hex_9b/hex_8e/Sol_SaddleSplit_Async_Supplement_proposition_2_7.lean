-- Prove2me | solution 1 for SaddleSplit.Async.Supplement.proposition_2_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:21.400397+00:00
-- url     : https://prove2.me/submissions/a4478c2a-120b-4576-a9a9-02d653555cd8

import Mathlib
import Definitions.hex_b1.hex_a3.Def_SaddleSplit_Async_Supplement_Setting

open SaddleSplit
open SaddleSplit.Async
open SaddleSplit.Async.Supplement

open InnerProductSpace Filter Topology
open ThreeOpSplitting.Convergence DouglasRachfordPPA.GenDR

/-- Proposition 2.7, p. 11: under `zer 𝓢 ≠ ∅`, with `α = min{αᶜ_i, βᶜ_k, δᶜ_k}`, every run of the
iteration (2.34) started at `𝐱₀ = x 0` satisfies (i) `‖x_n − x₀‖ ⩽ ‖x_{n+1} − x₀‖ ⩽
‖proj_{zer 𝓢} x₀ − x₀‖`; (ii) `Σ‖x_{n+1} − x_n‖² < +∞`; (iii) if `(t*_n)` is bounded then
`limsup Δ_n ⩽ 0`; (iv) if `x_n − p_n ⇀ 0`, `p_n − q_n → 0` and `t*_n → 0` then
`x_n → proj_{zer 𝓢} x₀`. -/
theorem solution {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    {G : K → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℝ (G k)]
    [∀ k, CompleteSpace (G k)]
    (prob : Problem H G) (hprob : prob.Hyp) (hzer : (zer (saddleOp prob)).Nonempty)
    (α : ℝ) (hα : IsLeast (Set.range prob.αc ∪ Set.range prob.βc ∪ Set.range prob.δc) α)
    (x p ps q t : ℕ → XSpace H G) (Δ κ lam : ℕ → ℝ)
    (hrun : IsStrongOuterApproxRun prob α x p ps q t Δ κ lam) :
    (∀ n, ‖x n - x 0‖ ≤ ‖x (n + 1) - x 0‖ ∧
      ‖x (n + 1) - x 0‖ ≤ ‖proj (zer (saddleOp prob)) (x 0) - x 0‖) ∧
    Summable (fun n => ‖x (n + 1) - x n‖ ^ 2) ∧
    (Bornology.IsBounded (Set.range t) → ∀ δ > 0, ∀ᶠ n in atTop, Δ n ≤ δ) ∧
    (WeakTendsto (fun n => x n - p n) 0 → Tendsto (fun n => p n - q n) atTop (𝓝 0) →
      Tendsto t atTop (𝓝 0) → Tendsto x atTop (𝓝 (proj (zer (saddleOp prob)) (x 0)))) := by
        try? => first_par
          | have haug : ∀ {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Z : Set E)
                (x t : ℕ → E) (Δ κ lam : ℕ → ℝ), (∀ n, ∀ z ∈ Z, ⟪z - x n, t n⟫_ℝ ≤ -Δ n) →
                (∀ n, 0 < Δ n → (κ n, lam n) = Xi (Δ n) (‖t n‖ ^ 2) (‖x 0 - x n‖ ^ 2) ⟪x 0 - x n, t n⟫_ℝ ∧
                  x (n + 1) = (1 - κ n) • x 0 + κ n • x n - lam n • t n) →
                (∀ n, Δ n ≤ 0 → x (n + 1) = x n) → Z.Nonempty →
                (∀ n, ‖x n - x 0‖^2 + ‖x (n+1) - x n‖^2 ≤ ‖x (n+1) - x 0‖^2) ∧
                (∀ n, ∀ z ∈ Z, ⟪z - x n, x 0 - x n⟫_ℝ ≤ 0) ∧ (∀ n, ∀ z ∈ Z, ‖x n - x 0‖ ≤ ‖z - x 0‖) ∧
                Summable (fun n => ‖x (n+1) - x n‖^2) ∧ (∀ n, Δ n ≤ ‖t n‖ * ‖x (n+1) - x n‖) := by
              intro E _ _ Z x t Δ κ lam hHn hP hN hne
              obtain ⟨z0, hz0⟩ := hne
              have step : ∀ n, ∀ z ∈ Z, ⟪z - x n, x 0 - x n⟫_ℝ ≤ 0 →
                  ⟪x (n+1) - x n, x 0 - x n⟫_ℝ ≤ 0 ∧ ⟪z - x (n+1), x 0 - x (n+1)⟫_ℝ ≤ 0 ∧
                  (0 < Δ n → ⟪x (n+1) - x n, t n⟫_ℝ ≤ -Δ n) := by
                intro n z hz hzn
                have hpos := hP n
                have hneg := hN n
                by_cases hD : 0 < Δ n
                · obtain ⟨hXi, hx⟩ := hpos hD
                  have hV := hHn n z hz
                  set a := x 0 - x n with ha
                  set u := z - x n with hu
                  have hd : x (n+1) - x n = (1 - κ n) • a - lam n • t n := by rw [hx, ha]; module
                  have h0 : x 0 - x (n+1) = κ n • a + lam n • t n := by rw [hx, ha]; module
                  have hz1 : z - x (n+1) = u - (1 - κ n) • a + lam n • t n := by rw [hx, ha, hu]; module
                  have e1 : ⟪x (n+1) - x n, a⟫_ℝ = (1 - κ n) * ‖a‖^2 - lam n * ⟪a, t n⟫_ℝ := by
                    rw [hd]
                    simp only [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
                    rw [real_inner_comm (t n) a]
                  have e2 : ⟪z - x (n+1), x 0 - x (n+1)⟫_ℝ = κ n * ⟪u, a⟫_ℝ + lam n * ⟪u, t n⟫_ℝ
                      - (1 - κ n) * κ n * ‖a‖^2 - (1 - 2 * κ n) * lam n * ⟪a, t n⟫_ℝ + lam n ^ 2 * ‖t n‖^2 := by
                    rw [hz1, h0]
                    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_smul_left,
                      inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
                    rw [real_inner_comm (t n) a]
                    ring
                  have e3 : ⟪x (n+1) - x n, t n⟫_ℝ = (1 - κ n) * ⟪a, t n⟫_ℝ - lam n * ‖t n‖^2 := by
                    rw [hd]
                    simp only [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
                  have hcs : ⟪a, t n⟫_ℝ ^ 2 ≤ ‖a‖^2 * ‖t n‖^2 := by
                    have h1 := abs_real_inner_le_norm a (t n)
                    have h2 : |⟪a, t n⟫_ℝ| ^ 2 ≤ (‖a‖ * ‖t n‖) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) h1 2
                    rw [sq_abs] at h2; exact h2.trans_eq (mul_pow _ _ _)
                  have hτ : 0 < ‖t n‖^2 := by
                    rcases (sq_nonneg ‖t n‖).lt_or_eq with h | h
                    · exact h
                    · exfalso
                      have : t n = 0 := by
                        have : ‖t n‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h.symm
                        exact norm_eq_zero.mp this
                      rw [this, inner_zero_right] at hV; linarith

                  unfold Xi at hXi
                  split_ifs at hXi with h1 h2
                  · simp only [Prod.mk.injEq] at hXi
                    obtain ⟨hk, hl⟩ := hXi
                    -- parallel case
                    have hpar : ‖t n‖^2 * ⟪u, a⟫_ℝ = ⟪a, t n⟫_ℝ * ⟪u, t n⟫_ℝ := by
                      have hw : ‖(‖t n‖^2) • a - ⟪a, t n⟫_ℝ • t n‖^2 = 0 := by
                        rw [@norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
                          mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
                        simp only [RCLike.conj_to_real]
                        linear_combination (‖t n‖^2) * h1
                      have hw' : (‖t n‖^2) • a - ⟪a, t n⟫_ℝ • t n = 0 := by
                        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hw
                        exact norm_eq_zero.mp this
                      have := congrArg (fun w => ⟪u, w⟫_ℝ) hw'
                      simp only [inner_sub_right, inner_smul_right, inner_zero_right] at this
                      linarith
                    have hχ : 0 ≤ ⟪a, t n⟫_ℝ := by
                      by_contra hc; push_neg at hc
                      have h5 : 0 < ⟪a, t n⟫_ℝ * ⟪u, t n⟫_ℝ := mul_pos_of_neg_of_neg hc (by linarith)
                      have h6 := mul_nonpos_of_nonneg_of_nonpos hτ.le hzn
                      linarith
                    have hlnn : 0 ≤ Δ n / ‖t n‖^2 := by positivity
                    refine ⟨?_, ?_, ?_⟩
                    · rw [e1, hk, hl]
                      have h7 := mul_nonneg hlnn hχ
                      have : (1 - 1) * ‖a‖ ^ 2 - Δ n / ‖t n‖ ^ 2 * ⟪a, t n⟫_ℝ = -(Δ n / ‖t n‖ ^ 2 * ⟪a, t n⟫_ℝ) := by ring
                      linarith
                    · rw [e2, hk, hl]
                      have hid : ∀ (L Dl ta ch U V s : ℝ), L * ta = Dl → ta * U = ch * V →
                          ta * (1 * U + L * V - (1 - 1) * 1 * s - (1 - 2 * 1) * L * ch
                            + L ^ 2 * ta) = (ch + Dl) * (V + Dl) := by
                        intro L Dl ta ch U V s hL hp
                        subst hL
                        linear_combination hp
                      have h8 := hid (Δ n / ‖t n‖^2) (Δ n) (‖t n‖^2) ⟪a, t n⟫_ℝ ⟪u, a⟫_ℝ ⟪u, t n⟫_ℝ (‖a‖^2)
                        (div_mul_cancel₀ _ hτ.ne') hpar
                      have h9 : (⟪a, t n⟫_ℝ + Δ n) * (⟪u, t n⟫_ℝ + Δ n) ≤ 0 :=
                        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
                      by_contra hc; push_neg at hc
                      have := mul_pos hτ hc
                      linarith
                    · intro _; rw [e3, hk, hl]
                      have : (1 - 1) * ⟪a, t n⟫_ℝ - Δ n / ‖t n‖ ^ 2 * ‖t n‖ ^ 2 = - Δ n := by
                        rw [div_mul_cancel₀ _ hτ.ne']; ring
                      linarith
                  · simp only [Prod.mk.injEq] at hXi
                    obtain ⟨hk, hl⟩ := hXi
                    have hρ : 0 < ‖t n‖ ^ 2 * ‖a‖ ^ 2 - ⟪a, t n⟫_ℝ ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
                    have hχ : 0 < ⟪a, t n⟫_ℝ := by
                      by_contra hc; push_neg at hc
                      have := mul_nonpos_of_nonpos_of_nonneg hc hD.le
                      linarith
                    have hLt : lam n * ‖t n‖ ^ 2 = Δ n + ⟪a, t n⟫_ℝ := by rw [hl]; exact div_mul_cancel₀ _ hτ.ne'
                    have hLn : 0 ≤ lam n := by rw [hl]; positivity
                    refine ⟨?_, ?_, ?_⟩
                    · rw [e1, hk]
                      by_contra hc; push_neg at hc
                      have h10 := mul_pos hτ hc
                      have : ‖t n‖ ^ 2 * ((1 - 0) * ‖a‖ ^ 2 - lam n * ⟪a, t n⟫_ℝ)
                          = (‖t n‖ ^ 2 * ‖a‖ ^ 2 - ⟪a, t n⟫_ℝ ^ 2) - ⟪a, t n⟫_ℝ * Δ n := by
                        linear_combination (-⟪a, t n⟫_ℝ) * hLt
                      linarith
                    · rw [e2, hk]
                      have : 0 * ⟪u, a⟫_ℝ + lam n * ⟪u, t n⟫_ℝ - (1 - 0) * 0 * ‖a‖ ^ 2 -
                          (1 - 2 * 0) * lam n * ⟪a, t n⟫_ℝ + lam n ^ 2 * ‖t n‖ ^ 2
                          = lam n * (⟪u, t n⟫_ℝ + Δ n) := by
                        linear_combination (lam n) * hLt
                      rw [this]
                      exact mul_nonpos_of_nonneg_of_nonpos hLn (by linarith)
                    · intro _; rw [e3, hk]; linarith
                  · simp only [Prod.mk.injEq] at hXi
                    obtain ⟨hk, hl⟩ := hXi
                    push_neg at h2
                    have hρ : 0 < ‖t n‖ ^ 2 * ‖a‖ ^ 2 - ⟪a, t n⟫_ℝ ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
                    set D := Δ n / (‖t n‖ ^ 2 * ‖a‖ ^ 2 - ⟪a, t n⟫_ℝ ^ 2) with hDdef
                    have hDr : D * (‖t n‖ ^ 2 * ‖a‖ ^ 2 - ⟪a, t n⟫_ℝ ^ 2) = Δ n := div_mul_cancel₀ _ hρ.ne'
                    have hk' : κ n = 1 - ⟪a, t n⟫_ℝ * D := by rw [hk, hDdef]; ring
                    have hl' : lam n = ‖a‖ ^ 2 * D := by rw [hl, hDdef]; ring
                    have hDpos : 0 < D := div_pos hD hρ
                    have hκ : 0 ≤ κ n := by
                      rw [hk]; rw [sub_nonneg, div_le_one hρ]; linarith
                    have hlm : 0 ≤ lam n := by rw [hl']; positivity
                    refine ⟨?_, ?_, ?_⟩
                    · rw [e1, hk', hl']; ring_nf; exact le_refl _
                    · rw [e2]
                      have hUa : κ n * ⟪u, a⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ hzn
                      have hUt : lam n * ⟪u, t n⟫_ℝ ≤ lam n * (-Δ n) := mul_le_mul_of_nonneg_left hV hlm
                      have : lam n * (-Δ n) - (1 - κ n) * κ n * ‖a‖ ^ 2 - (1 - 2 * κ n) * lam n * ⟪a, t n⟫_ℝ
                          + lam n ^ 2 * ‖t n‖ ^ 2 = 0 := by
                        rw [hk', hl']; linear_combination (‖a‖ ^ 2 * D) * hDr
                      linarith
                    · intro _; rw [e3, hk', hl']
                      linear_combination (-1) * hDr
                · push_neg at hD
                  have hx := hneg hD
                  rw [hx]
                  refine ⟨by rw [sub_self, inner_zero_left], hzn, fun h => absurd h (not_lt.mpr hD)⟩
              have hZ : ∀ n, ∀ z ∈ Z, ⟪z - x n, x 0 - x n⟫_ℝ ≤ 0 := by
                intro n
                induction n with
                | zero => intro z _; rw [sub_self, inner_zero_right]
                | succ n ih => intro z hz; exact (step n z hz (ih z hz)).2.1
              have hA : ∀ n, ⟪x (n+1) - x n, x 0 - x n⟫_ℝ ≤ 0 := fun n => (step n z0 hz0 (hZ n z0 hz0)).1
              have hgrow : ∀ n, ‖x n - x 0‖^2 + ‖x (n+1) - x n‖^2 ≤ ‖x (n+1) - x 0‖^2 := by
                intro n
                have e : x (n+1) - x 0 = (x (n+1) - x n) - (x 0 - x n) := by abel
                have e' : ‖x n - x 0‖ = ‖x 0 - x n‖ := norm_sub_rev _ _
                rw [e', e, norm_sub_sq_real (x (n+1) - x n) (x 0 - x n)]; linarith [hA n]
              have hbd : ∀ n, ∀ z ∈ Z, ‖x n - x 0‖ ≤ ‖z - x 0‖ := by
                intro n z hz
                have h := hZ n z hz
                have e : z - x 0 = (z - x n) - (x 0 - x n) := by abel
                have e' : ‖x n - x 0‖ = ‖x 0 - x n‖ := norm_sub_rev _ _
                have h2 : ‖x n - x 0‖^2 ≤ ‖z - x 0‖^2 := by
                  rw [e', e, norm_sub_sq_real (z - x n) (x 0 - x n)]; linarith [sq_nonneg ‖z - x n‖]
                exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
              have hpart : ∀ N, ∑ n ∈ Finset.range N, ‖x (n+1) - x n‖^2 ≤ ‖x N - x 0‖^2 := by
                intro N
                induction N with
                | zero => simp
                | succ N ih => rw [Finset.sum_range_succ]; linarith [hgrow N]
              have hsum : Summable (fun n => ‖x (n+1) - x n‖^2) := by
                apply summable_of_sum_range_le (c := ‖z0 - x 0‖^2) (fun n => sq_nonneg _)
                intro N
                have := hbd N z0 hz0
                have h3 : ‖x N - x 0‖^2 ≤ ‖z0 - x 0‖^2 := pow_le_pow_left₀ (norm_nonneg _) this 2
                linarith [hpart N]
              have hΔle : ∀ n, Δ n ≤ ‖t n‖ * ‖x (n+1) - x n‖ := by
                intro n
                by_cases hD : 0 < Δ n
                · have h := (step n z0 hz0 (hZ n z0 hz0)).2.2 hD
                  have h2 := real_inner_le_norm (x (n+1) - x n) (t n)
                  have h3 : -⟪x (n+1) - x n, t n⟫_ℝ ≤ ‖x (n+1) - x n‖ * ‖t n‖ := by
                    have := real_inner_le_norm (-(x (n+1) - x n)) (t n)
                    rwa [inner_neg_left, norm_neg] at this
                  rw [mul_comm]; linarith
                · push_neg at hD
                  have := mul_nonneg (norm_nonneg (t n)) (norm_nonneg (x (n+1) - x n)); linarith
              exact ⟨hgrow, hZ, hbd, hsum, hΔle⟩
            set Z := zer (saddleOp prob) with hZdef
            have hip : ∀ X Y : XSpace H G, ⟪X, Y⟫_ℝ = ⟪pX X, pX Y⟫_ℝ + ⟪pY X, pY Y⟫_ℝ + ⟪pZ X, pZ Y⟫_ℝ
                + ⟪pV X, pV Y⟫_ℝ := by
              intro X Y
              simp only [WithLp.prod_inner_apply, pX, pY, pZ, pV]; ring
            have hsX : ∀ X Y : XSpace H G, pX (X - Y) = pX X - pX Y := fun X Y => rfl
            have hsY : ∀ X Y : XSpace H G, pY (X - Y) = pY X - pY Y := fun X Y => rfl
            have hsZ : ∀ X Y : XSpace H G, pZ (X - Y) = pZ X - pZ Y := fun X Y => rfl
            have hsV : ∀ X Y : XSpace H G, pV (X - Y) = pV X - pV Y := fun X Y => rfl
            have haX : ∀ X Y : XSpace H G, pX (X + Y) = pX X + pX Y := fun X Y => rfl
            have haY : ∀ X Y : XSpace H G, pY (X + Y) = pY X + pY Y := fun X Y => rfl
            have haZ : ∀ X Y : XSpace H G, pZ (X + Y) = pZ X + pZ Y := fun X Y => rfl
            have haV : ∀ X Y : XSpace H G, pV (X + Y) = pV X + pV Y := fun X Y => rfl
            have hCX : ∀ X : XSpace H G, ∀ i, pX (opC prob X) i = prob.C i (pX X i) := fun X i => rfl
            have hCY : ∀ X : XSpace H G, ∀ k, pY (opC prob X) k = prob.Bc k (pY X k) := fun X k => rfl
            have hCZ : ∀ X : XSpace H G, ∀ k, pZ (opC prob X) k = prob.Dc k (pZ X k) := fun X k => rfl
            have hCV : ∀ X : XSpace H G, pV (opC prob X) = 0 := fun X => rfl
            obtain ⟨hA, hB, hD, hR⟩ := hprob
            have hαpos : 0 < α := by
              rcases hα.1 with (⟨i, hi⟩ | ⟨k, hk⟩) | ⟨k, hk⟩
              · rw [← hi]; exact (hA i).2.1
              · rw [← hk]; exact (hB k).2.1
              · rw [← hk]; exact (hD k).2.1
            -- cocoercivity of opC
            have hcoc : ∀ X Y : XSpace H G, α * ‖opC prob X - opC prob Y‖ ^ 2 ≤
                ⟪X - Y, opC prob X - opC prob Y⟫_ℝ := by
              intro X Y
              rw [← real_inner_self_eq_norm_sq, hip, hip]
              simp only [hsX, hsY, hsZ, hsV, hCV, sub_zero, inner_zero_right, PiLp.inner_apply,
                PiLp.sub_apply, hCX, hCY, hCZ, add_zero, Finset.mul_sum, mul_add]
              have h1 : ∀ i, α * ⟪prob.C i (pX X i) - prob.C i (pX Y i), prob.C i (pX X i) - prob.C i (pX Y i)⟫_ℝ
                  ≤ ⟪pX X i - pX Y i, prob.C i (pX X i) - prob.C i (pX Y i)⟫_ℝ := by
                intro i
                rw [real_inner_self_eq_norm_sq, real_inner_comm]
                have := (hA i).2.2.1 (pX X i) (pX Y i)
                have hle : α ≤ prob.αc i := hα.2 (Or.inl (Or.inl ⟨i, rfl⟩))
                exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) this
              have h2 : ∀ k, α * ⟪prob.Bc k (pY X k) - prob.Bc k (pY Y k), prob.Bc k (pY X k) - prob.Bc k (pY Y k)⟫_ℝ
                  ≤ ⟪pY X k - pY Y k, prob.Bc k (pY X k) - prob.Bc k (pY Y k)⟫_ℝ := by
                intro k
                rw [real_inner_self_eq_norm_sq, real_inner_comm]
                have := (hB k).2.2.1 (pY X k) (pY Y k)
                have hle : α ≤ prob.βc k := hα.2 (Or.inl (Or.inr ⟨k, rfl⟩))
                exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) this
              have h3 : ∀ k, α * ⟪prob.Dc k (pZ X k) - prob.Dc k (pZ Y k), prob.Dc k (pZ X k) - prob.Dc k (pZ Y k)⟫_ℝ
                  ≤ ⟪pZ X k - pZ Y k, prob.Dc k (pZ X k) - prob.Dc k (pZ Y k)⟫_ℝ := by
                intro k
                rw [real_inner_self_eq_norm_sq, real_inner_comm]
                have := (hD k).2.2.1 (pZ X k) (pZ Y k)
                have hle : α ≤ prob.δc k := hα.2 (Or.inr ⟨k, rfl⟩)
                exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) this
              gcongr ?_ + ?_ + ?_
              · exact Finset.sum_le_sum fun i _ => h1 i
              · exact Finset.sum_le_sum fun i _ => h2 i
              · exact Finset.sum_le_sum fun i _ => h3 i
            have hSM : ∀ Y W : XSpace H G, W ∈ saddleOp prob Y → W - opC prob Y ∈ opM prob Y := by
              intro Y W hW
              obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
              refine ⟨fun i => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
              · obtain ⟨a, ha, hWa⟩ := hW1 i
                refine ⟨a, ha, ?_⟩
                rw [hsX, PiLp.sub_apply, hCX, hWa]; abel
              · obtain ⟨a, ha, hWa⟩ := hW2 k
                refine ⟨a, ha, ?_⟩
                rw [hsY, PiLp.sub_apply, hCY, hWa]; abel
              · obtain ⟨a, ha, hWa⟩ := hW3 k
                refine ⟨a, ha, ?_⟩
                rw [hsZ, PiLp.sub_apply, hCZ, hWa]; abel
              · rw [hsV, hCV, sub_zero, hW4 k]
            have hMS : ∀ Y W : XSpace H G, W ∈ opM prob Y → W + opC prob Y ∈ saddleOp prob Y := by
              intro Y W hW
              obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
              refine ⟨fun i => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
              · obtain ⟨a, ha, hWa⟩ := hW1 i
                refine ⟨a, ha, ?_⟩
                rw [haX, PiLp.add_apply, hCX, hWa]; abel
              · obtain ⟨a, ha, hWa⟩ := hW2 k
                refine ⟨a, ha, ?_⟩
                rw [haY, PiLp.add_apply, hCY, hWa]; abel
              · obtain ⟨a, ha, hWa⟩ := hW3 k
                refine ⟨a, ha, ?_⟩
                rw [haZ, PiLp.add_apply, hCZ, hWa]; abel
              · rw [haV, hCV, add_zero, hW4 k]
            have hmonM : ∀ P W Y V : XSpace H G, W ∈ opM prob P → V ∈ opM prob Y →
                0 ≤ ⟪P - Y, W - V⟫_ℝ := by
              intro P W Y V hW hV
              obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
              obtain ⟨hZ1, hZ2, hZ3, hZ4⟩ := hV
              choose a ha hWa using hW1
              choose b hb hWb using hW2
              choose d hd hWd using hW3
              choose a' ha' hZa using hZ1
              choose b' hb' hZb using hZ2
              choose d' hd' hZd using hZ3
              rw [hip]
              simp only [hsX, hsY, hsZ, hsV, PiLp.inner_apply, PiLp.sub_apply]
              have eX : ∀ i, pX W i - pX V i = (a i - a' i) + (prob.Q i (pX P i) - prob.Q i (pX Y i))
                  + (prob.R (pX P) i - prob.R (pX Y) i) + ∑ k, (ContinuousLinearMap.adjoint (prob.L k i)) (pV P k - pV Y k) := by
                intro i
                rw [hWa i, hZa i]
                simp only [Problem.Ladj, map_sub, Finset.sum_sub_distrib]
                abel
              have eY : ∀ k, pY W k - pY V k = (b k - b' k) + (prob.Bl k (pY P k) - prob.Bl k (pY Y k))
                  - (pV P k - pV Y k) := by
                intro k
                rw [hWb k, hZb k]; abel
              have eZ : ∀ k, pZ W k - pZ V k = (d k - d' k) + (prob.Dl k (pZ P k) - prob.Dl k (pZ Y k))
                  - (pV P k - pV Y k) := by
                intro k
                rw [hWd k, hZd k]; abel
              have eV : ∀ k, pV W k - pV V k = (pY P k - pY Y k) + (pZ P k - pZ Y k) - ∑ j, prob.L k j (pX P j - pX Y j) := by
                intro k
                rw [hW4 k, hZ4 k]
                simp only [Problem.Lx, map_sub, Finset.sum_sub_distrib]
                abel
              simp only [eX, eY, eZ, eV]
              have tX : ∀ i, ⟪pX P i - pX Y i, (a i - a' i) + (prob.Q i (pX P i) - prob.Q i (pX Y i))
                  + (prob.R (pX P) i - prob.R (pX Y) i) + ∑ k, (ContinuousLinearMap.adjoint (prob.L k i)) (pV P k - pV Y k)⟫_ℝ
                  = ⟪pX P i - pX Y i, a i - a' i⟫_ℝ + ⟪pX P i - pX Y i, prob.Q i (pX P i) - prob.Q i (pX Y i)⟫_ℝ
                    + ⟪pX P i - pX Y i, prob.R (pX P) i - prob.R (pX Y) i⟫_ℝ
                    + ∑ k, ⟪prob.L k i (pX P i - pX Y i), pV P k - pV Y k⟫_ℝ := by
                intro i; rw [inner_add_right, inner_add_right, inner_add_right, inner_sum]
                simp only [ContinuousLinearMap.adjoint_inner_right]
              have tY : ∀ k, ⟪pY P k - pY Y k, (b k - b' k) + (prob.Bl k (pY P k) - prob.Bl k (pY Y k))
                  - (pV P k - pV Y k)⟫_ℝ = ⟪pY P k - pY Y k, b k - b' k⟫_ℝ
                    + ⟪pY P k - pY Y k, prob.Bl k (pY P k) - prob.Bl k (pY Y k)⟫_ℝ
                    - ⟪pY P k - pY Y k, pV P k - pV Y k⟫_ℝ := by
                intro k; rw [inner_sub_right, inner_add_right]
              have tZ : ∀ k, ⟪pZ P k - pZ Y k, (d k - d' k) + (prob.Dl k (pZ P k) - prob.Dl k (pZ Y k))
                  - (pV P k - pV Y k)⟫_ℝ = ⟪pZ P k - pZ Y k, d k - d' k⟫_ℝ
                    + ⟪pZ P k - pZ Y k, prob.Dl k (pZ P k) - prob.Dl k (pZ Y k)⟫_ℝ
                    - ⟪pZ P k - pZ Y k, pV P k - pV Y k⟫_ℝ := by
                intro k; rw [inner_sub_right, inner_add_right]
              have tV : ∀ k, ⟪pV P k - pV Y k, (pY P k - pY Y k) + (pZ P k - pZ Y k)
                  - ∑ j, prob.L k j (pX P j - pX Y j)⟫_ℝ = ⟪pV P k - pV Y k, pY P k - pY Y k⟫_ℝ
                    + ⟪pV P k - pV Y k, pZ P k - pZ Y k⟫_ℝ
                    - ∑ j, ⟪pV P k - pV Y k, prob.L k j (pX P j - pX Y j)⟫_ℝ := by
                intro k; rw [inner_sub_right, inner_add_right, inner_sum]
              rw [Finset.sum_congr rfl (fun i _ => tX i), Finset.sum_congr rfl (fun k _ => tY k),
                Finset.sum_congr rfl (fun k _ => tZ k), Finset.sum_congr rfl (fun k _ => tV k)]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have mA : ∀ i, 0 ≤ ⟪pX P i - pX Y i, a i - a' i⟫_ℝ := fun i =>
                (hA i).1.1 _ _ _ _ (ha i) (ha' i)
              have mB : ∀ k, 0 ≤ ⟪pY P k - pY Y k, b k - b' k⟫_ℝ := fun k =>
                (hB k).1.1 _ _ _ _ (hb k) (hb' k)
              have mD : ∀ k, 0 ≤ ⟪pZ P k - pZ Y k, d k - d' k⟫_ℝ := fun k =>
                (hD k).1.1 _ _ _ _ (hd k) (hd' k)
              have mQ : ∀ i, 0 ≤ ⟪pX P i - pX Y i, prob.Q i (pX P i) - prob.Q i (pX Y i)⟫_ℝ := fun i =>
                (hA i).2.2.2.1 _ _
              have mBl : ∀ k, 0 ≤ ⟪pY P k - pY Y k, prob.Bl k (pY P k) - prob.Bl k (pY Y k)⟫_ℝ := fun k =>
                (hB k).2.2.2.1 _ _
              have mDl : ∀ k, 0 ≤ ⟪pZ P k - pZ Y k, prob.Dl k (pZ P k) - prob.Dl k (pZ Y k)⟫_ℝ := fun k =>
                (hD k).2.2.2.1 _ _
              have mR : 0 ≤ ∑ i, ⟪pX P i - pX Y i, prob.R (pX P) i - prob.R (pX Y) i⟫_ℝ := by
                have := hR.1 (pX P) (pX Y)
                simpa only [PiLp.inner_apply, PiLp.sub_apply] using this
              have skew : ∑ i, ∑ k, ⟪prob.L k i (pX P i - pX Y i), pV P k - pV Y k⟫_ℝ =
                  ∑ k, ∑ j, ⟪pV P k - pV Y k, prob.L k j (pX P j - pX Y j)⟫_ℝ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => real_inner_comm _ _
              have sy : ∑ k, ⟪pV P k - pV Y k, pY P k - pY Y k⟫_ℝ = ∑ k, ⟪pY P k - pY Y k, pV P k - pV Y k⟫_ℝ :=
                Finset.sum_congr rfl fun k _ => real_inner_comm _ _
              have sz : ∑ k, ⟪pV P k - pV Y k, pZ P k - pZ Y k⟫_ℝ = ∑ k, ⟪pZ P k - pZ Y k, pV P k - pV Y k⟫_ℝ :=
                Finset.sum_congr rfl fun k _ => real_inner_comm _ _
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mA i
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mB i
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mD i
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mQ i
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mBl i
              have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mDl i
              linarith
            have hmon : ∀ P W Z : XSpace H G, W ∈ opM prob P → Z ∈ zer (saddleOp prob) →
                0 ≤ ⟪P - Z, W + opC prob Z⟫_ℝ := by
              intro P W Z hW hZ
              have h := hmonM P W Z (0 - opC prob Z) hW (hSM Z 0 hZ)
              rwa [zero_sub, sub_neg_eq_add] at h
            have hHn : ∀ n, ∀ z ∈ Z, ⟪z - x n, t n⟫_ℝ ≤ -Δ n := by
              intro n z hz
              obtain ⟨hps, htn, hΔ, -, -⟩ := hrun n
              set D := opC prob (q n) - opC prob z with hDd
              have h1 := hmon (p n) (ps n) z hps hz
              have h2 := hcoc (q n) z
              have h3 : -(‖p n - q n‖ * ‖D‖) ≤ ⟪p n - q n, D⟫_ℝ := by
                have := real_inner_le_norm (-(p n - q n)) D
                rw [inner_neg_left, norm_neg] at this; linarith
              have e1 : ⟪p n - z, t n⟫_ℝ = ⟪p n - z, ps n + opC prob z⟫_ℝ + ⟪p n - q n, D⟫_ℝ + ⟪q n - z, D⟫_ℝ := by
                have ht' : t n = (ps n + opC prob z) + D := by rw [htn, hDd]; abel
                have e1b : ⟪p n - z, D⟫_ℝ = ⟪p n - q n, D⟫_ℝ + ⟪q n - z, D⟫_ℝ := by
                  rw [← inner_add_left]; congr 1; abel
                rw [ht', inner_add_right, e1b, add_assoc]
              have e2 : ⟪z - x n, t n⟫_ℝ = -⟪x n - p n, t n⟫_ℝ - ⟪p n - z, t n⟫_ℝ := by
                rw [← inner_neg_left, ← inner_sub_left]; congr 1; abel
              have h4 : -(4 * α)⁻¹ * ‖p n - q n‖ ^ 2 ≤ α * ‖D‖ ^ 2 - ‖p n - q n‖ * ‖D‖ := by
                have h5 : 0 ≤ (2 * α * ‖D‖ - ‖p n - q n‖) ^ 2 * (4 * α)⁻¹ := by positivity
                have h6 : (2 * α * ‖D‖ - ‖p n - q n‖) ^ 2 * (4 * α)⁻¹ =
                    α * ‖D‖ ^ 2 - ‖p n - q n‖ * ‖D‖ + (4 * α)⁻¹ * ‖p n - q n‖ ^ 2 := by
                  field_simp; ring
                linarith
              rw [e2, hΔ]
              linarith
            have hmonSg : ∀ Y1 W1 Y2 W2 : XSpace H G, W1 ∈ saddleOp prob Y1 → W2 ∈ saddleOp prob Y2 →
                0 ≤ ⟪Y1 - Y2, W1 - W2⟫_ℝ := by
              intro Y1 W1 Y2 W2 h1 h2
              have m := hmonM Y1 _ Y2 _ (hSM Y1 W1 h1) (hSM Y2 W2 h2)
              have c := hcoc Y1 Y2
              have c2 : 0 ≤ α * ‖opC prob Y1 - opC prob Y2‖ ^ 2 := by positivity
              have e : W1 - W2 = (W1 - opC prob Y1 - (W2 - opC prob Y2)) + (opC prob Y1 - opC prob Y2) := by abel
              rw [e, inner_add_right]; linarith only [m, c, c2]
            have hmonS : ∀ z ∈ Z, ∀ Y W : XSpace H G, W ∈ saddleOp prob Y → 0 ≤ ⟪Y - z, W⟫_ℝ := by
              intro z hz Y W hW
              have h := hmonSg Y W z 0 hW hz
              rwa [sub_zero] at h
            obtain ⟨hgrow, hZ, hbd, hsum, hΔle⟩ := haug Z x t Δ κ lam hHn (fun n => (hrun n).2.2.2.1)
              (fun n => (hrun n).2.2.2.2) hzer
            obtain ⟨z0, hz0⟩ := hzer
            have mintyH : ∀ {E : Type u_3} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
                (A : E → Set E), IsMaximalMonotone A → ∀ γ : ℝ, 0 < γ → ∀ w : E, ∃ x, γ⁻¹ • (w - x) ∈ A x := by
              intro E _ _ _ A hA γ hγ w
              classical
              have df : ∀ (w : E) (J : Finset (E × E)), (∀ p ∈ J, ∀ q ∈ J, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ) →
                  J.Nonempty → ∃ x, ∀ p ∈ J, 0 ≤ ⟪x - p.1, w - x - p.2⟫_ℝ := by
                intro w J hmono hJne
                let y : J → E := fun j => j.1.1
                let u : J → E := fun j => j.1.2
                let h : E → J → ℝ := fun x j => -⟪x - y j, w - x - u j⟫_ℝ
                let f : E → (J → ℝ) → ℝ := fun x μ => ∑ j, μ j * h x j
                obtain ⟨p0, hp0⟩ := hJne
                have kX : IsCompact (convexHull ℝ (Set.range y)) := (Set.finite_range y).isCompact_convexHull ℝ
                have neX : (convexHull ℝ (Set.range y)).Nonempty :=
                  ⟨y ⟨p0, hp0⟩, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
                have hconv : ∀ j x x' (a : ℝ), h (a • x + (1 - a) • x') j + a * (1 - a) * ‖x - x'‖ ^ 2
                    = a * h x j + (1 - a) * h x' j := by
                  intro j x x' a
                  simp only [h]
                  rw [← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
                    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
                  rw [real_inner_comm x x']
                  ring
                have hfy : ∀ μ ∈ stdSimplex ℝ J, LowerSemicontinuousOn (fun x => f x μ) (convexHull ℝ (Set.range y)) := by
                  intro μ _
                  refine (Continuous.lowerSemicontinuous ?_).lowerSemicontinuousOn _
                  simp only [f, h]
                  fun_prop
                have hfy' : ∀ μ ∈ stdSimplex ℝ J, QuasiconvexOn ℝ (convexHull ℝ (Set.range y)) (fun x => f x μ) := by
                  intro μ hμ
                  apply ConvexOn.quasiconvexOn
                  refine ⟨convex_convexHull ℝ _, fun x _ x' _ a b ha hb hab => ?_⟩
                  have hb' : b = 1 - a := by linarith
                  subst hb'
                  simp only [f, smul_eq_mul, Finset.mul_sum]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun j _ => ?_
                  have := hconv j x x' a
                  have h0 : 0 ≤ μ j * (a * (1 - a) * ‖x - x'‖ ^ 2) := mul_nonneg (hμ.1 j) (by positivity)
                  have e : μ j * h (a • x + (1 - a) • x') j = a * (μ j * h x j) + (1 - a) * (μ j * h x' j)
                      - μ j * (a * (1 - a) * ‖x - x'‖ ^ 2) := by
                    rw [show a * (μ j * h x j) + (1 - a) * (μ j * h x' j) = μ j * (a * h x j + (1 - a) * h x' j) by ring,
                      ← this]; ring
                  linarith
                have hfx : ∀ x ∈ convexHull ℝ (Set.range y), UpperSemicontinuousOn (fun μ => f x μ) (stdSimplex ℝ J) := by
                  intro x _
                  refine (Continuous.upperSemicontinuous ?_).upperSemicontinuousOn _
                  simp only [f]
                  fun_prop
                have hfx' : ∀ x ∈ convexHull ℝ (Set.range y), QuasiconcaveOn ℝ (stdSimplex ℝ J) (fun μ => f x μ) := by
                  intro x _
                  apply ConcaveOn.quasiconcaveOn
                  refine ⟨convex_stdSimplex ℝ J, fun μ _ ν _ a b _ _ _ => ?_⟩
                  apply le_of_eq
                  simp only [f, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
                    Finset.mul_sum, mul_assoc]
                obtain ⟨a, haX, b, hbY, hsad⟩ := Sion.exists_isSaddlePointOn neX (convex_convexHull ℝ _) kX hfy hfy'
                  (convex_stdSimplex ℝ J) ⟨_, single_mem_stdSimplex ℝ ⟨p0, hp0⟩⟩ (isCompact_stdSimplex ℝ J) hfx hfx'
                set xb : E := ∑ j, b j • y j with hxb
                have hxbX : xb ∈ convexHull ℝ (Set.range y) :=
                  (convex_convexHull ℝ _).sum_mem (fun j _ => hbY.1 j) hbY.2
                    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
                have hb1 : ∑ j, b j = 1 := hbY.2
                have hfb : f xb b ≤ 0 := by
                  have e1 : ∀ j, xb - y j = ∑ k, b k • (y k - y j) := by
                    intro j
                    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb1, one_smul, hxb]
                  have e2 : ∑ j, b j * ⟪xb - y j, w - xb⟫_ℝ = 0 := by
                    have : ∑ j, b j • (xb - y j) = 0 := by
                      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb1, one_smul, hxb, sub_self]
                    have h2 := congrArg (fun z => ⟪z, w - xb⟫_ℝ) this
                    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at h2
                    exact h2
                  have e3 : ∑ j, b j * ⟪xb - y j, u j⟫_ℝ = ∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [e1 j, sum_inner, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [inner_smul_left, RCLike.conj_to_real]; ring
                  have e4 : ∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ = ∑ j, ∑ k, b k * b j * ⟪y j - y k, u k⟫_ℝ :=
                    Finset.sum_comm
                  have e5 : (∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ) + ∑ j, ∑ k, b k * b j * ⟪y j - y k, u k⟫_ℝ
                      = -∑ j, ∑ k, b j * b k * ⟪y k - y j, u k - u j⟫_ℝ := by
                    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have : y j - y k = -(y k - y j) := by abel
                    rw [this, inner_sub_right, inner_neg_left]; ring
                  have e6 : 0 ≤ ∑ j, ∑ k, b j * b k * ⟪y k - y j, u k - u j⟫_ℝ :=
                    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
                      mul_nonneg (mul_nonneg (hbY.1 j) (hbY.1 k)) (hmono k.1 k.2 j.1 j.2)
                  have e7 : f xb b = -(∑ j, b j * ⟪xb - y j, w - xb⟫_ℝ) + ∑ j, b j * ⟪xb - y j, u j⟫_ℝ := by
                    simp only [f, h, inner_sub_right, mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
                    ring
                  rw [e7, e2, e3]
                  linarith
                refine ⟨a, fun p hp => ?_⟩
                have := hsad xb hxbX (Pi.single ⟨p, hp⟩ 1) (single_mem_stdSimplex ℝ _)
                have hs : f a (Pi.single ⟨p, hp⟩ 1) = h a ⟨p, hp⟩ := by
                  simp only [f]
                  rw [Finset.sum_eq_single ⟨p, hp⟩]
                  · simp
                  · intro j _ hj; simp [hj]
                  · simp
                rw [hs] at this
                simp only [h] at this
                linarith
              obtain ⟨y0, v0, hv0⟩ : ∃ y v, v ∈ A y := by
                by_contra hcon
                push_neg at hcon
                have := hA.2 (fun z => {u | z = 0 ∧ u = 0}) (by
                  rintro a b u v ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; simp) (fun z u hu => absurd hu (hcon z u))
                have h0 : (0 : E) ∈ (fun z : E => {u : E | z = 0 ∧ u = 0}) 0 := ⟨rfl, rfl⟩
                rw [this] at h0
                exact hcon 0 0 h0
              let ι := {p : E × E // p.2 ∈ A p.1}
              let m : ι → E := fun i => (1/2 : ℝ) • (i.1.1 + (w - γ • i.1.2))
              let r : ι → ℝ := fun i => ‖w - γ • i.1.2 - i.1.1‖ / 2
              have hball : ∀ (i : ι) (x : E), 0 ≤ ⟪x - i.1.1, w - γ • i.1.2 - x⟫_ℝ ↔ ‖x - m i‖ ≤ r i := by
                intro i x
                have e : ‖x - m i‖ ^ 2 = r i ^ 2 - ⟪x - i.1.1, w - γ • i.1.2 - x⟫_ℝ := by
                  simp only [m, r, div_pow]
                  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
                    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
                  rw [real_inner_comm x i.1.1, real_inner_comm x w, real_inner_comm x i.1.2,
                    real_inner_comm i.1.1 w, real_inner_comm i.1.1 i.1.2, real_inner_comm w i.1.2]
                  ring
                have hr : 0 ≤ r i := by positivity
                rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, e]
                constructor <;> intro h <;> linarith
              let φ : E → WeakDual ℝ E := fun x => WeakDual.toStrongDual.symm (toDual ℝ E x)
              let D : ι → Set (WeakDual ℝ E) := fun i =>
                WeakDual.toStrongDual ⁻¹' Metric.closedBall (toDual ℝ E (m i)) (r i)
              have hD : ∀ i x, φ x ∈ D i ↔ ‖x - m i‖ ≤ r i := by
                intro i x
                simp only [D, φ, Set.mem_preimage, LinearEquiv.apply_symm_apply, Metric.mem_closedBall,
                  dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
              let i0 : ι := ⟨(y0, v0), hv0⟩
              have hK : IsCompact (D i0) := WeakDual.isCompact_closedBall _ _
              have hcl : ∀ i, IsClosed (D i) := fun i => (WeakDual.isCompact_closedBall _ _).isClosed
              have hfin : ∀ u : Finset ι, (D i0 ∩ ⋂ i ∈ u, D i).Nonempty := by
                intro u
                let g : ι → E × E := fun i => (i.1.1, γ • i.1.2)
                obtain ⟨x, hx⟩ := df w ((insert i0 u).image g) (by
                  intro p hp q hq
                  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
                  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
                  simp only [g, ← smul_sub, inner_smul_right]
                  exact mul_nonneg hγ.le (hA.1 _ _ _ _ i.2 j.2)) ⟨g i0, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
                have hxi : ∀ i ∈ insert i0 u, φ x ∈ D i := by
                  intro i hi
                  rw [hD, ← hball]
                  have := hx (g i) (Finset.mem_image_of_mem _ hi)
                  simp only [g] at this
                  convert this using 2; abel
                refine ⟨φ x, hxi i0 (Finset.mem_insert_self _ _), ?_⟩
                simp only [Set.mem_iInter]
                intro i hi
                exact hxi i (Finset.mem_insert_of_mem hi)
              obtain ⟨ψ, -, hψ⟩ := hK.inter_iInter_nonempty D hcl hfin
              set x := (toDual ℝ E).symm (WeakDual.toStrongDual ψ) with hxdef
              have hφx : φ x = ψ := by simp [φ, hxdef]
              have hxall : ∀ y v, v ∈ A y → 0 ≤ ⟪x - y, γ⁻¹ • (w - x) - v⟫_ℝ := by
                intro y v hv
                have h1 := Set.mem_iInter.mp hψ ⟨(y, v), hv⟩
                rw [← hφx, hD, ← hball] at h1
                have e : γ⁻¹ • (w - x) - v = γ⁻¹ • (w - γ • v - x) := by
                  have hh : γ⁻¹ • (γ • v) = v := by rw [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
                  rw [smul_sub, smul_sub, smul_sub, hh]; abel
                rw [e, inner_smul_right]
                exact mul_nonneg (inv_nonneg.mpr hγ.le) h1
              let A' : E → Set E := fun z => A z ∪ {u | z = x ∧ u = γ⁻¹ • (w - x)}
              have hA' : IsMonotoneOp A' := by
                rintro a b u v (hu | ⟨rfl, rfl⟩) (hv | ⟨rfl, rfl⟩)
                · exact hA.1 _ _ _ _ hu hv
                · have := hxall a u hu
                  have e1 : a - x = -(x - a) := by abel
                  have e2 : u - γ⁻¹ • (w - x) = -(γ⁻¹ • (w - x) - u) := by abel
                  rw [e1, e2, inner_neg_neg]; exact this
                · exact hxall b v hv
                · simp
              have := hA.2 A' hA' (fun z => Set.subset_union_left)
              refine ⟨x, ?_⟩
              have hm : γ⁻¹ • (w - x) ∈ A' x := Or.inr ⟨rfl, rfl⟩
              rwa [this] at hm
            have mintyG : ∀ {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
                (A : E → Set E), IsMaximalMonotone A → ∀ γ : ℝ, 0 < γ → ∀ w : E, ∃ x, γ⁻¹ • (w - x) ∈ A x := by
              intro E _ _ _ A hA γ hγ w
              classical
              have df : ∀ (w : E) (J : Finset (E × E)), (∀ p ∈ J, ∀ q ∈ J, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ) →
                  J.Nonempty → ∃ x, ∀ p ∈ J, 0 ≤ ⟪x - p.1, w - x - p.2⟫_ℝ := by
                intro w J hmono hJne
                let y : J → E := fun j => j.1.1
                let u : J → E := fun j => j.1.2
                let h : E → J → ℝ := fun x j => -⟪x - y j, w - x - u j⟫_ℝ
                let f : E → (J → ℝ) → ℝ := fun x μ => ∑ j, μ j * h x j
                obtain ⟨p0, hp0⟩ := hJne
                have kX : IsCompact (convexHull ℝ (Set.range y)) := (Set.finite_range y).isCompact_convexHull ℝ
                have neX : (convexHull ℝ (Set.range y)).Nonempty :=
                  ⟨y ⟨p0, hp0⟩, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
                have hconv : ∀ j x x' (a : ℝ), h (a • x + (1 - a) • x') j + a * (1 - a) * ‖x - x'‖ ^ 2
                    = a * h x j + (1 - a) * h x' j := by
                  intro j x x' a
                  simp only [h]
                  rw [← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
                    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
                  rw [real_inner_comm x x']
                  ring
                have hfy : ∀ μ ∈ stdSimplex ℝ J, LowerSemicontinuousOn (fun x => f x μ) (convexHull ℝ (Set.range y)) := by
                  intro μ _
                  refine (Continuous.lowerSemicontinuous ?_).lowerSemicontinuousOn _
                  simp only [f, h]
                  fun_prop
                have hfy' : ∀ μ ∈ stdSimplex ℝ J, QuasiconvexOn ℝ (convexHull ℝ (Set.range y)) (fun x => f x μ) := by
                  intro μ hμ
                  apply ConvexOn.quasiconvexOn
                  refine ⟨convex_convexHull ℝ _, fun x _ x' _ a b ha hb hab => ?_⟩
                  have hb' : b = 1 - a := by linarith
                  subst hb'
                  simp only [f, smul_eq_mul, Finset.mul_sum]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun j _ => ?_
                  have := hconv j x x' a
                  have h0 : 0 ≤ μ j * (a * (1 - a) * ‖x - x'‖ ^ 2) := mul_nonneg (hμ.1 j) (by positivity)
                  have e : μ j * h (a • x + (1 - a) • x') j = a * (μ j * h x j) + (1 - a) * (μ j * h x' j)
                      - μ j * (a * (1 - a) * ‖x - x'‖ ^ 2) := by
                    rw [show a * (μ j * h x j) + (1 - a) * (μ j * h x' j) = μ j * (a * h x j + (1 - a) * h x' j) by ring,
                      ← this]; ring
                  linarith
                have hfx : ∀ x ∈ convexHull ℝ (Set.range y), UpperSemicontinuousOn (fun μ => f x μ) (stdSimplex ℝ J) := by
                  intro x _
                  refine (Continuous.upperSemicontinuous ?_).upperSemicontinuousOn _
                  simp only [f]
                  fun_prop
                have hfx' : ∀ x ∈ convexHull ℝ (Set.range y), QuasiconcaveOn ℝ (stdSimplex ℝ J) (fun μ => f x μ) := by
                  intro x _
                  apply ConcaveOn.quasiconcaveOn
                  refine ⟨convex_stdSimplex ℝ J, fun μ _ ν _ a b _ _ _ => ?_⟩
                  apply le_of_eq
                  simp only [f, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
                    Finset.mul_sum, mul_assoc]
                obtain ⟨a, haX, b, hbY, hsad⟩ := Sion.exists_isSaddlePointOn neX (convex_convexHull ℝ _) kX hfy hfy'
                  (convex_stdSimplex ℝ J) ⟨_, single_mem_stdSimplex ℝ ⟨p0, hp0⟩⟩ (isCompact_stdSimplex ℝ J) hfx hfx'
                set xb : E := ∑ j, b j • y j with hxb
                have hxbX : xb ∈ convexHull ℝ (Set.range y) :=
                  (convex_convexHull ℝ _).sum_mem (fun j _ => hbY.1 j) hbY.2
                    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
                have hb1 : ∑ j, b j = 1 := hbY.2
                have hfb : f xb b ≤ 0 := by
                  have e1 : ∀ j, xb - y j = ∑ k, b k • (y k - y j) := by
                    intro j
                    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb1, one_smul, hxb]
                  have e2 : ∑ j, b j * ⟪xb - y j, w - xb⟫_ℝ = 0 := by
                    have : ∑ j, b j • (xb - y j) = 0 := by
                      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb1, one_smul, hxb, sub_self]
                    have h2 := congrArg (fun z => ⟪z, w - xb⟫_ℝ) this
                    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_zero_left] at h2
                    exact h2
                  have e3 : ∑ j, b j * ⟪xb - y j, u j⟫_ℝ = ∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [e1 j, sum_inner, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [inner_smul_left, RCLike.conj_to_real]; ring
                  have e4 : ∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ = ∑ j, ∑ k, b k * b j * ⟪y j - y k, u k⟫_ℝ :=
                    Finset.sum_comm
                  have e5 : (∑ j, ∑ k, b j * b k * ⟪y k - y j, u j⟫_ℝ) + ∑ j, ∑ k, b k * b j * ⟪y j - y k, u k⟫_ℝ
                      = -∑ j, ∑ k, b j * b k * ⟪y k - y j, u k - u j⟫_ℝ := by
                    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have : y j - y k = -(y k - y j) := by abel
                    rw [this, inner_sub_right, inner_neg_left]; ring
                  have e6 : 0 ≤ ∑ j, ∑ k, b j * b k * ⟪y k - y j, u k - u j⟫_ℝ :=
                    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
                      mul_nonneg (mul_nonneg (hbY.1 j) (hbY.1 k)) (hmono k.1 k.2 j.1 j.2)
                  have e7 : f xb b = -(∑ j, b j * ⟪xb - y j, w - xb⟫_ℝ) + ∑ j, b j * ⟪xb - y j, u j⟫_ℝ := by
                    simp only [f, h, inner_sub_right, mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
                    ring
                  rw [e7, e2, e3]
                  linarith
                refine ⟨a, fun p hp => ?_⟩
                have := hsad xb hxbX (Pi.single ⟨p, hp⟩ 1) (single_mem_stdSimplex ℝ _)
                have hs : f a (Pi.single ⟨p, hp⟩ 1) = h a ⟨p, hp⟩ := by
                  simp only [f]
                  rw [Finset.sum_eq_single ⟨p, hp⟩]
                  · simp
                  · intro j _ hj; simp [hj]
                  · simp
                rw [hs] at this
                simp only [h] at this
                linarith
              obtain ⟨y0, v0, hv0⟩ : ∃ y v, v ∈ A y := by
                by_contra hcon
                push_neg at hcon
                have := hA.2 (fun z => {u | z = 0 ∧ u = 0}) (by
                  rintro a b u v ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; simp) (fun z u hu => absurd hu (hcon z u))
                have h0 : (0 : E) ∈ (fun z : E => {u : E | z = 0 ∧ u = 0}) 0 := ⟨rfl, rfl⟩
                rw [this] at h0
                exact hcon 0 0 h0
              let ι := {p : E × E // p.2 ∈ A p.1}
              let m : ι → E := fun i => (1/2 : ℝ) • (i.1.1 + (w - γ • i.1.2))
              let r : ι → ℝ := fun i => ‖w - γ • i.1.2 - i.1.1‖ / 2
              have hball : ∀ (i : ι) (x : E), 0 ≤ ⟪x - i.1.1, w - γ • i.1.2 - x⟫_ℝ ↔ ‖x - m i‖ ≤ r i := by
                intro i x
                have e : ‖x - m i‖ ^ 2 = r i ^ 2 - ⟪x - i.1.1, w - γ • i.1.2 - x⟫_ℝ := by
                  simp only [m, r, div_pow]
                  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
                    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
                  rw [real_inner_comm x i.1.1, real_inner_comm x w, real_inner_comm x i.1.2,
                    real_inner_comm i.1.1 w, real_inner_comm i.1.1 i.1.2, real_inner_comm w i.1.2]
                  ring
                have hr : 0 ≤ r i := by positivity
                rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, e]
                constructor <;> intro h <;> linarith
              let φ : E → WeakDual ℝ E := fun x => WeakDual.toStrongDual.symm (toDual ℝ E x)
              let D : ι → Set (WeakDual ℝ E) := fun i =>
                WeakDual.toStrongDual ⁻¹' Metric.closedBall (toDual ℝ E (m i)) (r i)
              have hD : ∀ i x, φ x ∈ D i ↔ ‖x - m i‖ ≤ r i := by
                intro i x
                simp only [D, φ, Set.mem_preimage, LinearEquiv.apply_symm_apply, Metric.mem_closedBall,
                  dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
              let i0 : ι := ⟨(y0, v0), hv0⟩
              have hK : IsCompact (D i0) := WeakDual.isCompact_closedBall _ _
              have hcl : ∀ i, IsClosed (D i) := fun i => (WeakDual.isCompact_closedBall _ _).isClosed
              have hfin : ∀ u : Finset ι, (D i0 ∩ ⋂ i ∈ u, D i).Nonempty := by
                intro u
                let g : ι → E × E := fun i => (i.1.1, γ • i.1.2)
                obtain ⟨x, hx⟩ := df w ((insert i0 u).image g) (by
                  intro p hp q hq
                  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
                  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
                  simp only [g, ← smul_sub, inner_smul_right]
                  exact mul_nonneg hγ.le (hA.1 _ _ _ _ i.2 j.2)) ⟨g i0, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
                have hxi : ∀ i ∈ insert i0 u, φ x ∈ D i := by
                  intro i hi
                  rw [hD, ← hball]
                  have := hx (g i) (Finset.mem_image_of_mem _ hi)
                  simp only [g] at this
                  convert this using 2; abel
                refine ⟨φ x, hxi i0 (Finset.mem_insert_self _ _), ?_⟩
                simp only [Set.mem_iInter]
                intro i hi
                exact hxi i (Finset.mem_insert_of_mem hi)
              obtain ⟨ψ, -, hψ⟩ := hK.inter_iInter_nonempty D hcl hfin
              set x := (toDual ℝ E).symm (WeakDual.toStrongDual ψ) with hxdef
              have hφx : φ x = ψ := by simp [φ, hxdef]
              have hxall : ∀ y v, v ∈ A y → 0 ≤ ⟪x - y, γ⁻¹ • (w - x) - v⟫_ℝ := by
                intro y v hv
                have h1 := Set.mem_iInter.mp hψ ⟨(y, v), hv⟩
                rw [← hφx, hD, ← hball] at h1
                have e : γ⁻¹ • (w - x) - v = γ⁻¹ • (w - γ • v - x) := by
                  have hh : γ⁻¹ • (γ • v) = v := by rw [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
                  rw [smul_sub, smul_sub, smul_sub, hh]; abel
                rw [e, inner_smul_right]
                exact mul_nonneg (inv_nonneg.mpr hγ.le) h1
              let A' : E → Set E := fun z => A z ∪ {u | z = x ∧ u = γ⁻¹ • (w - x)}
              have hA' : IsMonotoneOp A' := by
                rintro a b u v (hu | ⟨rfl, rfl⟩) (hv | ⟨rfl, rfl⟩)
                · exact hA.1 _ _ _ _ hu hv
                · have := hxall a u hu
                  have e1 : a - x = -(x - a) := by abel
                  have e2 : u - γ⁻¹ • (w - x) = -(γ⁻¹ • (w - x) - u) := by abel
                  rw [e1, e2, inner_neg_neg]; exact this
                · exact hxall b v hv
                · simp
              have := hA.2 A' hA' (fun z => Set.subset_union_left)
              refine ⟨x, ?_⟩
              have hm : γ⁻¹ • (w - x) ∈ A' x := Or.inr ⟨rfl, rfl⟩
              rwa [this] at hm
            have hmax0 : ∀ X : XSpace H G, (∀ Y W, W ∈ saddleOp prob Y → 0 ≤ ⟪Y - X, W⟫_ℝ) →
                (0 : XSpace H G) ∈ saddleOp prob X := by
              intro X hX
              obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, Mx = ∑ i, |prob.αl i| + ∑ k, |prob.βl k| + ∑ k, |prob.δl k| + |prob.χ| := ⟨_, rfl⟩
              have s1 : 0 ≤ ∑ i, |prob.αl i| := Finset.sum_nonneg fun i _ => abs_nonneg _
              have s2 : 0 ≤ ∑ k, |prob.βl k| := Finset.sum_nonneg fun i _ => abs_nonneg _
              have s3 : 0 ≤ ∑ k, |prob.δl k| := Finset.sum_nonneg fun i _ => abs_nonneg _
              have s4 : 0 ≤ |prob.χ| := abs_nonneg _
              have hMx0 : 0 ≤ Mx := by rw [hMx]; linarith
              have hαl : ∀ i, prob.αl i ≤ Mx := by
                intro i
                have := (le_abs_self (prob.αl i)).trans (Finset.single_le_sum (f := fun i => |prob.αl i|)
                  (fun i _ => abs_nonneg _) (Finset.mem_univ i))
                rw [hMx]; linarith
              have hβl : ∀ k, prob.βl k ≤ Mx := by
                intro k
                have := (le_abs_self (prob.βl k)).trans (Finset.single_le_sum (f := fun k => |prob.βl k|)
                  (fun k _ => abs_nonneg _) (Finset.mem_univ k))
                rw [hMx]; linarith
              have hδl : ∀ k, prob.δl k ≤ Mx := by
                intro k
                have := (le_abs_self (prob.δl k)).trans (Finset.single_le_sum (f := fun k => |prob.δl k|)
                  (fun k _ => abs_nonneg _) (Finset.mem_univ k))
                rw [hMx]; linarith
              have hχ : prob.χ ≤ Mx := by
                have := le_abs_self prob.χ
                rw [hMx]; linarith
              obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / α + 2 * Mx + 1 := ⟨_, rfl⟩
              have hg0 : 0 < g := by
                rw [hg]; have h1 := one_div_pos.mpr hαpos; linarith only [h1, hMx0]
              obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = g⁻¹ := ⟨_, rfl⟩
              have hγ : 0 < γ := by rw [hγdef]; exact inv_pos.mpr hg0
              have hγinv : γ⁻¹ = g := by rw [hγdef, inv_inv]
              have cocb : ∀ ip nd nc β : ℝ, α ≤ β → 0 ≤ nd → 0 ≤ nc → ip ≤ nd * nc → β * nc ^ 2 ≤ ip →
                  ip ≤ 1 / α * nd ^ 2 := by
                intro ip nd nc β hab hnd hnc h1 h2
                have hβ : 0 < β := lt_of_lt_of_le hαpos hab
                have h3 : β * nc ≤ nd := by
                  rcases hnc.lt_or_eq with h | h
                  · have h4 : (β * nc) * nc ≤ nd * nc := by nlinarith [h2.trans h1]
                    exact le_of_mul_le_mul_right h4 h
                  · rw [← h]; simp [hnd]
                have h5 : α * nc ≤ nd := le_trans (mul_le_mul_of_nonneg_right hab hnc) h3
                have h6 : α * ip ≤ nd ^ 2 := by
                  have := mul_le_mul_of_nonneg_left h1 hαpos.le
                  have h7 : α * (nd * nc) = nd * (α * nc) := by ring
                  have h8 : nd * (α * nc) ≤ nd * nd := mul_le_mul_of_nonneg_left h5 hnd
                  nlinarith
                rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hαpos]; linarith
              have lipb : ∀ ip nd nq c : ℝ, c ≤ Mx → 0 ≤ nd → ip ≤ nd * nq → nq ≤ c * nd → ip ≤ Mx * nd ^ 2 := by
                intro ip nd nq c hc hnd h1 h2
                have h3 : nd * nq ≤ nd * (c * nd) := mul_le_mul_of_nonneg_left h2 hnd
                have h4 : nd * (c * nd) ≤ nd * (Mx * nd) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hc hnd) hnd
                have : nd * (Mx * nd) = Mx * nd ^ 2 := by ring
                linarith
              let wx : ∀ i, H i := fun i => pX X i - γ • (-prob.s i + prob.C i (pX X i) + prob.Q i (pX X i)
                + prob.R (pX X) i + prob.Ladj (pV X) i)
              choose yx hyx using fun i => mintyH (prob.A i) (hA i).1 γ hγ (wx i)
              let wy : ∀ k, G k := fun k => pY X k - γ • (prob.Bc k (pY X k) + prob.Bl k (pY X k) - pV X k)
              choose yy hyy using fun k => mintyG (prob.Bm k) (hB k).1 γ hγ (wy k)
              let wz : ∀ k, G k := fun k => pZ X k - γ • (prob.Dc k (pZ X k) + prob.Dl k (pZ X k) - pV X k)
              choose yz hyz using fun k => mintyG (prob.Dm k) (hD k).1 γ hγ (wz k)
              let yv : PiLp 2 G := WithLp.toLp 2 (fun k => pV X k - γ • (prob.r k + pY X k + pZ X k
                - prob.Lx (pX X) k))
              let Yx : PiLp 2 H := WithLp.toLp 2 yx
              let Y : XSpace H G := mkX Yx (WithLp.toLp 2 yy) (WithLp.toLp 2 yz) yv
              let W : XSpace H G := mkX
                (WithLp.toLp 2 fun i => -prob.s i + γ⁻¹ • (wx i - yx i) + prob.C i (yx i) + prob.Q i (yx i)
                  + prob.R Yx i + prob.Ladj yv i)
                (WithLp.toLp 2 fun k => γ⁻¹ • (wy k - yy k) + prob.Bc k (yy k) + prob.Bl k (yy k) - yv k)
                (WithLp.toLp 2 fun k => γ⁻¹ • (wz k - yz k) + prob.Dc k (yz k) + prob.Dl k (yz k) - yv k)
                (WithLp.toLp 2 fun k => prob.r k + yy k + yz k - prob.Lx Yx k)
              have hW : W ∈ saddleOp prob Y :=
                ⟨fun i => ⟨_, hyx i, rfl⟩, fun k => ⟨_, hyy k, rfl⟩, fun k => ⟨_, hyz k, rfl⟩, fun k => rfl⟩
              have h0 := hX Y W hW
              let dx : ∀ i, H i := fun i => yx i - pX X i
              let dy : ∀ k, G k := fun k => yy k - pY X k
              let dz : ∀ k, G k := fun k => yz k - pZ X k
              let ev : ∀ k, G k := fun k => yv k - pV X k
              have hcan : ∀ {E' : Type _} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (a b c : E'),
                  γ⁻¹ • (a - γ • b - c) = -g • (c - a) - b := by
                intro E' _ _ a b c
                rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, hγinv]; module
              have hcanG : ∀ {E' : Type _} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (a b c : E'),
                  γ⁻¹ • (a - γ • b - c) = -g • (c - a) - b := by
                intro E' _ _ a b c
                rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, hγinv]; module
              have eX : ∀ i, pX W i = -g • dx i + (prob.C i (yx i) - prob.C i (pX X i))
                  + (prob.Q i (yx i) - prob.Q i (pX X i)) + (prob.R Yx i - prob.R (pX X) i)
                  + ∑ k, (ContinuousLinearMap.adjoint (prob.L k i)) (ev k) := by
                intro i
                have : pX W i = -prob.s i + γ⁻¹ • (wx i - yx i) + prob.C i (yx i) + prob.Q i (yx i)
                  + prob.R Yx i + prob.Ladj yv i := rfl
                rw [this, hcan]
                simp only [dx, ev, Problem.Ladj, map_sub, Finset.sum_sub_distrib]
                abel
              have eY : ∀ k, pY W k = -g • dy k + (prob.Bc k (yy k) - prob.Bc k (pY X k))
                  + (prob.Bl k (yy k) - prob.Bl k (pY X k)) - ev k := by
                intro k
                have : pY W k = γ⁻¹ • (wy k - yy k) + prob.Bc k (yy k) + prob.Bl k (yy k) - yv k := rfl
                rw [this, hcanG]
                simp only [dy, ev]
                abel
              have eZ : ∀ k, pZ W k = -g • dz k + (prob.Dc k (yz k) - prob.Dc k (pZ X k))
                  + (prob.Dl k (yz k) - prob.Dl k (pZ X k)) - ev k := by
                intro k
                have : pZ W k = γ⁻¹ • (wz k - yz k) + prob.Dc k (yz k) + prob.Dl k (yz k) - yv k := rfl
                rw [this, hcanG]
                simp only [dz, ev]
                abel
              have eV : ∀ k, pV W k = -g • ev k + dy k + dz k - ∑ j, prob.L k j (dx j) := by
                intro k
                have : pV W k = prob.r k + yy k + yz k - prob.Lx Yx k := rfl
                have h2 : yv k = pV X k - γ • (prob.r k + pY X k + pZ X k - prob.Lx (pX X) k) := rfl
                have h3 : -g • ev k = prob.r k + pY X k + pZ X k - prob.Lx (pX X) k := by
                  simp only [ev, h2]
                  rw [show pV X k - γ • (prob.r k + pY X k + pZ X k - prob.Lx (pX X) k) - pV X k
                    = -(γ • (prob.r k + pY X k + pZ X k - prob.Lx (pX X) k)) by abel, smul_neg, neg_smul,
                    neg_neg, smul_smul, hγdef, mul_inv_cancel₀ hg0.ne', one_smul]
                rw [this, h3]
                have hYxj : ∀ j, Yx.ofLp j = yx j := fun j => rfl
                simp only [dy, dz, dx, hYxj, Problem.Lx, map_sub, Finset.sum_sub_distrib]
                abel
              rw [hip] at h0
              simp only [hsX, hsY, hsZ, hsV, PiLp.inner_apply, PiLp.sub_apply, eX, eY, eZ, eV] at h0
              have hpx : ∀ i, pX Y i - pX X i = dx i := fun i => rfl
              have hpy : ∀ k, pY Y k - pY X k = dy k := fun k => rfl
              have hpz : ∀ k, pZ Y k - pZ X k = dz k := fun k => rfl
              have hpv : ∀ k, pV Y k - pV X k = ev k := fun k => rfl
              simp only [hpx, hpy, hpz, hpv] at h0
              have tX : ∀ i, ⟪dx i, -g • dx i + (prob.C i (yx i) - prob.C i (pX X i))
                  + (prob.Q i (yx i) - prob.Q i (pX X i)) + (prob.R Yx i - prob.R (pX X) i)
                  + ∑ k, (ContinuousLinearMap.adjoint (prob.L k i)) (ev k)⟫_ℝ
                  = -g * ‖dx i‖ ^ 2 + ⟪dx i, prob.C i (yx i) - prob.C i (pX X i)⟫_ℝ
                    + ⟪dx i, prob.Q i (yx i) - prob.Q i (pX X i)⟫_ℝ + ⟪dx i, prob.R Yx i - prob.R (pX X) i⟫_ℝ
                    + ∑ k, ⟪prob.L k i (dx i), ev k⟫_ℝ := by
                intro i
                rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right, inner_sum,
                  inner_smul_right, real_inner_self_eq_norm_sq]
                simp only [ContinuousLinearMap.adjoint_inner_right]
              have tY : ∀ k, ⟪dy k, -g • dy k + (prob.Bc k (yy k) - prob.Bc k (pY X k))
                  + (prob.Bl k (yy k) - prob.Bl k (pY X k)) - ev k⟫_ℝ
                  = -g * ‖dy k‖ ^ 2 + ⟪dy k, prob.Bc k (yy k) - prob.Bc k (pY X k)⟫_ℝ
                    + ⟪dy k, prob.Bl k (yy k) - prob.Bl k (pY X k)⟫_ℝ - ⟪dy k, ev k⟫_ℝ := by
                intro k
                rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
                  real_inner_self_eq_norm_sq]
              have tZ : ∀ k, ⟪dz k, -g • dz k + (prob.Dc k (yz k) - prob.Dc k (pZ X k))
                  + (prob.Dl k (yz k) - prob.Dl k (pZ X k)) - ev k⟫_ℝ
                  = -g * ‖dz k‖ ^ 2 + ⟪dz k, prob.Dc k (yz k) - prob.Dc k (pZ X k)⟫_ℝ
                    + ⟪dz k, prob.Dl k (yz k) - prob.Dl k (pZ X k)⟫_ℝ - ⟪dz k, ev k⟫_ℝ := by
                intro k
                rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
                  real_inner_self_eq_norm_sq]
              have tV : ∀ k, ⟪ev k, -g • ev k + dy k + dz k - ∑ j, prob.L k j (dx j)⟫_ℝ
                  = -g * ‖ev k‖ ^ 2 + ⟪ev k, dy k⟫_ℝ + ⟪ev k, dz k⟫_ℝ - ∑ j, ⟪ev k, prob.L k j (dx j)⟫_ℝ := by
                intro k
                rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
                  real_inner_self_eq_norm_sq, inner_sum]
              rw [Finset.sum_congr rfl (fun i _ => tX i), Finset.sum_congr rfl (fun k _ => tY k),
                Finset.sum_congr rfl (fun k _ => tZ k), Finset.sum_congr rfl (fun k _ => tV k)] at h0
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
              have skew : ∑ i, ∑ k, ⟪prob.L k i (dx i), ev k⟫_ℝ = ∑ k, ∑ j, ⟪ev k, prob.L k j (dx j)⟫_ℝ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => real_inner_comm _ _
              have sy : ∑ k, ⟪ev k, dy k⟫_ℝ = ∑ k, ⟪dy k, ev k⟫_ℝ :=
                Finset.sum_congr rfl fun k _ => real_inner_comm _ _
              have sz : ∑ k, ⟪ev k, dz k⟫_ℝ = ∑ k, ⟪dz k, ev k⟫_ℝ :=
                Finset.sum_congr rfl fun k _ => real_inner_comm _ _
              -- bounds
              have bCx : ∀ i, ⟪dx i, prob.C i (yx i) - prob.C i (pX X i)⟫_ℝ ≤ 1 / α * ‖dx i‖ ^ 2 := by
                intro i
                refine cocb _ _ _ (prob.αc i) (hα.2 (Or.inl (Or.inl ⟨i, rfl⟩))) (norm_nonneg _) (norm_nonneg _)
                  (real_inner_le_norm _ _) ?_
                have := (hA i).2.2.1 (yx i) (pX X i)
                rw [real_inner_comm]; exact this
              have bBc : ∀ k, ⟪dy k, prob.Bc k (yy k) - prob.Bc k (pY X k)⟫_ℝ ≤ 1 / α * ‖dy k‖ ^ 2 := by
                intro k
                refine cocb _ _ _ (prob.βc k) (hα.2 (Or.inl (Or.inr ⟨k, rfl⟩))) (norm_nonneg _) (norm_nonneg _)
                  (real_inner_le_norm _ _) ?_
                have := (hB k).2.2.1 (yy k) (pY X k)
                rw [real_inner_comm]; exact this
              have bDc : ∀ k, ⟪dz k, prob.Dc k (yz k) - prob.Dc k (pZ X k)⟫_ℝ ≤ 1 / α * ‖dz k‖ ^ 2 := by
                intro k
                refine cocb _ _ _ (prob.δc k) (hα.2 (Or.inr ⟨k, rfl⟩)) (norm_nonneg _) (norm_nonneg _)
                  (real_inner_le_norm _ _) ?_
                have := (hD k).2.2.1 (yz k) (pZ X k)
                rw [real_inner_comm]; exact this
              have bQ : ∀ i, ⟪dx i, prob.Q i (yx i) - prob.Q i (pX X i)⟫_ℝ ≤ Mx * ‖dx i‖ ^ 2 := fun i =>
                lipb _ _ _ _ (hαl i) (norm_nonneg _) (real_inner_le_norm _ _) ((hA i).2.2.2.2.2 _ _)
              have bBl : ∀ k, ⟪dy k, prob.Bl k (yy k) - prob.Bl k (pY X k)⟫_ℝ ≤ Mx * ‖dy k‖ ^ 2 := fun k =>
                lipb _ _ _ _ (hβl k) (norm_nonneg _) (real_inner_le_norm _ _) ((hB k).2.2.2.2.2 _ _)
              have bDl : ∀ k, ⟪dz k, prob.Dl k (yz k) - prob.Dl k (pZ X k)⟫_ℝ ≤ Mx * ‖dz k‖ ^ 2 := fun k =>
                lipb _ _ _ _ (hδl k) (norm_nonneg _) (real_inner_le_norm _ _) ((hD k).2.2.2.2.2 _ _)
              have bR : ∑ i, ⟪dx i, prob.R Yx i - prob.R (pX X) i⟫_ℝ ≤ Mx * ∑ i, ‖dx i‖ ^ 2 := by
                have e1 : ∑ i, ⟪dx i, prob.R Yx i - prob.R (pX X) i⟫_ℝ = ⟪Yx - pX X, prob.R Yx - prob.R (pX X)⟫_ℝ := by
                  simp only [PiLp.inner_apply, PiLp.sub_apply]; rfl
                have e2 : ∑ i, ‖dx i‖ ^ 2 = ‖Yx - pX X‖ ^ 2 := by
                  rw [PiLp.norm_sq_eq_of_L2]; rfl
                rw [e1, e2]
                exact lipb _ _ _ _ hχ (norm_nonneg _) (real_inner_le_norm _ _) (hR.2.2 _ _)
              have sC := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bCx i
              have sB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bBc i
              have sD := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bDc i
              have sQ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bQ i
              have sBl := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bBl i
              have sDl := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bDl i
              simp only [← Finset.mul_sum] at sC sB sD sQ sBl sDl h0
              set SX := ∑ i, ‖dx i‖ ^ 2 with hSX
              set SY := ∑ k, ‖dy k‖ ^ 2 with hSY
              set SZ := ∑ k, ‖dz k‖ ^ 2 with hSZ
              set SV := ∑ k, ‖ev k‖ ^ 2 with hSV
              have nX : 0 ≤ SX := Finset.sum_nonneg fun i _ => sq_nonneg _
              have nY : 0 ≤ SY := Finset.sum_nonneg fun i _ => sq_nonneg _
              have nZ : 0 ≤ SZ := Finset.sum_nonneg fun i _ => sq_nonneg _
              have nV : 0 ≤ SV := Finset.sum_nonneg fun i _ => sq_nonneg _
              have gX : g * SX = 1 / α * SX + 2 * Mx * SX + SX := by rw [hg]; ring
              have gY : g * SY = 1 / α * SY + 2 * Mx * SY + SY := by rw [hg]; ring
              have gZ : g * SZ = 1 / α * SZ + 2 * Mx * SZ + SZ := by rw [hg]; ring
              have gV : g * SV = 1 / α * SV + 2 * Mx * SV + SV := by rw [hg]; ring
              have m1 : 0 ≤ Mx * SY := mul_nonneg hMx0 nY
              have m2 : 0 ≤ Mx * SZ := mul_nonneg hMx0 nZ
              have m3 : 0 ≤ Mx * SV := mul_nonneg hMx0 nV
              have m4 : 0 ≤ 1 / α * SV := mul_nonneg (one_div_pos.mpr hαpos).le nV
              have htot : SX + SY + SZ + SV ≤ 0 := by
                have neg1 : -g * SX = -(g * SX) := by ring
                have neg2 : -g * SY = -(g * SY) := by ring
                have neg3 : -g * SZ = -(g * SZ) := by ring
                have neg4 : -g * SV = -(g * SV) := by ring
                rw [neg1, neg2, neg3, neg4] at h0
                linarith only [h0, sC, sB, sD, sQ, sBl, sDl, bR, skew, sy, sz, gX, gY, gZ, gV, m1, m2, m3, m4]
              have z0 : ∀ (f : ∀ i, H i), ∑ i, ‖f i‖ ^ 2 = 0 → ∀ i, f i = 0 := by
                intro f h i
                have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖f i‖)).mp h i
                  (Finset.mem_univ i)
                exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
              have z0' : ∀ (f : ∀ k, G k), ∑ k, ‖f k‖ ^ 2 = 0 → ∀ k, f k = 0 := by
                intro f h i
                have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖f i‖)).mp h i
                  (Finset.mem_univ i)
                exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
              have dx0 := z0 dx (by linarith only [htot, nX, nY, nZ, nV])
              have dy0 := z0' dy (by linarith only [htot, nX, nY, nZ, nV])
              have dz0 := z0' dz (by linarith only [htot, nX, nY, nZ, nV])
              have ev0 := z0' ev (by linarith only [htot, nX, nY, nZ, nV])
              have hyxe : ∀ i, yx i = pX X i := fun i => sub_eq_zero.mp (dx0 i)
              have hYx : Yx = pX X := by
                ext i; exact hyxe i
              have hYy : (WithLp.toLp 2 yy : PiLp 2 G) = pY X := by
                ext k; exact sub_eq_zero.mp (dy0 k)
              have hYz : (WithLp.toLp 2 yz : PiLp 2 G) = pZ X := by
                ext k; exact sub_eq_zero.mp (dz0 k)
              have hYv : yv = pV X := by
                ext k; exact sub_eq_zero.mp (ev0 k)
              have hYX : Y = X := by
                show mkX Yx (WithLp.toLp 2 yy) (WithLp.toLp 2 yz) yv = X
                rw [hYx, hYy, hYz, hYv]; rfl
              have wX : pX W = 0 := by
                ext i
                rw [eX i, dx0 i, hyxe i, hYx]
                simp only [ev0, map_zero, Finset.sum_const_zero, smul_zero, sub_self, add_zero]
                rfl
              have wY : pY W = 0 := by
                ext k
                rw [eY k, dy0 k, sub_eq_zero.mp (dy0 k), ev0 k]
                simp only [smul_zero, sub_self, add_zero, sub_zero]
                rfl
              have wZ : pZ W = 0 := by
                ext k
                rw [eZ k, dz0 k, sub_eq_zero.mp (dz0 k), ev0 k]
                simp only [smul_zero, sub_self, add_zero, sub_zero]
                rfl
              have wV : pV W = 0 := by
                ext k
                rw [eV k, dy0 k, dz0 k, ev0 k]
                simp only [dx0, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]
                rfl
              have hW0 : W = 0 := by
                show mkX (pX W) (pY W) (pZ W) (pV W) = 0
                rw [wX, wY, wZ, wV]; rfl
              have := hW
              rw [hYX, hW0] at this
              exact this
            have hnear : ∃ P, IsNearest Z (x 0) P := by
              have hZeq : Z = ⋂ (Y : XSpace H G) (W : XSpace H G) (_ : W ∈ saddleOp prob Y),
                  {z | ⟪W, z⟫_ℝ ≤ ⟪W, Y⟫_ℝ} := by
                ext z
                simp only [Set.mem_iInter, Set.mem_ofPred_eq]
                constructor
                · intro hz Y W hW
                  have := hmonS z hz Y W hW
                  rw [inner_sub_left] at this; rw [real_inner_comm z W, real_inner_comm Y W]; linarith
                · intro h
                  refine hmax0 z fun Y W hW => ?_
                  have := h Y W hW
                  rw [inner_sub_left]
                  rw [real_inner_comm z W, real_inner_comm Y W] at this
                  linarith
              have hcl : IsClosed Z := by
                rw [hZeq]
                exact isClosed_iInter fun Y => isClosed_iInter fun W => isClosed_iInter fun _ =>
                  isClosed_le (by fun_prop) continuous_const
              have hcv : Convex ℝ Z := by
                rw [hZeq]
                exact convex_iInter fun Y => convex_iInter fun W => convex_iInter fun _ =>
                  convex_halfSpace_le (innerₛₗ ℝ W).isLinear _
              obtain ⟨v, hv, hveq⟩ := exists_norm_eq_iInf_of_complete_convex ⟨z0, hz0⟩ hcl.isComplete hcv (x 0)
              refine ⟨v, hv, fun q hq => ?_⟩
              rw [hveq]
              exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨q, hq⟩ : Z)
            have hproj : IsNearest Z (x 0) (proj Z (x 0)) := by
              unfold proj; rw [dif_pos hnear]; exact hnear.choose_spec
            have hPZ : proj Z (x 0) ∈ Z := hproj.1
            have hxR : ∀ n, ‖x n - x 0‖ ≤ ‖proj Z (x 0) - x 0‖ := fun n => hbd n _ hPZ
            have hLip : ∀ X Y : XSpace H G, α * ‖opC prob X - opC prob Y‖ ≤ ‖X - Y‖ := by
              intro X Y
              have h1 := hcoc X Y
              have h2 := real_inner_le_norm (X - Y) (opC prob X - opC prob Y)
              rcases (norm_nonneg (opC prob X - opC prob Y)).lt_or_eq with h | h
              · have h3 : (α * ‖opC prob X - opC prob Y‖) * ‖opC prob X - opC prob Y‖ ≤
                    ‖X - Y‖ * ‖opC prob X - opC prob Y‖ := by
                  have : (α * ‖opC prob X - opC prob Y‖) * ‖opC prob X - opC prob Y‖ =
                    α * ‖opC prob X - opC prob Y‖ ^ 2 := by ring
                  rw [this]; exact h1.trans h2
                exact le_of_mul_le_mul_right h3 h
              · rw [← h, mul_zero]; exact norm_nonneg _
            have heS : ∀ n, ps n + opC prob (p n) ∈ saddleOp prob (p n) := fun n => hMS _ _ (hrun n).1
            have hebd : ∀ n, ‖ps n + opC prob (p n)‖ ≤ ‖t n‖ + α⁻¹ * ‖p n - q n‖ := by
              intro n
              have he : ps n + opC prob (p n) = t n + (opC prob (p n) - opC prob (q n)) := by
                rw [(hrun n).2.1]; abel
              rw [he]
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [le_inv_mul_iff₀ hαpos]; exact hLip _ _
            have hBnd : WeakTendsto (fun n => x n - p n) 0 → ∃ B, ∀ n, ‖x n - p n‖ ≤ B := by
              intro hw
              have hpt : ∀ y : XSpace H G, ∃ C, ∀ n, ‖innerSL ℝ (x n - p n) y‖ ≤ C := by
                intro y
                obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hw y)).exists_norm_le
                exact ⟨C, fun n => by rw [innerSL_apply_apply]; exact hC _ ⟨n, rfl⟩⟩
              obtain ⟨C, hC⟩ := banach_steinhaus hpt
              exact ⟨C, fun n => by have := hC n; rwa [innerSL_apply_norm] at this⟩
            have hetend : Tendsto (fun n => p n - q n) atTop (𝓝 0) → Tendsto t atTop (𝓝 0) →
                Tendsto (fun n => ‖ps n + opC prob (p n)‖) atTop (𝓝 0) := by
              intro hpq ht
              have h1 : Tendsto (fun n => ‖t n‖ + α⁻¹ * ‖p n - q n‖) atTop (𝓝 0) := by
                have := (ht.norm).add ((hpq.norm).const_mul α⁻¹)
                simpa only [norm_zero, mul_zero, add_zero] using this
              exact squeeze_zero (fun n => norm_nonneg _) hebd h1
            have KC : WeakTendsto (fun n => x n - p n) 0 → Tendsto (fun n => ‖ps n + opC prob (p n)‖) atTop (𝓝 0) →
                ∀ Y W : XSpace H G, W ∈ saddleOp prob Y → ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ ⟪Y - x n, W⟫_ℝ := by
              intro hw hetend' Y W hW ε hε
              obtain ⟨B, hB⟩ := hBnd hw
              obtain ⟨M, hM⟩ : ∃ M, M = B + ‖proj Z (x 0) - x 0‖ + ‖x 0‖ + ‖Y‖ := ⟨_, rfl⟩
              have hf : Tendsto (fun n => -(M * ‖ps n + opC prob (p n)‖) - ⟪x n - p n, W⟫_ℝ) atTop (𝓝 0) := by
                have h1 := (hetend'.const_mul M).neg.sub (hw W)
                simpa only [mul_zero, neg_zero, inner_zero_left, sub_zero] using h1
              filter_upwards [hf.eventually (lt_mem_nhds (show -ε < 0 by linarith))] with n hn
              have hm := hmonSg (p n) _ Y W (heS n) hW
              have hpY : ‖p n - Y‖ ≤ M := by
                have e : p n - Y = -(x n - p n) + (x n - x 0) + x 0 - Y := by abel
                rw [e]
                have h1 := norm_sub_le (-(x n - p n) + (x n - x 0) + x 0) Y
                have h2 := norm_add_le (-(x n - p n) + (x n - x 0)) (x 0)
                have h3 := norm_add_le (-(x n - p n)) (x n - x 0)
                rw [norm_neg] at h3
                have h4 := hB n
                have h5 := hxR n
                rw [hM]; linarith only [h1, h2, h3, h4, h5]
              have hcs := real_inner_le_norm (p n - Y) (ps n + opC prob (p n))
              have hmul : ‖p n - Y‖ * ‖ps n + opC prob (p n)‖ ≤ M * ‖ps n + opC prob (p n)‖ :=
                mul_le_mul_of_nonneg_right hpY (norm_nonneg _)
              have e1 : ⟪Y - x n, W⟫_ℝ = -⟪p n - Y, W⟫_ℝ - ⟪x n - p n, W⟫_ℝ := by
                rw [← inner_neg_left, ← inner_sub_left]; congr 1; abel
              rw [inner_sub_right] at hm
              rw [e1]; linarith only [hm, hcs, hmul, hn]
            obtain ⟨C, hCdef⟩ : ∃ C : ℕ → Set (XSpace H G),
                C = fun n => closure (convexHull ℝ (Set.range fun m => x (n + m))) := ⟨_, rfl⟩
            have hCconv : ∀ n, Convex ℝ (C n) := by
              intro n; rw [hCdef]; exact (convex_convexHull ℝ _).closure
            have hCcl : ∀ n, IsClosed (C n) := by
              intro n; rw [hCdef]; exact isClosed_closure
            have hxC : ∀ n m, n ≤ m → x m ∈ C n := by
              intro n m hnm
              rw [hCdef]
              apply subset_closure; apply subset_convexHull
              exact ⟨m - n, by show x (n + (m - n)) = x m; rw [Nat.add_sub_cancel' hnm]⟩
            have hCsub : ∀ n (S : Set (XSpace H G)), IsClosed S → Convex ℝ S → (∀ m, n ≤ m → x m ∈ S) →
                C n ⊆ S := by
              intro n S hS hSc h
              rw [hCdef]
              apply closure_minimal _ hS
              apply convexHull_min _ hSc
              rintro _ ⟨k, rfl⟩
              exact h (n + k) (by omega)
            have hCanti : ∀ n m, n ≤ m → C m ⊆ C n := fun n m hnm =>
              hCsub m (C n) (hCcl n) (hCconv n) fun k hk => hxC n k (by omega)
            have hmono : Monotone fun n => ‖x n - x 0‖ := by
              apply monotone_nat_of_le_succ
              intro n
              have h := hgrow n
              have h2 : ‖x n - x 0‖^2 ≤ ‖x (n+1) - x 0‖^2 := by linarith only [h, sq_nonneg ‖x (n+1) - x n‖]
              exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
            have hbddL : BddAbove (Set.range fun n => ‖x n - x 0‖) :=
              ⟨‖proj Z (x 0) - x 0‖, by rintro _ ⟨n, rfl⟩; exact hxR n⟩
            obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = ⨆ n, ‖x n - x 0‖ := ⟨_, rfl⟩
            have hLtend : Tendsto (fun n => ‖x n - x 0‖) atTop (𝓝 Lm) := by
              rw [hLm]; exact tendsto_atTop_ciSup hmono hbddL
            have hxL : ∀ n, ‖x n - x 0‖ ≤ Lm := fun n => by rw [hLm]; exact le_ciSup hbddL n
            have hCball : ∀ n, C n ⊆ Metric.closedBall (x 0) Lm := by
              intro n
              refine hCsub n _ Metric.isClosed_closedBall (convex_closedBall _ _) fun m _ => ?_
              rw [Metric.mem_closedBall, dist_eq_norm]; exact hxL m
            have hylim : ∃ yl, ∀ n, yl ∈ C n := by
              have hCne : ∀ n, (C n).Nonempty := fun n => ⟨x n, hxC n n le_rfl⟩
              choose y hyC hyeq using fun n => exists_norm_eq_iInf_of_complete_convex (hCne n)
                (hCcl n).isComplete (hCconv n) (x 0)
              have hyin : ∀ n, ∀ w ∈ C n, ⟪x 0 - y n, w - y n⟫_ℝ ≤ 0 := fun n =>
                (norm_eq_iInf_iff_real_inner_le_zero (hCconv n) (hyC n)).mp (hyeq n)
              have hystep : ∀ n m, n ≤ m → ‖x 0 - y n‖ ^ 2 + ‖y m - y n‖ ^ 2 ≤ ‖x 0 - y m‖ ^ 2 := by
                intro n m hnm
                have h1 := hyin n (y m) (hCanti n m hnm (hyC m))
                have e : x 0 - y m = (x 0 - y n) - (y m - y n) := by abel
                have h2 : ‖(x 0 - y n) - (y m - y n)‖ ^ 2 = ‖x 0 - y n‖ ^ 2 - 2 * ⟪x 0 - y n, y m - y n⟫_ℝ
                    + ‖y m - y n‖ ^ 2 := norm_sub_sq_real _ _
                rw [e, h2]; linarith only [h1]
              have hyb : ∀ n, ‖x 0 - y n‖ ^ 2 ≤ Lm ^ 2 := by
                intro n
                have h := hCball n (hyC n)
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h
                exact pow_le_pow_left₀ (norm_nonneg _) h 2
              have hamono : Monotone fun n => ‖x 0 - y n‖ ^ 2 := by
                intro n m hnm
                have := hystep n m hnm
                linarith only [this, sq_nonneg ‖y m - y n‖]
              have hbddA : BddAbove (Set.range fun n => ‖x 0 - y n‖ ^ 2) :=
                ⟨Lm ^ 2, by rintro _ ⟨n, rfl⟩; exact hyb n⟩
              have hAtend := tendsto_atTop_ciSup hamono hbddA
              have hyA : ∀ n, ‖x 0 - y n‖ ^ 2 ≤ ⨆ n, ‖x 0 - y n‖ ^ 2 := fun n => le_ciSup hbddA n
              have hcau : CauchySeq y := by
                rw [Metric.cauchySeq_iff']
                intro ε hε
                obtain ⟨N, hN⟩ := (hAtend.eventually (lt_mem_nhds (show (⨆ n, ‖x 0 - y n‖ ^ 2) - ε ^ 2 <
                  ⨆ n, ‖x 0 - y n‖ ^ 2 by have := pow_pos hε 2; linarith))).exists_forall_of_atTop
                refine ⟨N, fun n hn => ?_⟩
                rw [dist_eq_norm]
                have h1 := hystep N n hn
                have h2 := hyA n
                have h3 := hN N le_rfl
                have h4 : ‖y n - y N‖ ^ 2 < ε ^ 2 := by linarith only [h1, h2, h3]
                exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).mp h4
              obtain ⟨yl, hyl⟩ := cauchySeq_tendsto_of_complete hcau
              exact ⟨yl, fun n =>
                (hCcl n).mem_of_tendsto hyl (eventually_atTop.2 ⟨n, fun m hm => hCanti n m hm (hyC m)⟩)⟩
            have hfinal : (∀ Y W : XSpace H G, W ∈ saddleOp prob Y → ∀ ε > 0, ∀ᶠ n in atTop,
                -ε ≤ ⟪Y - x n, W⟫_ℝ) → Tendsto x atTop (𝓝 (proj Z (x 0))) := by
              intro KC'
              obtain ⟨yl, hylC⟩ := hylim
              have hylZ : yl ∈ Z := by
                refine hmax0 yl fun Y W hW => ?_
                by_contra hneg
                push_neg at hneg
                obtain ⟨ε, hε⟩ : ∃ ε, ε = -⟪Y - yl, W⟫_ℝ / 2 := ⟨_, rfl⟩
                have hεpos : 0 < ε := by rw [hε]; linarith
                obtain ⟨N, hN⟩ := (KC' Y W hW ε hεpos).exists_forall_of_atTop
                have hsub := hCsub N {v | ⟪W, v⟫_ℝ ≤ ⟪W, Y⟫_ℝ + ε}
                  (isClosed_le (by fun_prop) continuous_const)
                  (convex_halfSpace_le (innerₛₗ ℝ W).isLinear _) (fun m hm => by
                    have := hN m hm
                    rw [inner_sub_left] at this
                    show ⟪W, x m⟫_ℝ ≤ ⟪W, Y⟫_ℝ + ε
                    rw [real_inner_comm (x m) W, real_inner_comm Y W]
                    linarith)
                have h1 : ⟪W, yl⟫_ℝ ≤ ⟪W, Y⟫_ℝ + ε := hsub (hylC N)
                rw [real_inner_comm yl W, real_inner_comm Y W] at h1
                rw [inner_sub_left] at hε hneg
                linarith
              have hPL : ‖proj Z (x 0) - x 0‖ ≤ Lm := by
                have h1 := hproj.2 yl hylZ
                have h2 := hCball 0 (hylC 0)
                rw [Metric.mem_closedBall, dist_eq_norm] at h2
                rw [norm_sub_rev]; rw [norm_sub_rev] at h2; linarith
              have hsq : ∀ n, ‖x n - proj Z (x 0)‖ ^ 2 ≤ Lm ^ 2 - ‖x n - x 0‖ ^ 2 := by
                intro n
                have h1 := hZ n _ hPZ
                have e : proj Z (x 0) - x 0 = (proj Z (x 0) - x n) - (x 0 - x n) := by abel
                have h2 : ‖proj Z (x 0) - x 0‖ ^ 2 = ‖proj Z (x 0) - x n‖ ^ 2
                    - 2 * ⟪proj Z (x 0) - x n, x 0 - x n⟫_ℝ + ‖x 0 - x n‖ ^ 2 := by
                  rw [e, norm_sub_sq_real]
                have h3 : ‖proj Z (x 0) - x 0‖ ^ 2 ≤ Lm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPL 2
                rw [norm_sub_rev (x n) (proj Z (x 0)), norm_sub_rev (x n) (x 0)]
                linarith
              rw [tendsto_iff_norm_sub_tendsto_zero]
              have hg : Tendsto (fun n => Lm ^ 2 - ‖x n - x 0‖ ^ 2) atTop (𝓝 0) := by
                have := tendsto_const_nhds (x := Lm ^ 2) |>.sub (hLtend.pow 2)
                simpa only [sub_self] using this
              have hsq0 : Tendsto (fun n => ‖x n - proj Z (x 0)‖ ^ 2) atTop (𝓝 0) :=
                squeeze_zero (fun n => sq_nonneg _) hsq hg
              have := hsq0.sqrt
              simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
            refine ⟨fun n => ⟨?_, ?_⟩, hsum, ?_, ?_⟩
            · have h := hgrow n
              have h2 : ‖x n - x 0‖^2 ≤ ‖x (n+1) - x 0‖^2 := by linarith [sq_nonneg ‖x (n+1) - x n‖]
              exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2
            · exact hbd (n+1) _ hproj.1
            · intro hb δ hδ
              obtain ⟨B, hB⟩ := hb.exists_norm_le
              have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB (t 0) ⟨0, rfl⟩)
              have hlim := hsum.tendsto_atTop_zero
              have hε : 0 < (δ / (B + 1)) ^ 2 := by positivity
              filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
              have h1 : ‖x (n+1) - x n‖ < δ / (B + 1) :=
                (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hn
              have h2 : ‖t n‖ ≤ B := hB _ ⟨n, rfl⟩
              have h3 : (B + 1) * ‖x (n+1) - x n‖ < δ := by
                rw [lt_div_iff₀ (by linarith)] at h1; linarith
              have h4 := hΔle n
              have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (x (n+1) - x n))
              have h6 := norm_nonneg (x (n+1) - x n)
              linarith
            · intro hw hpq ht
              exact hfinal (KC hw (hetend hpq ht))
