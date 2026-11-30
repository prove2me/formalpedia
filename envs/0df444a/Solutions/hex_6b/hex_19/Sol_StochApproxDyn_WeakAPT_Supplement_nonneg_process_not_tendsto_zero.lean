-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.nonneg_process_not_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:09.569487+00:00
-- url     : https://prove2.me/submissions/b68b1bf7-b61c-47b1-9e15-0bbb93a5e93b

import Mathlib

open MeasureTheory Filter


/-- Lemma 9.6 (Benaïm 1999, pp. 55–56; adapted from Pemantle 1992, Lemma 5.5). Let `{S_n}` be a
nonnegative stochastic process, `S_n = S_0 + ∑_{i=1}^n X_i`, where `X_n` is `ℱ_n`-measurable (and
`S_0` is `ℱ_0`-measurable). Let `{γ_n}` be a sequence of positive numbers with
`∑_n γ_n² < ∞` and let `α_n = ∑_{i=n+1}^∞ γ_i²`. Assume there exist a sequence
`0 ≤ ε_n = o(√α_n)`, constants `a₁ > 0`, `a₂ > 0` and an integer `N₀` such that for all
`n ≥ N₀`:
(i) `|X_n| = o(√α_n)`;
(ii) `1_{S_n > ε_n} E(X_{n+1} | ℱ_n) ≥ 0`;
(iii) `E(S_{n+1}² − S_n² | ℱ_n) ≥ a₁ γ_{n+1}²`;
(iv) `E(X_{n+1}² | ℱ_n) ≤ a₂ γ_{n+1}²`.
Then `P(lim_{n → ∞} S_n = 0) = 0`.

Clause (i) is read uniformly in `ω` (the deterministic bound `|X_n| ≤ c_n` with `c_n = o(√α_n)`
used in the proof). In (iii) the conditional expectation of `S_{n+1}² − S_n² = 2 S_n X_{n+1} +
X_{n+1}²` is written as `2 S_n E(X_{n+1} | ℱ_n) + E(X_{n+1}² | ℱ_n)`, its value for the
`ℱ_n`-measurable `S_n` (this needs no integrability of `S_n`). -/
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (S X : ℕ → Ω → ℝ) (hS0 : StronglyMeasurable[ℱ 0] (S 0))
    (hX : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (X (n + 1)))
    (hSX : ∀ n ω, S (n + 1) ω = S n ω + X (n + 1) ω) (hSnn : ∀ n ω, 0 ≤ S n ω)
    (γ : ℕ → ℝ) (hγ : ∀ n : ℕ, 0 < γ (n + 1)) (hγsum : Summable (fun n : ℕ => γ (n + 1) ^ 2))
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n)
    (hεo : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ε n ≤ c * Real.sqrt (∑' i : ℕ, γ (n + 1 + i) ^ 2))
    (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (N₀ : ℕ)
    (h_i : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ω,
      |X n ω| ≤ c * Real.sqrt (∑' i : ℕ, γ (n + 1 + i) ^ 2))
    (h_ii : ∀ n, N₀ ≤ n → ∀ᵐ ω ∂P, ε n < S n ω → 0 ≤ (P[X (n + 1) | ℱ n]) ω)
    (h_iii : ∀ n, N₀ ≤ n → ∀ᵐ ω ∂P,
      a₁ * γ (n + 1) ^ 2 ≤ 2 * S n ω * (P[X (n + 1) | ℱ n]) ω +
        (P[fun ω => X (n + 1) ω ^ 2 | ℱ n]) ω)
    (h_iv : ∀ n, N₀ ≤ n → ∀ᵐ ω ∂P,
      (P[fun ω => X (n + 1) ω ^ 2 | ℱ n]) ω ≤ a₂ * γ (n + 1) ^ 2) :
    P {ω | Tendsto (fun n => S n ω) atTop (nhds 0)} = 0 := by
      classical
      set A : Set Ω := {ω | Tendsto (fun n => S n ω) atTop (nhds 0)} with hA_def
      set α : ℕ → ℝ := fun n => ∑' i : ℕ, γ (n + 1 + i) ^ 2 with hα_def
      have hsumm : ∀ n, Summable (fun i : ℕ => γ (n + 1 + i) ^ 2) := by
        intro n
        have := (summable_nat_add_iff (f := fun k : ℕ => γ (k + 1) ^ 2) n).2 hγsum
        refine this.congr (fun i => ?_)
        ring_nf
      have hα_succ : ∀ n, α n = γ (n + 1) ^ 2 + α (n + 1) := by
        intro n
        simp only [hα_def]
        rw [(hsumm n).tsum_eq_zero_add]
        congr 1
        apply tsum_congr; intro i; ring_nf
      have hα_nonneg : ∀ n, 0 ≤ α n := fun n => tsum_nonneg (fun i => sq_nonneg _)
      have hα_pos : ∀ n, 0 < α n := fun n => by
        rw [hα_succ n]; have := hγ n; have := hα_nonneg (n+1); positivity
      have hα_anti : Antitone α := antitone_nat_of_succ_le (fun n => by
        rw [hα_succ n]; linarith [sq_nonneg (γ (n+1))])
      have hα_lim : Tendsto α atTop (nhds 0) := by
        have := _root_.tendsto_sum_nat_add (fun k : ℕ => γ (k + 1) ^ 2)
        refine this.congr (fun i => ?_)
        simp only [hα_def]
        apply tsum_congr; intro k; ring_nf
      have hα_tel : ∀ n j, ∑ i ∈ Finset.range j, γ (n + i + 1) ^ 2 = α n - α (n + j) := by
        intro n j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih, hα_succ (n + j)]
          rw [show n + (j+1) = n + j + 1 by ring]; ring
      have hSmeas : ∀ n, StronglyMeasurable[ℱ n] (S n) := by
        intro n
        induction n with
        | zero => exact hS0
        | succ k ih =>
          have : S (k+1) = S k + X (k+1) := funext (hSX k)
          rw [this]
          exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hX k)
      -- constants
      set b : ℝ := Real.sqrt a₁ / 4 with hb_def
      have hb : 0 < b := by positivity
      have hb2 : b ^ 2 = a₁ / 16 := by
        rw [hb_def, div_pow, Real.sq_sqrt ha₁.le]; norm_num
      set d : ℝ := 2 * a₂ / b with hd_def
      have hd : 0 < d := by positivity
      set ρ : ℝ := (d ^ 2 + a₂) / (d + b / 2) ^ 2 with hρ_def
      have hρ0 : 0 ≤ ρ := by positivity
      have hρ1 : ρ < 1 := by
        rw [hρ_def, div_lt_one (by positivity)]
        have : d * b = 2 * a₂ := by rw [hd_def]; field_simp
        have := sq_pos_of_pos hb
        linarith
      -- the core estimate
      have core : ∃ N, ∀ n, N ≤ n → ∀ B : Set Ω, MeasurableSet[ℱ n] B →
          P.real (A ∩ B) ≤ (1 + ρ) / 2 * P.real B := by
        obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h_i b hb)
        obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hεo (b/2) (by positivity))
        refine ⟨max N₀ (max N1 N2), fun n hn B hB => ?_⟩
        have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
        have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
        have hsq : 0 < Real.sqrt (α n) := Real.sqrt_pos.2 (hα_pos n)
        set h : ℝ := b * Real.sqrt (α n) with hh_def
        have hh : 0 < h := by positivity
        set L : ℝ := h / 2 with hL_def
        set D : ℝ := d * Real.sqrt (α n) with hD_def
        have hD : 0 < D := by positivity
        set M : ℝ := h + D with hM_def
        have hXb : ∀ k, n ≤ k → ∀ ω, |X (k+1) ω| ≤ h := by
          intro k hk ω
          have h1 := hN1 (k+1) (by omega) ω
          have h2 : α (k+1) ≤ α n := hα_anti (by omega)
          calc |X (k+1) ω| ≤ b * Real.sqrt (α (k+1)) := h1
            _ ≤ h := by rw [hh_def]; gcongr
        have hεL : ∀ k, n ≤ k → ε k ≤ L := by
          intro k hk
          have h1 := hN2 k (by omega)
          have h2 : α k ≤ α n := hα_anti hk
          calc ε k ≤ b / 2 * Real.sqrt (α k) := h1
            _ ≤ b / 2 * Real.sqrt (α n) := by gcongr
            _ = L := by rw [hL_def, hh_def]; ring
        have pull : ∀ k (g f : Ω → ℝ) (C : ℝ), StronglyMeasurable[ℱ k] g → (∀ ω, |g ω| ≤ C) →
            Integrable f P → ∫ ω, g ω * f ω ∂P = ∫ ω, g ω * (P[f | ℱ k]) ω ∂P := by
          intro k g f C hg hgC hf
          have hgf : Integrable (fun ω => g ω * f ω) P :=
            hf.bdd_mul (c := C) (hg.mono (ℱ.le k)).aestronglyMeasurable
              (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hgC ω))
          rw [← integral_condExp (ℱ.le k) (f := fun ω => g ω * f ω)]
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg hgf hf)
        have hXint : ∀ k, n ≤ k → Integrable (X (k+1)) P := by
          intro k hk
          exact Integrable.of_bound ((hX k).mono (ℱ.le _)).aestronglyMeasurable h
            (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hXb k hk ω))
        have hX2int : ∀ k, n ≤ k → Integrable (fun ω => X (k+1) ω ^ 2) P := by
          intro k hk
          exact Integrable.of_bound (((hX k).mono (ℱ.le _)).pow 2).aestronglyMeasurable (h ^ 2)
            (ae_of_all _ (fun ω => by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hXb k hk ω) 2))
        set G : ℕ → Set Ω := fun j => B ∩ {ω | ∀ i ≤ j, S (n+i) ω < h} with hG_def
        set Dead : ℕ → Set Ω := fun j => B ∩ {ω | ∃ i l, i < l ∧ l ≤ j ∧ h ≤ S (n+i) ω ∧
          S (n+l) ω ≤ L} with hDead_def
        have hGmeas : ∀ j, MeasurableSet[ℱ (n+j)] (G j) := by
          intro j
          have hB' : MeasurableSet[ℱ (n+j)] B := ℱ.mono (by omega) _ hB
          refine hB'.inter ?_
          have : {ω | ∀ i ≤ j, S (n+i) ω < h} = ⋂ i ∈ Finset.range (j+1), {ω | S (n+i) ω < h} := by
            ext ω; simp [Nat.lt_succ_iff]
          rw [this]
          refine Finset.measurableSet_biInter _ (fun i hi => ?_)
          have hi' : i ≤ j := by simp at hi; omega
          exact measurableSet_lt (((hSmeas (n+i)).mono (ℱ.mono (by omega))).measurable)
            measurable_const
        have hDeadmeas : ∀ j, MeasurableSet[ℱ (n+j)] (Dead j) := by
          intro j
          have hB' : MeasurableSet[ℱ (n+j)] B := ℱ.mono (by omega) _ hB
          refine hB'.inter ?_
          have : {ω | ∃ i l, i < l ∧ l ≤ j ∧ h ≤ S (n+i) ω ∧ S (n+l) ω ≤ L} =
              ⋃ i ∈ Finset.range (j+1), ⋃ l ∈ Finset.range (j+1),
                ({ω | i < l} ∩ ({ω | h ≤ S (n+i) ω} ∩ {ω | S (n+l) ω ≤ L})) := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
              Finset.mem_range, exists_prop]
            constructor
            · rintro ⟨i, l, hil, hlj, h1, h2⟩
              exact ⟨i, by omega, l, by omega, hil, h1, h2⟩
            · rintro ⟨i, hi, l, hl, hil, h1, h2⟩
              exact ⟨i, l, hil, by omega, h1, h2⟩
          rw [this]
          refine Finset.measurableSet_biUnion _ (fun i hi => ?_)
          refine Finset.measurableSet_biUnion _ (fun l hl => ?_)
          have hi' : i ≤ j := by simp at hi; omega
          have hl' : l ≤ j := by simp at hl; omega
          refine (MeasurableSet.const (i < l)).inter (MeasurableSet.inter ?_ ?_)
          · exact measurableSet_le measurable_const
              (((hSmeas (n+i)).mono (ℱ.mono (by omega))).measurable)
          · exact measurableSet_le (((hSmeas (n+l)).mono (ℱ.mono (by omega))).measurable)
              measurable_const
        have phase1 : ∀ j, a₁ * (α n - α (n+j)) * P.real (G j) ≤ (2*h)^2 * P.real B := by
          have hBm : MeasurableSet B := ℱ.le n _ hB
          have hGm : ∀ j, MeasurableSet (G j) := fun j => ℱ.le (n+j) _ (hGmeas j)
          have hGanti' : ∀ i j, i ≤ j → G j ⊆ G i := fun i j hij ω hω =>
            ⟨hω.1, fun l hl => hω.2 l (by omega)⟩
          have hGanti : ∀ j, G (j+1) ⊆ G j := fun j => hGanti' j (j+1) (by omega)
          have hGB : ∀ j, G j ⊆ B := fun j ω hω => hω.1
          have hGlt : ∀ j ω, ω ∈ G j → S (n+j) ω < h := fun j ω hω => hω.2 j le_rfl
          set φ : ℕ → Ω → ℝ := fun j ω => if ω ∈ G j then S (n+j) ω ^ 2
            else if ω ∈ B then (2*h)^2 else 0 with hφ_def
          have hφbd : ∀ j ω, |φ j ω| ≤ (2*h)^2 := by
            intro j ω
            simp only [hφ_def]
            split_ifs with h1 h2
            · have := hGlt j ω h1; have := hSnn (n+j) ω
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (hSnn _ _) (by linarith [hGlt j ω h1]) 2
            · rw [abs_of_nonneg (by positivity)]
            · simp; positivity
          have hφle : ∀ j ω, φ j ω ≤ (2*h)^2 * B.indicator 1 ω := by
            intro j ω
            simp only [hφ_def]
            split_ifs with h1 h2
            · have := hGlt j ω h1; have := hSnn (n+j) ω
              have := pow_le_pow_left₀ (hSnn (n+j) ω) (show S (n+j) ω ≤ 2*h by linarith [hGlt j ω h1]) 2
              rw [Set.indicator_of_mem (hGB j h1)]; simp; linarith
            · rw [Set.indicator_of_mem h2]; simp
            · rw [Set.indicator_of_notMem h2]; simp
          have hφsm : ∀ j, StronglyMeasurable (φ j) := by
            intro j
            exact StronglyMeasurable.ite (hGm j) (((hSmeas (n+j)).mono (ℱ.le _)).pow 2)
              (StronglyMeasurable.ite hBm stronglyMeasurable_const stronglyMeasurable_const)
          have hφint : ∀ j, Integrable (φ j) P := fun j =>
            Integrable.of_bound (hφsm j).aestronglyMeasurable _ (ae_of_all _ (fun ω => by
              rw [Real.norm_eq_abs]; exact hφbd j ω))
          have hstep : ∀ j, ∫ ω, φ j ω ∂P + a₁ * γ (n+j+1)^2 * P.real (G j) ≤
              ∫ ω, φ (j+1) ω ∂P := by
            intro j
            have hk1 : n + (j+1) = n + j + 1 := by omega
            set k := n + j with hk
            have hkn : n ≤ k := by omega
            set g1 : Ω → ℝ := (G j).indicator (fun ω => 2 * S k ω) with hg1
            set g2 : Ω → ℝ := (G j).indicator 1 with hg2
            have hg1sm : StronglyMeasurable[ℱ k] g1 :=
              (stronglyMeasurable_const.mul (hSmeas k)).indicator (hGmeas j)
            have hg2sm : StronglyMeasurable[ℱ k] g2 := stronglyMeasurable_one.indicator (hGmeas j)
            have hg1bd : ∀ ω, |g1 ω| ≤ 2 * h := by
              intro ω; simp only [hg1]
              by_cases hω : ω ∈ G j
              · rw [Set.indicator_of_mem hω]; have := hGlt j ω hω; have := hSnn k ω
                rw [abs_of_nonneg (by positivity)]; linarith
              · rw [Set.indicator_of_notMem hω]; simp; positivity
            have hg2bd : ∀ ω, |g2 ω| ≤ 1 := by
              intro ω; simp only [hg2]
              by_cases hω : ω ∈ G j
              · rw [Set.indicator_of_mem hω]; simp
              · rw [Set.indicator_of_notMem hω]; simp
            have hX1 := hXint k hkn
            have hX2 := hX2int k hkn
            have hg1a : AEStronglyMeasurable g1 P := (hg1sm.mono (ℱ.le k)).aestronglyMeasurable
            have hg2a : AEStronglyMeasurable g2 P := (hg2sm.mono (ℱ.le k)).aestronglyMeasurable
            have hg1b : ∀ᵐ ω ∂P, ‖g1 ω‖ ≤ 2 * h :=
              ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hg1bd ω)
            have hg2b : ∀ᵐ ω ∂P, ‖g2 ω‖ ≤ 1 :=
              ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hg2bd ω)
            have hint1 : Integrable (fun ω => g1 ω * X (k+1) ω) P := hX1.bdd_mul hg1a hg1b
            have hint2 : Integrable (fun ω => g2 ω * X (k+1) ω ^ 2) P := hX2.bdd_mul hg2a hg2b
            have hint1' : Integrable (fun ω => g1 ω * (P[X (k+1) | ℱ k]) ω) P :=
              integrable_condExp.bdd_mul hg1a hg1b
            have hint2' : Integrable (fun ω => g2 ω * (P[fun ω => X (k+1) ω ^ 2 | ℱ k]) ω) P :=
              integrable_condExp.bdd_mul hg2a hg2b
            have hpt : ∀ ω, φ j ω + (g1 ω * X (k+1) ω + g2 ω * X (k+1) ω ^ 2) ≤ φ (j+1) ω := by
              intro ω
              have hS := hSX k ω
              have hXa := abs_le.1 (hXb k hkn ω)
              have hS1 := hSnn (k+1) ω
              by_cases h1 : ω ∈ G (j+1)
              · have h0 : ω ∈ G j := hGanti j h1
                simp only [hφ_def, hg1, hg2, if_pos h1, if_pos h0, Set.indicator_of_mem h0,
                  Pi.one_apply, hk1]
                rw [hS]; linarith
              · by_cases h0 : ω ∈ G j
                · have hB' : ω ∈ B := hGB j h0
                  simp only [hφ_def, hg1, hg2, if_neg h1, if_pos h0, if_pos hB',
                    Set.indicator_of_mem h0, Pi.one_apply]
                  have := hGlt j ω h0; have := hSnn k ω
                  have key : (S k ω + X (k+1) ω)^2 ≤ (2*h)^2 :=
                    pow_le_pow_left₀ (by linarith) (by linarith) 2
                  linarith
                · simp only [hφ_def, hg1, hg2, if_neg h1, if_neg h0, Set.indicator_of_notMem h0]
                  split_ifs <;> simp
            have e1 := pull k g1 (X (k+1)) (2*h) hg1sm hg1bd hX1
            have e2 := pull k g2 (fun ω => X (k+1) ω ^ 2) 1 hg2sm hg2bd hX2
            have hlow : a₁ * γ (k+1)^2 * P.real (G j) ≤
                ∫ ω, (g1 ω * (P[X (k+1) | ℱ k]) ω +
                  g2 ω * (P[fun ω => X (k+1) ω ^ 2 | ℱ k]) ω) ∂P := by
              have hc : ∫ ω, (G j).indicator (fun _ => a₁ * γ (k+1)^2) ω ∂P =
                  a₁ * γ (k+1)^2 * P.real (G j) := by
                rw [integral_indicator_const _ (hGm j), smul_eq_mul, mul_comm]
              rw [← hc]
              apply integral_mono_ae ((integrable_const _).indicator (hGm j)) (hint1'.add hint2')
              filter_upwards [h_iii k (by omega)] with ω hω
              by_cases h0 : ω ∈ G j
              · simp only [hg1, hg2, Set.indicator_of_mem h0, Pi.one_apply, Pi.add_apply]; linarith
              · simp [hg1, hg2, Set.indicator_of_notMem h0]
            have hmono : ∫ ω, (φ j ω + (g1 ω * X (k+1) ω + g2 ω * X (k+1) ω ^ 2)) ∂P ≤
                ∫ ω, φ (j+1) ω ∂P :=
              integral_mono ((hφint j).add (hint1.add hint2)) (hφint (j+1)) hpt
            have hint12 : Integrable (fun ω => g1 ω * X (k+1) ω + g2 ω * X (k+1) ω ^ 2) P :=
              hint1.add hint2
            rw [integral_add (hφint j) hint12, integral_add hint1 hint2, e1, e2] at hmono
            rw [integral_add hint1' hint2'] at hlow
            linarith
          have hind : ∀ j, a₁ * ∑ i ∈ Finset.range j, γ (n+i+1)^2 * P.real (G i) ≤
              ∫ ω, φ j ω ∂P := by
            intro j
            induction j with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
              apply integral_nonneg; intro ω; simp only [hφ_def]; split_ifs <;> positivity
            | succ j ih =>
              rw [Finset.sum_range_succ, mul_add]
              have := hstep j
              linarith
          intro j
          have h1 := hind j
          have h2 : ∫ ω, φ j ω ∂P ≤ (2*h)^2 * P.real B := by
            calc ∫ ω, φ j ω ∂P ≤ ∫ ω, (2*h)^2 * B.indicator 1 ω ∂P :=
                  integral_mono (hφint j) (((integrable_const (1:ℝ)).indicator hBm).const_mul _)
                    (hφle j)
              _ = (2*h)^2 * P.real B := by rw [integral_const_mul, integral_indicator_one hBm]
          have h3 : (α n - α (n+j)) * P.real (G j) ≤
              ∑ i ∈ Finset.range j, γ (n+i+1)^2 * P.real (G i) := by
            rw [← hα_tel n j, Finset.sum_mul]
            apply Finset.sum_le_sum
            intro i hi
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact measureReal_mono (hGanti' i j (by simp at hi; omega))
          linarith [mul_le_mul_of_nonneg_left h3 ha₁.le]
        have phase2 : ∀ j, (D + h/2)^2 * P.real (Dead j) ≤
            (D^2 + a₂ * α n) * P.real (B \ ⋂ i, G i) := by
          have hBm : ∀ j, MeasurableSet[ℱ (n+j)] B := fun j => ℱ.mono (by omega) _ hB
          obtain ⟨W, hW⟩ : ∃ W : Set Ω, W = B \ ⋂ i, G i := ⟨_, rfl⟩
          have hWmeas : MeasurableSet W := by
            rw [hW]; exact (ℱ.le n B hB).diff (MeasurableSet.iInter fun i => ℱ.le (n+i) _ (hGmeas i))
          have hM : 0 < M := by rw [hM_def]; linarith
          obtain ⟨ψ, hψ_def⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => (max (M - s) 0) ^ 2 := ⟨_, rfl⟩
          obtain ⟨ψ', hψ'_def⟩ : ∃ ψ' : ℝ → ℝ, ψ' = fun s => -2 * max (M - s) 0 := ⟨_, rfl⟩
          have hψc : Continuous ψ := by rw [hψ_def]; fun_prop
          have hψ'c : Continuous ψ' := by rw [hψ'_def]; fun_prop
          have taylor : ∀ s x, ψ (s + x) ≤ ψ s + ψ' s * x + x ^ 2 := by
            intro s x
            simp only [hψ_def, hψ'_def]
            have hu : M - s ≤ max (M - s) 0 := le_max_left _ _
            have hu0 : 0 ≤ max (M - s) 0 := le_max_right _ _
            rcases le_total (M - (s + x)) 0 with h1 | h1
            · rw [max_eq_right h1]
              linear_combination sq_nonneg (max (M - s) 0 - x)
            · rw [max_eq_left h1]
              have hw : (0:ℝ) ≤ max (M - s) 0 - x - (M - (s + x)) := by linarith
              linear_combination 2 * mul_nonneg h1 hw + sq_nonneg (max (M - s) 0 - x - (M - (s + x)))
          have hψnn : ∀ s, 0 ≤ ψ s := fun s => by rw [hψ_def]; exact sq_nonneg _
          have hψle : ∀ s, 0 ≤ s → ψ s ≤ M ^ 2 := by
            intro s hs
            simp only [hψ_def]
            have h1 : max (M - s) 0 ≤ M := max_le (by linarith) hM.le
            have h2 : 0 ≤ max (M - s) 0 := le_max_right _ _
            exact pow_le_pow_left₀ h2 h1 2
          have hψh : ∀ s, h ≤ s → ψ s ≤ D ^ 2 := by
            intro s hs
            simp only [hψ_def]
            have h1 : max (M - s) 0 ≤ D := max_le (by rw [hM_def] at *; linarith) hD.le
            have h2 : 0 ≤ max (M - s) 0 := le_max_right _ _
            exact pow_le_pow_left₀ h2 h1 2
          have hψL : ∀ s, s ≤ L → (D + h/2) ^ 2 ≤ ψ s := by
            intro s hs
            simp only [hψ_def]
            have h1 : D + h/2 ≤ max (M - s) 0 := le_trans (by rw [hM_def, hL_def] at *; linarith)
              (le_max_left _ _)
            exact pow_le_pow_left₀ (by positivity) h1 2
          have hψ'b : ∀ s, 0 ≤ s → |ψ' s| ≤ 2 * M := by
            intro s hs
            simp only [hψ'_def]
            have h1 : max (M - s) 0 ≤ M := max_le (by linarith) hM.le
            have h2 : 0 ≤ max (M - s) 0 := le_max_right _ _
            rw [abs_le]; constructor <;> linarith
          have hψ'np : ∀ s, ψ' s ≤ 0 := by
            intro s; simp only [hψ'_def]
            have h2 : 0 ≤ max (M - s) 0 := le_max_right _ _
            linarith
          -- set-theoretic facts
          have hGsucc : ∀ j ω, ω ∈ G (j+1) ↔ ω ∈ G j ∧ S (n+(j+1)) ω < h := by
            intro j ω
            constructor
            · rintro ⟨hB', hall⟩
              exact ⟨⟨hB', fun i hi => hall i (by omega)⟩, hall (j+1) le_rfl⟩
            · rintro ⟨⟨hB', hall⟩, hlast⟩
              refine ⟨hB', fun i hi => ?_⟩
              rcases Nat.lt_or_ge i (j+1) with h1 | h1
              · exact hall i (by omega)
              · obtain rfl : i = j+1 := by omega
                exact hlast
          have hnotG : ∀ j ω, ω ∈ B → ω ∉ G j → ∃ i ≤ j, h ≤ S (n+i) ω := by
            intro j ω hB' hnG
            by_contra hc
            push_neg at hc
            exact hnG ⟨hB', hc⟩
          have hDeadsucc : ∀ j ω, ω ∈ Dead (j+1) ↔
              ω ∈ Dead j ∨ (ω ∈ B \ G j ∧ S (n+(j+1)) ω ≤ L) := by
            intro j ω
            constructor
            · rintro ⟨hB', i, l, hil, hlj, hi, hl⟩
              rcases Nat.lt_or_ge l (j+1) with h1 | h1
              · exact Or.inl ⟨hB', i, l, hil, by omega, hi, hl⟩
              · obtain rfl : l = j+1 := by omega
                refine Or.inr ⟨⟨hB', fun hG => ?_⟩, hl⟩
                have := hG.2 i (by omega)
                linarith
            · rintro (⟨hB', i, l, hil, hlj, hi, hl⟩ | ⟨⟨hB', hnG⟩, hl⟩)
              · exact ⟨hB', i, l, hil, by omega, hi, hl⟩
              · obtain ⟨i, hi, hSi⟩ := hnotG j ω hB' hnG
                exact ⟨hB', i, j+1, by omega, le_rfl, hSi, hl⟩
          have hDeadEnt : ∀ j ω, ω ∈ Dead j → ω ∈ B \ G j := by
            rintro j ω ⟨hB', i, l, hil, hlj, hi, hl⟩
            exact ⟨hB', fun hG => by have := hG.2 i (by omega); linarith⟩
          have hEntW : ∀ j, B \ G j ⊆ W := fun j ω hω => by
            rw [hW]; exact ⟨hω.1, fun hI => hω.2 (Set.mem_iInter.1 hI j)⟩
          have hDeadW : ∀ j, Dead j ⊆ W := fun j ω hω => hEntW j (hDeadEnt j ω hω)
          have hLive : ∀ j ω, ω ∈ B \ G j → ω ∉ Dead j → L < S (n+j) ω := by
            intro j ω hω hnd
            by_contra hcon
            push_neg at hcon
            obtain ⟨i, hi, hSi⟩ := hnotG j ω hω.1 hω.2
            rcases Nat.lt_or_ge i j with h1 | h1
            · exact hnd ⟨hω.1, i, j, h1, le_rfl, hSi, hcon⟩
            · obtain rfl : i = j := by omega
              rw [hL_def] at hcon
              linarith
          have hEntm : ∀ j, MeasurableSet[ℱ (n+j)] (B \ G j) := fun j => (hBm j).diff (hGmeas j)
          have hLivem : ∀ j, MeasurableSet[ℱ (n+j)] ((B \ G j) \ Dead j) :=
            fun j => (hEntm j).diff (hDeadmeas j)
          -- the potential
          obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → Ω → ℝ, ∀ j ω, χ j ω = (Dead j).indicator (fun _ => (D + h/2) ^ 2 - D ^ 2) ω +
              ((B \ G j) \ Dead j).indicator (fun ω => ψ (S (n+j) ω) - D ^ 2) ω :=
            ⟨_, fun _ _ => rfl⟩
          have hχint : ∀ j, Integrable (χ j) P := by
            intro j
            have hf : Integrable (fun ω => ψ (S (n+j) ω) - D ^ 2) P := by
              refine Integrable.of_bound ?_ (M ^ 2 + D ^ 2) (ae_of_all _ (fun ω => ?_))
              · exact ((hψc.comp_stronglyMeasurable ((hSmeas (n+j)).mono (ℱ.le _))).sub
                  stronglyMeasurable_const).aestronglyMeasurable
              · have h1 := hψnn (S (n+j) ω)
                have h2 := hψle (S (n+j) ω) (hSnn _ _)
                have h3 := sq_nonneg D
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
            have : χ j = fun ω => (Dead j).indicator (fun _ => (D + h/2) ^ 2 - D ^ 2) ω +
                ((B \ G j) \ Dead j).indicator (fun ω => ψ (S (n+j) ω) - D ^ 2) ω :=
              funext (hχ j)
            rw [this]
            exact ((integrable_const ((D + h/2) ^ 2 - D ^ 2)).indicator (ℱ.le _ _ (hDeadmeas j))).add
              (hf.indicator (ℱ.le _ _ (hLivem j)))
          obtain ⟨g1, hg1_def⟩ : ∃ g1 : ℕ → Ω → ℝ, g1 = fun j =>
              ((B \ G j) \ Dead j).indicator (fun ω => ψ' (S (n+j) ω)) := ⟨_, rfl⟩
          obtain ⟨g2, hg2_def⟩ : ∃ g2 : ℕ → Ω → ℝ, g2 = fun j =>
              ((B \ G j) \ Dead j).indicator (fun _ => (1:ℝ)) := ⟨_, rfl⟩
          have step_pt : ∀ j ω, χ (j+1) ω ≤ χ j ω + (g1 j ω * X (n+j+1) ω +
              g2 j ω * X (n+j+1) ω ^ 2) := by
            intro j ω
            have hS' : S (n + (j+1)) ω = S (n+j) ω + X (n+j+1) ω := hSX (n+j) ω
            have hT := taylor (S (n+j) ω) (X (n+j+1) ω)
            rw [← hS'] at hT
            rw [hχ, hχ]
            simp only [hg1_def, hg2_def]
            by_cases hd : ω ∈ Dead j
            · have hd' : ω ∈ Dead (j+1) := (hDeadsucc j ω).2 (Or.inl hd)
              have hl : ω ∉ (B \ G j) \ Dead j := fun h' => h'.2 hd
              have hl' : ω ∉ (B \ G (j+1)) \ Dead (j+1) := fun h' => h'.2 hd'
              rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd, Set.indicator_of_notMem hl,
                Set.indicator_of_notMem hl', Set.indicator_of_notMem hl,
                Set.indicator_of_notMem hl]
              simp
            · rw [Set.indicator_of_notMem hd]
              by_cases he : ω ∈ B \ G j
              · have hl : ω ∈ (B \ G j) \ Dead j := ⟨he, hd⟩
                have he' : ω ∈ B \ G (j+1) := ⟨he.1, fun hG => he.2 ((hGsucc j ω).1 hG).1⟩
                rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl, Set.indicator_of_mem hl]
                by_cases hL' : S (n+(j+1)) ω ≤ L
                · have hd' : ω ∈ Dead (j+1) := (hDeadsucc j ω).2 (Or.inr ⟨he, hL'⟩)
                  have hl' : ω ∉ (B \ G (j+1)) \ Dead (j+1) := fun h' => h'.2 hd'
                  rw [Set.indicator_of_mem hd', Set.indicator_of_notMem hl']
                  have := hψL _ hL'
                  linarith
                · have hd' : ω ∉ Dead (j+1) := fun h' => by
                    rcases (hDeadsucc j ω).1 h' with h'' | h''
                    · exact hd h''
                    · exact hL' h''.2
                  have hl' : ω ∈ (B \ G (j+1)) \ Dead (j+1) := ⟨he', hd'⟩
                  rw [Set.indicator_of_notMem hd', Set.indicator_of_mem hl']
                  linarith
              · have hl : ω ∉ (B \ G j) \ Dead j := fun h' => he h'.1
                rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem hl,
                  Set.indicator_of_notMem hl]
                have hd' : ω ∉ Dead (j+1) := fun h' => by
                  rcases (hDeadsucc j ω).1 h' with h'' | h''
                  · exact hd h''
                  · exact he h''.1
                rw [Set.indicator_of_notMem hd']
                by_cases he' : ω ∈ B \ G (j+1)
                · have hl' : ω ∈ (B \ G (j+1)) \ Dead (j+1) := ⟨he', hd'⟩
                  rw [Set.indicator_of_mem hl']
                  have hGj : ω ∈ G j := by
                    by_contra hc; exact he ⟨he'.1, hc⟩
                  have hSh : h ≤ S (n+(j+1)) ω := by
                    by_contra hc
                    push_neg at hc
                    exact he'.2 ((hGsucc j ω).2 ⟨hGj, hc⟩)
                  have := hψh _ hSh
                  linarith
                · have hl' : ω ∉ (B \ G (j+1)) \ Dead (j+1) := fun h' => he' h'.1
                  rw [Set.indicator_of_notMem hl']
                  simp
          have step_int : ∀ j, ∫ ω, χ (j+1) ω ∂P ≤
              ∫ ω, χ j ω ∂P + a₂ * γ (n+j+1) ^ 2 * P.real W := by
            intro j
            have hk : n ≤ n + j := by omega
            have hg1m : StronglyMeasurable[ℱ (n+j)] (g1 j) := by
              rw [hg1_def]; exact (hψ'c.comp_stronglyMeasurable (hSmeas (n+j))).indicator (hLivem j)
            have hg2m : StronglyMeasurable[ℱ (n+j)] (g2 j) := by
              rw [hg2_def]; exact stronglyMeasurable_const.indicator (hLivem j)
            have hg1b : ∀ ω, |g1 j ω| ≤ 2 * M := by
              intro ω
              simp only [hg1_def, Set.indicator_apply]
              split_ifs
              · exact hψ'b _ (hSnn _ _)
              · simp; linarith
            have hg2b : ∀ ω, |g2 j ω| ≤ 1 := by
              intro ω
              simp only [hg2_def, Set.indicator_apply]
              split_ifs <;> simp
            have hI1 : Integrable (fun ω => g1 j ω * X (n+j+1) ω) P :=
              (hXint (n+j) hk).bdd_mul (hg1m.mono (ℱ.le (n+j))).aestronglyMeasurable
                (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hg1b ω))
            have hI2 : Integrable (fun ω => g2 j ω * X (n+j+1) ω ^ 2) P :=
              (hX2int (n+j) hk).bdd_mul (hg2m.mono (ℱ.le (n+j))).aestronglyMeasurable
                (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hg2b ω))
            have hp1 := pull (n+j) (g1 j) (X (n+j+1)) (2 * M) hg1m hg1b (hXint (n+j) hk)
            have hp2 := pull (n+j) (g2 j) (fun ω => X (n+j+1) ω ^ 2) 1 hg2m hg2b
              (hX2int (n+j) hk)
            have hA1 : ∫ ω, g1 j ω * (P[X (n+j+1) | ℱ (n+j)]) ω ∂P ≤ 0 := by
              apply integral_nonpos_of_ae
              filter_upwards [h_ii (n+j) (by omega)] with ω hω
              simp only [hg1_def, Set.indicator_apply, Pi.zero_apply]
              split_ifs with hl
              · have hS := hLive j ω hl.1 hl.2
                have hεS : ε (n+j) < S (n+j) ω := lt_of_le_of_lt (hεL (n+j) hk) hS
                exact mul_nonpos_of_nonpos_of_nonneg (hψ'np _) (hω hεS)
              · simp
            have hA2 : ∫ ω, g2 j ω * (P[fun ω => X (n+j+1) ω ^ 2 | ℱ (n+j)]) ω ∂P ≤
                a₂ * γ (n+j+1) ^ 2 * P.real W := by
              have hI : Integrable (fun ω => g2 j ω * (P[fun ω => X (n+j+1) ω ^ 2 | ℱ (n+j)]) ω) P :=
                integrable_condExp.bdd_mul (hg2m.mono (ℱ.le (n+j))).aestronglyMeasurable
                  (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hg2b ω))
              have hc : Integrable (((B \ G j) \ Dead j).indicator (fun _ => a₂ * γ (n+j+1) ^ 2)) P :=
                (integrable_const _).indicator (ℱ.le _ _ (hLivem j))
              calc _ ≤ ∫ ω, ((B \ G j) \ Dead j).indicator (fun _ => a₂ * γ (n+j+1) ^ 2) ω ∂P := by
                    apply integral_mono_ae hI hc
                    filter_upwards [h_iv (n+j) (by omega)] with ω hω
                    simp only [hg2_def, Set.indicator_apply]
                    split_ifs
                    · simpa using hω
                    · simp
                _ = P.real ((B \ G j) \ Dead j) * (a₂ * γ (n+j+1) ^ 2) := by
                    rw [integral_indicator_const _ (ℱ.le _ _ (hLivem j)), smul_eq_mul]
                _ ≤ P.real W * (a₂ * γ (n+j+1) ^ 2) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact measureReal_mono (fun ω hω => hEntW j hω.1)
                _ = a₂ * γ (n+j+1) ^ 2 * P.real W := by ring
            have hI12 : Integrable (fun ω => g1 j ω * X (n+j+1) ω + g2 j ω * X (n+j+1) ω ^ 2) P :=
              hI1.add hI2
            have hIall : Integrable (fun ω => χ j ω + (g1 j ω * X (n+j+1) ω +
                g2 j ω * X (n+j+1) ω ^ 2)) P := (hχint j).add hI12
            have e1 : ∫ ω, (χ j ω + (g1 j ω * X (n+j+1) ω + g2 j ω * X (n+j+1) ω ^ 2)) ∂P =
                ∫ ω, χ j ω ∂P + ∫ ω, (g1 j ω * X (n+j+1) ω + g2 j ω * X (n+j+1) ω ^ 2) ∂P :=
              integral_add (hχint j) hI12
            have e2 : ∫ ω, (g1 j ω * X (n+j+1) ω + g2 j ω * X (n+j+1) ω ^ 2) ∂P =
                ∫ ω, g1 j ω * X (n+j+1) ω ∂P + ∫ ω, g2 j ω * X (n+j+1) ω ^ 2 ∂P :=
              integral_add hI1 hI2
            have hmono : ∫ ω, χ (j+1) ω ∂P ≤ ∫ ω, (χ j ω + (g1 j ω * X (n+j+1) ω +
                g2 j ω * X (n+j+1) ω ^ 2)) ∂P := by
              apply integral_mono (hχint (j+1)) hIall
              intro ω
              exact step_pt j ω
            linarith
          have hχ0 : ∫ ω, χ 0 ω ∂P ≤ 0 := by
            apply integral_nonpos
            intro ω
            rw [hχ]
            have hd : ω ∉ Dead 0 := by
              rintro ⟨_, i, l, hil, hl, _⟩; omega
            rw [Set.indicator_of_notMem hd, Pi.zero_apply]
            simp only [Set.indicator_apply]
            split_ifs with hl
            · obtain ⟨i, hi, hSi⟩ := hnotG 0 ω hl.1.1 hl.1.2
              obtain rfl : i = 0 := by omega
              have := hψh _ hSi
              linarith
            · simp
          have hind : ∀ j, ∫ ω, χ j ω ∂P ≤
              a₂ * (∑ i ∈ Finset.range j, γ (n + i + 1) ^ 2) * P.real W := by
            intro j
            induction j with
            | zero => simpa using hχ0
            | succ j ih =>
              rw [Finset.sum_range_succ]
              have := step_int j
              linarith
          have hlow : ∀ j ω, (D + h/2) ^ 2 * (Dead j).indicator 1 ω - D ^ 2 * W.indicator 1 ω
              ≤ χ j ω := by
            intro j ω
            rw [hχ]
            by_cases hd : ω ∈ Dead j
            · have hl : ω ∉ (B \ G j) \ Dead j := fun h' => h'.2 hd
              rw [Set.indicator_of_mem hd, Set.indicator_of_mem hd, Set.indicator_of_notMem hl,
                Set.indicator_of_mem (hDeadW j hd)]
              simp
            · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem hd]
              by_cases hl : ω ∈ (B \ G j) \ Dead j
              · rw [Set.indicator_of_mem hl, Set.indicator_of_mem (hEntW j hl.1)]
                have := hψnn (S (n+j) ω)
                simp; linarith
              · rw [Set.indicator_of_notMem hl]
                have : 0 ≤ W.indicator (1 : Ω → ℝ) ω := by
                  simp only [Set.indicator_apply]; split_ifs <;> simp
                linarith [mul_nonneg (sq_nonneg D) this]
          intro j
          rw [← hW]
          have hi1 : Integrable (fun ω => (D + h/2) ^ 2 * (Dead j).indicator (1 : Ω → ℝ) ω) P :=
            ((integrable_const (1:ℝ)).indicator (ℱ.le _ _ (hDeadmeas j))).const_mul _
          have hi2 : Integrable (fun ω => D ^ 2 * W.indicator (1 : Ω → ℝ) ω) P :=
            ((integrable_const (1:ℝ)).indicator hWmeas).const_mul _
          have hli : ∫ ω, ((D + h/2) ^ 2 * (Dead j).indicator 1 ω - D ^ 2 * W.indicator 1 ω) ∂P
              ≤ ∫ ω, χ j ω ∂P := by
            exact integral_mono (hi1.sub hi2) (hχint j) (hlow j)
          rw [integral_sub hi1 hi2, integral_const_mul,
            integral_const_mul, integral_indicator_one (ℱ.le _ _ (hDeadmeas j)),
            integral_indicator_one hWmeas] at hli
          have h1 := hind j
          rw [hα_tel] at h1
          have hPW : 0 ≤ P.real W := measureReal_nonneg
          have h2 : a₂ * (α n - α (n + j)) * P.real W ≤ a₂ * α n * P.real W := by
            have := hα_nonneg (n+j)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha₂.le) hPW
          linarith
        obtain ⟨j0, hj0⟩ : ∃ j0, α (n + j0) ≤ α n / 2 := by
          have h1 := (hα_lim.comp (tendsto_add_atTop_nat n)).eventually
            (ge_mem_nhds (half_pos (hα_pos n)))
          obtain ⟨j, hj⟩ := h1.exists
          exact ⟨j, by simpa [Function.comp, add_comm] using hj⟩
        have hG0 : P.real (G j0) ≤ P.real B / 2 := by
          have h1 := phase1 j0
          have h4 : (2*h)^2 = a₁/4 * α n := by
            rw [hh_def, mul_pow, mul_pow, Real.sq_sqrt (hα_nonneg n), hb2]; ring
          rw [h4] at h1
          have hp : 0 ≤ P.real (G j0) := measureReal_nonneg
          have h5 : a₁ * (α n / 2) * P.real (G j0) ≤ a₁ * (α n - α (n + j0)) * P.real (G j0) := by
            gcongr; linarith
          have h7 : 0 < a₁ * α n := mul_pos ha₁ (hα_pos n)
          have h8 : (a₁ * α n) * (P.real (G j0) / 2) ≤ (a₁ * α n) * (P.real B / 4) := by
            linear_combination (h5.trans h1)
          have := le_of_mul_le_mul_left h8 h7
          linarith
        have hDead : ∀ j, P.real (Dead j) ≤ ρ * P.real (B \ ⋂ i, G i) := by
          intro j
          have h1 := phase2 j
          have e1 : (D + h/2)^2 = (d + b/2)^2 * α n := by
            have hs : Real.sqrt (α n) ^ 2 = α n := Real.sq_sqrt (hα_nonneg n)
            rw [hD_def, hh_def]; linear_combination (d + b/2)^2 * hs
          have e2 : D^2 + a₂ * α n = (d^2 + a₂) * α n := by
            rw [hD_def, mul_pow, Real.sq_sqrt (hα_nonneg n)]; ring
          rw [e1, e2] at h1
          rw [hρ_def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h7 := hα_pos n
          have h9 : α n * (P.real (Dead j) * (d + b / 2) ^ 2) ≤
              α n * ((d ^ 2 + a₂) * P.real (B \ ⋂ i, G i)) := by
            linear_combination h1
          exact le_of_mul_le_mul_left h9 h7
        have hDmono : Monotone Dead := by
          intro j k hjk ω hω
          obtain ⟨hB', i, l, hil, hlj, h1, h2⟩ := hω
          exact ⟨hB', i, l, hil, hlj.trans hjk, h1, h2⟩
        have hUnion : P.real (⋃ j, Dead j) ≤ ρ * P.real (B \ ⋂ i, G i) := by
          have h1 := tendsto_measure_iUnion_atTop (μ := P) hDmono
          have h2 : Tendsto (fun j => P.real (Dead j)) atTop (nhds (P.real (⋃ j, Dead j))) := by
            simp only [measureReal_def]
            exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h1
          exact le_of_tendsto' h2 hDead
        have hsub : A ∩ B ⊆ (⋂ i, G i) ∪ ⋃ j, Dead j := by
          rintro ω ⟨hA, hB'⟩
          by_cases hω : ω ∈ ⋂ i, G i
          · exact Or.inl hω
          right
          simp only [Set.mem_iInter, hG_def, Set.mem_inter_iff, Set.mem_setOf_eq, not_forall,
            not_and, not_lt] at hω
          obtain ⟨i, hi⟩ := hω
          obtain ⟨i', hi'1, hi'2⟩ := hi hB'
          have hT : Tendsto (fun k => S (k + n) ω) atTop (nhds 0) :=
            (show Tendsto (fun k => S k ω) atTop (nhds 0) from hA).comp (tendsto_add_atTop_nat n)
          obtain ⟨K, hK⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds (half_pos hh)))
          refine Set.mem_iUnion.2 ⟨max K (i' + 1), hB', i', max K (i' + 1), by omega, le_rfl, hi'2, ?_⟩
          have := hK (max K (i' + 1)) (le_max_left _ _)
          rw [add_comm] at this
          exact this.le
        have hGm : MeasurableSet (⋂ i, G i) := MeasurableSet.iInter fun i => ℱ.le _ _ (hGmeas i)
        have hGB : (⋂ i, G i) ⊆ B := Set.iInter_subset_of_subset 0 Set.inter_subset_left
        have hdiff : P.real (B \ ⋂ i, G i) = P.real B - P.real (⋂ i, G i) := measureReal_diff hGB hGm
        have hx : P.real (⋂ i, G i) ≤ P.real (G j0) := measureReal_mono (Set.iInter_subset _ j0)
        have hfin : P.real (A ∩ B) ≤ P.real (⋂ i, G i) + P.real (⋃ j, Dead j) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
        rw [hdiff] at hUnion
        have h10 := mul_le_mul_of_nonneg_left (hx.trans hG0) (sub_nonneg.2 hρ1.le)
        linarith
      -- Lévy upward
      obtain ⟨N, hN⟩ := core
      set f : Ω → ℝ := A.indicator 1 with hf_def
      have hAmeas : MeasurableSet[⨆ n, ℱ n] A := by
        rw [hA_def]
        exact measurableSet_tendsto (nhds 0)
          (fun n => ((hSmeas n).mono (le_iSup (fun n => (ℱ n : MeasurableSpace Ω)) n)).measurable)
      have hfint : Integrable f P := (integrable_const (1:ℝ)).indicator (le_iSup (fun n => ℱ n) 0 |>.trans (iSup_le fun n => ℱ.le n) |> fun _ => (iSup_le fun n => ℱ.le n) A hAmeas)
      have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (P[f | ℱ n]) ω) atTop (nhds (f ω)) := by
        have h1 := tendsto_ae_condExp (ℱ := ℱ) (μ := P) f
        have h2 : P[f | ⨆ n, ℱ n] = f := by
          apply condExp_of_stronglyMeasurable (iSup_le fun n => ℱ.le n)
          · exact (stronglyMeasurable_one.indicator hAmeas)
          · exact hfint
        rw [h2] at h1; exact h1
      have hbound : ∀ n, N ≤ n → ∀ᵐ ω ∂P, (P[f | ℱ n]) ω ≤ (1 + ρ) / 2 := by
        intro n hn
        set B : Set Ω := {ω | (1 + ρ) / 2 < (P[f | ℱ n]) ω} with hB_def
        have hBm : MeasurableSet[ℱ n] B :=
          measurableSet_lt stronglyMeasurable_const.measurable stronglyMeasurable_condExp.measurable
        have hBm' : MeasurableSet B := ℱ.le n B hBm
        have hcore := hN n hn B hBm
        have hint : ∫ ω in B, (P[f | ℱ n]) ω ∂P = P.real (A ∩ B) := by
          have hAm : MeasurableSet A := (iSup_le fun n => ℱ.le n) A hAmeas
          rw [setIntegral_condExp (ℱ.le n) hfint hBm, hf_def, integral_indicator_one hAm,
            measureReal_def, measureReal_def, Measure.restrict_apply hAm]
        have hPB : P B = 0 := by
          by_contra hne
          have := setIntegral_gt_gt (μ := P) (f := P[f | ℱ n]) (R := (1 + ρ) / 2) (by linarith)
            integrable_condExp.integrableOn hne
          rw [← hB_def, hint] at this
          linarith
        rw [ae_iff]
        simpa [hB_def, not_le] using hPB
      have hfle : ∀ᵐ ω ∂P, f ω ≤ (1 + ρ) / 2 := by
        have hb' : ∀ᵐ ω ∂P, ∀ n, N ≤ n → (P[f | ℱ n]) ω ≤ (1 + ρ) / 2 :=
          ae_all_iff.2 (fun n => if h : N ≤ n then (hbound n h).mono (fun ω hω _ => hω)
            else ae_of_all _ (fun ω h' => absurd h' h))
        filter_upwards [hlim, hb'] with ω h1 h2
        exact le_of_tendsto h1 (eventually_atTop.2 ⟨N, fun n hn => h2 n hn⟩)
      have : ∀ᵐ ω ∂P, ω ∉ A := by
        filter_upwards [hfle] with ω hω hA
        simp [hf_def, Set.indicator_of_mem hA] at hω
        linarith
      exact measure_eq_zero_iff_ae_notMem.2 this
