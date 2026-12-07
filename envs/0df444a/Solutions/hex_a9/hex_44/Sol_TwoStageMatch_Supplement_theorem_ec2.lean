-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_ec2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:08:51.771646+00:00
-- url     : https://prove2.me/submissions/810177d6-a5d0-4db5-8499-96e3fc036d78

import Mathlib
import Definitions.hex_51.hex_c0.Def_TwoStageMatch_Supplement_Algorithm4

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Theorem EC.2, corrected** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.ec9; proof
pp.ec10–ec13). Printed: for any differentiable, monotone increasing and strictly convex function
`g : ℝ → ℝ`, under Assumption EC.1 with `γ ∈ [0, 1]`, Algorithm 4 is `(γ + β(1 − γ)²)`-competitive
against `OPT_offline`.

Stated with the repaired constant: on every unweighted instance (`w_j = 1`) satisfying Assumption
EC.1 with `γ ∈ [0, 1]`, for `β ∈ [0, 1]` and every run of Algorithm 4,
`𝔼[|M₁ ∪ M₂|] ≥ (min_{t ∈ [γ, 1]} (t + β(1 − t)²)) · OPT_offline`.

The minimum equals the printed `γ + β(1 − γ)²` exactly when `γ ≥ 1 − 1/(2β)` (always when
`β ≤ 1/2`). For smaller `γ` the printed statement is false: with `D₁ = {a}`, `S = {1, 2}`, `a`
adjacent to both, `D₂ = {b}` adjacent to `1`, `π_b = 1`, `β = 1`, Algorithm 4 gets `3/2` against
`OPT_offline = 2`, Assumption EC.1 holds for every `γ ≤ 1/2`, and `γ + (1 − γ)² > 3/4` for
`γ < 1/2`; the repaired constant is `3/4` there.

**Formalization Note.** The minimum is `⨅ t ∈ [γ, 1]`, a nonempty compact set on which the
function is bounded below, so it is attained. Algorithm 4's runs and Assumption EC.1 are as in
`Def_TwoStageMatch_Supplement_Algorithm4`. -/
theorem solution (g : ℝ → ℝ) (hgd : Differentiable ℝ g) (hgm : Monotone g)
    (hgc : StrictConvexOn ℝ Set.univ g) (γ β : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {D₁ D₂ S : Type*} [Fintype D₁] [Fintype D₂] [Fintype S] [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq S] (I : Instance D₁ D₂ S) (hw : ∀ j, I.w j = 1) (hA : AssumptionEC1 I γ)
    (r : Run4 I g β) :
    (⨅ t : Set.Icc γ 1, ((t : ℝ) + β * (1 - (t : ℝ)) ^ 2)) * optOffline I ≤ r.value := by
      classical
      -- scalar part
      have hscal : ∃ ν c : ℝ, 0 ≤ ν ∧ ν ≤ 1 ∧
          (⨅ t : Set.Icc γ 1, ((t : ℝ) + β * (1 - (t : ℝ)) ^ 2)) ≤ c ∧
          c - (1 - ν) * γ ≤ β ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 → c - (1 - ν) * γ ≤ ν * y + β * (1 - y) ^ 2 := by
        have hbdd : BddBelow (Set.range fun t : Set.Icc γ 1 => ((t : ℝ) + β * (1 - (t : ℝ)) ^ 2)) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨t, rfl⟩
          have : (0:ℝ) ≤ t := le_trans hγ0 t.2.1
          positivity
        by_cases hcase : 2 * β * (1 - γ) ≤ 1
        · refine ⟨2 * β * (1 - γ), γ + β * (1 - γ) ^ 2, by nlinarith, hcase, ?_, ?_, ?_⟩
          · exact ciInf_le hbdd ⟨γ, le_refl γ, hγ1⟩
          · nlinarith [mul_nonneg hβ0 (sq_nonneg γ)]
          · intro y _ _; nlinarith [mul_nonneg hβ0 (sq_nonneg (y - γ))]
        · push Not at hcase
          have hβp : 0 < β := by
            by_contra h; push Not at h
            have : β = 0 := le_antisymm h hβ0
            subst this; linarith
          set t := 1 - 1 / (2 * β) with ht
          have h2b : 2 * β * (1 - t) = 1 := by rw [ht]; field_simp; ring
          have htγ : γ ≤ t := by
            by_contra h; push Not at h
            nlinarith
          have ht1 : t ≤ 1 := by
            rw [ht]; have : 0 < 1 / (2 * β) := by positivity
            linarith
          refine ⟨1, t + β * (1 - t) ^ 2, by norm_num, le_refl _, ?_, ?_, ?_⟩
          · exact ciInf_le hbdd ⟨t, htγ, ht1⟩
          · nlinarith [sq_nonneg (2 * β * t - (2*β -1)), sq_nonneg (1 - t), sq_nonneg (2*β - 1)]
          · intro y _ _; nlinarith [sq_nonneg (y - t)]
      obtain ⟨ν, c, hν0, hν1, hcinf, hdβ, hd⟩ := hscal
      have hgs : StrictMono g := by
        intro a b hab
        by_contra h
        push Not at h
        have h1 := hgc.2 (Set.mem_univ a) (Set.mem_univ b) (ne_of_lt hab)
          (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 : g a ≤ g (1/2 * a + 1/2 * b) := hgm (by linarith)
        linarith
      set x := r.alg1.x with hx
      set ρ := r.alg1.ρ with hρ
      have hfeas : IsFeasible I x := r.alg1.x_opt.1
      have hmin : ∀ x' : D₁ → S → ℝ, IsFeasible I x' → objective I g x ≤ objective I g x' :=
        fun x' hx' => r.alg1.x_opt.2 hx'
      have hobj : ∀ x' : D₁ → S → ℝ, objective I g x' = ∑ j, g (1 - ∑ i, x' i j) := by
        intro x'; simp [objective, hw]
      set y : S → ℝ := fun j => ∑ i, x i j with hy
      have hy0 : ∀ j, 0 ≤ y j := fun j => Finset.sum_nonneg (fun i _ => hfeas.1 i j)
      have hy1 : ∀ j, y j ≤ 1 := fun j => hfeas.2.2.2 j
      -- L1
      have hL1 : ∀ i j, I.E (Sum.inl i) j → ∑ j', x i j' < 1 → y j = 1 := by
        intro i j hE hlt
        by_contra hne
        have hyl : y j < 1 := lt_of_le_of_ne (hy1 j) hne
        set ε := min (1 - y j) (1 - ∑ j', x i j') with hε
        have hεp : 0 < ε := lt_min (by linarith) (by linarith)
        set x' : D₁ → S → ℝ := fun i₀ j₀ => x i₀ j₀ + if i₀ = i ∧ j₀ = j then ε else 0 with hx'
        have hrow : ∀ i₀, ∑ j₀, x' i₀ j₀ = ∑ j₀, x i₀ j₀ + if i₀ = i then ε else 0 := by
          intro i₀
          simp only [hx', Finset.sum_add_distrib]
          by_cases h : i₀ = i
          · subst h; simp
          · simp [h]
        have hcol : ∀ j₀, ∑ i₀, x' i₀ j₀ = y j₀ + if j₀ = j then ε else 0 := by
          intro j₀
          simp only [hx', Finset.sum_add_distrib, hy]
          by_cases h : j₀ = j
          · subst h; simp
          · simp [h]
        have hf' : IsFeasible I x' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i₀ j₀; simp only [hx']; have := hfeas.1 i₀ j₀; split_ifs <;> linarith
          · intro i₀ j₀ hne'
            simp only [hx']
            rw [hfeas.2.1 i₀ j₀ hne']
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; exact absurd hE hne'
            · simp
          · intro i₀; rw [hrow]; have := hfeas.2.2.1 i₀
            split_ifs with h
            · subst h; have := min_le_right (1 - y j) (1 - ∑ j', x i₀ j'); linarith
            · linarith
          · intro j₀; rw [hcol]
            split_ifs with h
            · subst h; have := min_le_left (1 - y j₀) (1 - ∑ j', x i j'); linarith
            · simpa using hy1 j₀
        have hle := hmin x' hf'
        rw [hobj, hobj] at hle
        have hlt2 : ∑ j₀, g (1 - ∑ i₀, x' i₀ j₀) < ∑ j₀, g (1 - ∑ i₀, x i₀ j₀) := by
          apply Finset.sum_lt_sum
          · intro j₀ _
            rw [hcol]
            split_ifs
            · exact hgm (by linarith)
            · simp [hy]
          · refine ⟨j, Finset.mem_univ _, ?_⟩
            rw [hcol]; simp only [if_true]
            exact hgs (by simp [hy]; linarith)
        linarith
      -- L2
      have hL2 : ∀ i j j', I.E (Sum.inl i) j → 0 < x i j' → y j' ≤ y j := by
        intro i j j' hE hpos
        by_contra hlt0
        push Not at hlt0
        have hjj : j ≠ j' := by rintro rfl; exact lt_irrefl _ hlt0
        set ε := min (x i j') ((y j' - y j) / 2) with hε
        have hεp : 0 < ε := lt_min hpos (by linarith)
        have hε1 : ε ≤ x i j' := min_le_left _ _
        have hε2 : ε ≤ (y j' - y j) / 2 := min_le_right _ _
        set x' : D₁ → S → ℝ := fun i₀ j₀ => x i₀ j₀ +
          if i₀ = i then ((if j₀ = j then ε else 0) - (if j₀ = j' then ε else 0)) else 0 with hx'
        have hrow : ∀ i₀, ∑ j₀, x' i₀ j₀ = ∑ j₀, x i₀ j₀ := by
          intro i₀
          simp only [hx', Finset.sum_add_distrib]
          by_cases h : i₀ = i
          · subst h; simp [Finset.sum_sub_distrib]
          · simp [h]
        have hcol : ∀ j₀, ∑ i₀, x' i₀ j₀ =
            y j₀ + ((if j₀ = j then ε else 0) - (if j₀ = j' then ε else 0)) := by
          intro j₀
          simp only [hx', Finset.sum_add_distrib, hy]
          simp
        have hf' : IsFeasible I x' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i₀ j₀; simp only [hx']; have := hfeas.1 i₀ j₀
            split_ifs with h1 h2 h3 h3 <;> (try subst h1) <;> (try subst h2) <;> (try subst h3) <;>
              first | linarith | (exact absurd rfl hjj)
          · intro i₀ j₀ hne'
            simp only [hx']
            rw [hfeas.2.1 i₀ j₀ hne']
            split_ifs with h1 h2 h3 h3
            · subst h1; subst h2; exact absurd hE hne'
            · subst h1; subst h2; exact absurd hE hne'
            · subst h1; subst h3
              exfalso; have := hfeas.2.1 i₀ j₀ hne'; linarith
            · simp
            · simp
          · intro i₀; rw [hrow]; exact hfeas.2.2.1 i₀
          · intro j₀; rw [hcol]
            split_ifs with h1 h2 h2
            · exact absurd (h1.symm.trans h2) hjj
            · subst h1; have := hy1 j'; linarith
            · have := hy1 j₀; linarith
            · simpa using hy1 j₀
        have hle := hmin x' hf'
        rw [hobj, hobj] at hle
        have hsplit : ∑ j₀, g (1 - ∑ i₀, x' i₀ j₀) - ∑ j₀, g (1 - ∑ i₀, x i₀ j₀) =
            (g (1 - y j - ε) - g (1 - y j)) + (g (1 - y j' + ε) - g (1 - y j')) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_add j j' hjj]
          · rw [hcol, hcol]; simp [hjj, hjj.symm, hy]; ring_nf
          · intro c _ hc
            rw [hcol]; simp [hc.1, hc.2, hy]
          · simp
          · simp
        -- strict convexity
        set a := 1 - y j
        set b := 1 - y j'
        have hab : b < a := by simp only [a, b]; linarith
        set θ := (a - b - ε) / (a - b) with hθ
        have hθ0 : 0 < θ := div_pos (by simp only [a,b]; linarith) (by linarith)
        have hθ1 : 0 < 1 - θ := by
          rw [hθ, one_sub_div (by linarith : a - b ≠ 0)]
          exact div_pos (by linarith) (by linarith)
        have hc1 := hgc.2 (Set.mem_univ a) (Set.mem_univ b) (ne_of_gt hab) hθ0 hθ1 (by ring)
        have hc2 := hgc.2 (Set.mem_univ a) (Set.mem_univ b) (ne_of_gt hab) hθ1 hθ0 (by ring)
        simp only [smul_eq_mul] at hc1 hc2
        have hθm : θ * (a - b) = a - b - ε := by
          rw [hθ]; field_simp [(by linarith : a - b ≠ 0)]
        have e1 : θ * a + (1 - θ) * b = 1 - y j - ε := by
          linear_combination hθm
        have e2 : (1 - θ) * a + θ * b = 1 - y j' + ε := by
          linear_combination -hθm
        rw [e1] at hc1; rw [e2] at hc2
        nlinarith
      -- weights
      have hwt : ∀ M : Finset ((D₁ ⊕ D₂) × S), weight I.w M = ((matchedSupply M).card : ℝ) := by
        intro M; simp [weight, hw]
      have hwt1 : ∀ {U : Type _} (M : Finset (U × S)),
          weight (fun _ => (1:ℝ)) M = ((matchedSupply M).card : ℝ) := by
        intro U M; simp [weight]
      have hcardM : ∀ {U : Type _} [DecidableEq U] (E : U → S → Prop) (X : Finset U) (Yset : Finset S)
          (M : Finset (U × S)), IsMatching E X Yset M → (matchedSupply M).card = M.card := by
        intro U _ E X Yset M hM
        unfold matchedSupply
        apply Finset.card_image_of_injOn
        intro e he e' he' h
        exact hM.2.2 e he e' he' h
      -- cover argument: Σ y ≥ maxCard D₁
      have hY : maxCard I.E firstStage Finset.univ ≤ ∑ j, y j := by
        set R := (Finset.univ : Finset S).filter (fun j => y j = 1) with hR
        set P := (Finset.univ : Finset D₁).filter (fun i => ∃ j, I.E (Sum.inl i) j ∧ y j ≠ 1) with hP
        have hPsat : ∀ i ∈ P, ∑ j, x i j = 1 := by
          intro i hi
          obtain ⟨j, hE, hne⟩ := (Finset.mem_filter.1 hi).2
          by_contra h
          exact hne (hL1 i j hE (lt_of_le_of_ne (hfeas.2.2.1 i) h))
        have hPm : ∀ i ∈ P, ∀ j', 0 < x i j' → y j' ≠ 1 := by
          intro i hi j' hpos
          obtain ⟨j, hE, hne⟩ := (Finset.mem_filter.1 hi).2
          have := hL2 i j j' hE hpos
          have := lt_of_le_of_ne (hy1 j) hne
          intro h; linarith
        have hsum : (R.card : ℝ) + P.card ≤ ∑ j, y j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => y j = 1)]
          have h1 : ∑ j ∈ R, y j = R.card := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro j hj; simp [(Finset.mem_filter.1 hj).2]
          rw [← hR, h1]
          have h2 : (P.card : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ y j = 1), y j := by
            simp only [hy]
            rw [Finset.sum_comm]
            calc (P.card : ℝ) = ∑ i ∈ P, ∑ j ∈ Finset.univ.filter (fun j => ¬ y j = 1), x i j := by
                  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hz : ∑ j ∈ R, x i j = 0 := by
                    apply Finset.sum_eq_zero
                    intro j hj
                    by_contra hne
                    have hpos : 0 < x i j := lt_of_le_of_ne (hfeas.1 i j) (Ne.symm hne)
                    exact hPm i hi j hpos (Finset.mem_filter.1 hj).2
                  have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => y j = 1) (fun j => x i j)
                  rw [← hR, hz, hPsat i hi] at this
                  simp only [Nat.cast_one]
                  linarith
              _ ≤ ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ y j = 1), x i j := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  intro i _ _
                  exact Finset.sum_nonneg (fun j _ => hfeas.1 i j)
          linarith
        refine le_trans ?_ hsum
        unfold maxCard maxWeightMatch
        apply Finset.sup'_le
        intro M hM
        have hM' : IsMatching I.E (firstStage : Finset (D₁ ⊕ D₂)) Finset.univ M := by
          simpa [matchings] using hM
        rw [hwt1, hcardM _ _ _ M hM']
        rw [← Finset.card_filter_add_card_filter_not (s := M) (fun e => e.2 ∈ R)]
        push_cast
        have c1 : (M.filter (fun e => e.2 ∈ R)).card ≤ R.card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro e he; exact (Finset.mem_filter.1 he).2
          · intro e he e' he' h
            exact hM'.2.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
        have c2 : (M.filter (fun e => e.2 ∉ R)).card ≤ (P.image (Sum.inl : D₁ → D₁ ⊕ D₂)).card := by
          apply Finset.card_le_card_of_injOn Prod.fst
          · intro e he
            have he' := Finset.mem_filter.1 he
            have h1 := hM'.1 e he'.1
            obtain ⟨hE, hfs, _⟩ := h1
            simp only [firstStage, Finset.mem_image, Finset.mem_univ, true_and] at hfs
            obtain ⟨i, hi⟩ := hfs
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
            refine ⟨i, ?_, hi⟩
            rw [hP, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, e.2, by rw [hi]; exact hE, ?_⟩
            intro h; exact he'.2 (by rw [hR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
          · intro e he e' he' h
            exact hM'.2.1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
        rw [Finset.card_image_of_injective _ Sum.inl_injective] at c2
        have := (Nat.cast_le (α := ℝ)).2 c1
        have := (Nat.cast_le (α := ℝ)).2 c2
        linarith
      -- splitting function
      set d := c - (1 - ν) * γ with hdd
      have hdν : d ≤ ν := by have := hd 1 (by norm_num) le_rfl; simpa using this
      set H : ℝ → ℝ := fun t => min 1 (1 - (d - β * (1 - t)) / (ν * t)) with hHdef
      have hH1 : ∀ t, H t ≤ 1 := fun t => min_le_left _ _
      have hH0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ H t := by
        intro t h0 h1
        simp only [hHdef]
        apply le_min (by norm_num)
        rcases eq_or_lt_of_le (mul_nonneg hν0 h0) with h | h
        · rw [← h]; simp
        · rw [sub_nonneg, div_le_one h]
          nlinarith
      have hHmono : ∀ t t', 0 ≤ t' → t' ≤ t → t ≤ 1 → H t ≤ H t' := by
        intro t t' h0 hle h1
        simp only [hHdef]
        rcases eq_or_lt_of_le (mul_nonneg hν0 h0) with h | h
        · rw [← h]; simp
        · have hpos : 0 < ν * t := lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hle hν0)
          apply min_le_min le_rfl
          have : (d - β * (1 - t')) / (ν * t') ≤ (d - β * (1 - t)) / (ν * t) := by
            rw [div_le_div_iff₀ h hpos]
            have hν : 0 < ν := by
              rcases eq_or_lt_of_le hν0 with h' | h'
              · rw [← h'] at h; simp at h
              · exact h'
            nlinarith [mul_nonneg hν.le (sub_nonneg.2 hle)]
          linarith
      have ha : ∀ t, 0 ≤ t → t ≤ 1 → d ≤ ν * t * (1 - H t) + ν * H t := by
        intro t h0 h1
        simp only [hHdef]
        rcases le_total 1 (1 - (d - β * (1 - t)) / (ν * t)) with hm | hm
        · rw [min_eq_left hm]; linarith
        · rw [min_eq_right hm]
          rcases eq_or_lt_of_le (mul_nonneg hν0 h0) with h | h
          · rw [← h]; simp; nlinarith
          · have key : ν * t * (1 - (1 - (d - β * (1 - t)) / (ν * t))) = d - β * (1 - t) := by
              rw [sub_sub_cancel, mul_div_cancel₀ _ (ne_of_gt h)]
            have hd' := hd t h0 h1
            have : ν * (1 - (d - β * (1 - t)) / (ν * t)) * t = ν * t - (d - β * (1 - t)) := by
              have : ν * (1 - (d - β * (1 - t)) / (ν * t)) * t
                  = ν * t - ν * t * ((d - β * (1 - t)) / (ν * t)) := by ring
              rw [this, mul_div_cancel₀ _ (ne_of_gt h)]
            have ht0 : 0 < t := by
              rcases eq_or_lt_of_le h0 with h' | h'
              · rw [← h'] at h; simp at h
              · exact h'
            rw [key]
            by_contra hcon
            push Not at hcon
            have := mul_lt_mul_of_pos_right hcon ht0
            nlinarith
      have hb : ∀ t, 0 ≤ t → t ≤ 1 → d ≤ ν * t * (1 - H t) + β * (1 - t) := by
        intro t h0 h1
        simp only [hHdef]
        rcases eq_or_lt_of_le (mul_nonneg hν0 h0) with h | h
        · rw [← h]; simp
          rcases eq_or_lt_of_le h0 with h' | h'
          · rw [← h']; simpa using hdβ
          · have hν : ν = 0 := by
              rcases mul_eq_zero.1 h.symm with h'' | h''
              · exact h''
              · linarith
            have := hd 1 (by norm_num) le_rfl
            rw [hν] at this; simp at this
            nlinarith
        · have : 1 - min 1 (1 - (d - β * (1 - t)) / (ν * t)) ≥ (d - β * (1 - t)) / (ν * t) := by
            have := min_le_right 1 (1 - (d - β * (1 - t)) / (ν * t)); linarith
          have := mul_le_mul_of_nonneg_left this h.le
          rw [mul_div_cancel₀ _ (ne_of_gt h)] at this
          linarith
      -- rounding marginals
      obtain ⟨hρ0, hρ1, hρm, hρx⟩ := r.alg1.ρ_rounding
      have hind : ∀ M, IsFirstStageMatching I M → ∀ j,
          (if j ∈ matchedSupply M then (1:ℝ) else 0) =
            ∑ i, (if ((Sum.inl i : D₁ ⊕ D₂), j) ∈ M then (1:ℝ) else 0) := by
        intro M hM j
        by_cases hj : j ∈ matchedSupply M
        · rw [if_pos hj]
          obtain ⟨e, he, hej⟩ := Finset.mem_image.1 hj
          obtain ⟨_, hfs, _⟩ := hM.1 e he
          simp only [firstStage, Finset.mem_image, Finset.mem_univ, true_and] at hfs
          obtain ⟨i₀, hi₀⟩ := hfs
          have he' : ((Sum.inl i₀ : D₁ ⊕ D₂), j) ∈ M := by
            have : e = (Sum.inl i₀, j) := Prod.ext hi₀.symm hej
            rw [← this]; exact he
          rw [Finset.sum_eq_single i₀]
          · rw [if_pos he']
          · intro i _ hne
            rw [if_neg]
            intro hin
            have := hM.2.2 _ hin _ he' rfl
            simp at this
            exact hne this
          · simp
        · rw [if_neg hj]
          symm
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg]
          intro hin
          exact hj (Finset.mem_image.2 ⟨_, hin, rfl⟩)
      have hmarg : ∀ j, ∑ M, ρ M * (if j ∈ matchedSupply M then (1:ℝ) else 0) = y j := by
        intro j
        calc ∑ M, ρ M * (if j ∈ matchedSupply M then (1:ℝ) else 0)
            = ∑ M, ρ M * ∑ i, (if ((Sum.inl i : D₁ ⊕ D₂), j) ∈ M then (1:ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro M _
              by_cases h : ρ M = 0
              · rw [h]; simp
              · rw [hind M (hρm M h) j]
          _ = ∑ i, ∑ M, ρ M * (if ((Sum.inl i : D₁ ⊕ D₂), j) ∈ M then (1:ℝ) else 0) := by
              simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          _ = ∑ i, x i j := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [mul_ite, mul_one, mul_zero]
              rw [← Finset.sum_filter]
              by_cases hE : I.E (Sum.inl i) j
              · exact hρx i j hE
              · rw [hfeas.2.1 i j hE]
                apply Finset.sum_eq_zero
                intro M hM
                by_contra h
                have hin := (Finset.mem_filter.1 hM).2
                exact hE ((hρm M h).1 _ hin).1
          _ = y j := rfl
      have hperA : ∀ A : Finset D₂, 0 < arrivalProb I A →
          c * maxCard I.E (firstStage ∪ secondStage A) Finset.univ ≤
            ∑ M, ρ M * (weight I.w M + weight I.w (r.M₂ M A)) := by
        intro A hpA
        set sA : Finset (D₁ ⊕ D₂) := secondStage A with hsA
        obtain ⟨Ms, hMs, hMseq⟩ := Finset.exists_mem_eq_sup'
          (matchings_nonempty I.E (firstStage ∪ sA) Finset.univ) (weight (fun _ => (1:ℝ)))
        have hMsm : IsMatching I.E (firstStage ∪ sA) Finset.univ Ms := by
          simpa [matchings] using hMs
        have hm : maxCard I.E (firstStage ∪ sA) Finset.univ = (Ms.card : ℝ) := by
          unfold maxCard maxWeightMatch; rw [hMseq, hwt1, hcardM _ _ _ _ hMsm]
        set U : ℝ := ∑ e ∈ Ms, (if e.1 ∈ sA then 1 - y e.2 else 0) with hU
        -- lower bound on the algorithm
        have hlow : ∑ j, y j + β * U ≤ ∑ M, ρ M * (weight I.w M + weight I.w (r.M₂ M A)) := by
          have hterm : ∀ M, ρ M * (∑ j, (if j ∈ matchedSupply M then (1:ℝ) else 0) +
              β * ∑ e ∈ Ms, (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0)) ≤
              ρ M * (weight I.w M + weight I.w (r.M₂ M A)) := by
            intro M
            by_cases h : ρ M = 0
            · rw [h]; simp
            apply mul_le_mul_of_nonneg_left _ (hρ0 M)
            have hFS := hρm M h
            have e1 : ∑ j, (if j ∈ matchedSupply M then (1:ℝ) else 0) = weight I.w M := by
              rw [hwt, Finset.sum_boole]; simp
            rw [e1]
            apply add_le_add le_rfl
            set N := Ms.filter (fun e => e.1 ∈ sA ∧ e.2 ∉ matchedSupply M) with hN
            have hNm : IsMatching I.E sA (Finset.univ \ matchedSupply M) N := by
              refine ⟨?_, ?_, ?_⟩
              · intro e he
                have he' := Finset.mem_filter.1 he
                exact ⟨(hMsm.1 e he'.1).1, he'.2.1, by simp [he'.2.2]⟩
              · intro e he e' he' h'
                exact hMsm.2.1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h'
              · intro e he e' he' h'
                exact hMsm.2.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h'
            have e2 : ∑ e ∈ Ms, (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0) = N.card := by
              rw [Finset.sum_boole]
            rw [e2]
            have hmc : (N.card : ℝ) ≤ maxCard I.E sA (Finset.univ \ matchedSupply M) := by
              unfold maxCard maxWeightMatch
              have := Finset.le_sup' (weight (fun _ => (1:ℝ)))
                (show N ∈ matchings I.E sA (Finset.univ \ matchedSupply M) by
                  simp [matchings, hNm])
              rw [hwt1, hcardM _ _ _ _ hNm] at this
              exact this
            have hap := r.M₂_approx M hFS A
            have hM2m := r.M₂_matching M hFS A
            rw [hwt, hcardM _ _ _ _ hM2m]
            calc β * (N.card : ℝ) ≤ β * maxCard I.E sA (Finset.univ \ matchedSupply M) :=
                  mul_le_mul_of_nonneg_left hmc hβ0
              _ ≤ _ := hap
          refine le_trans ?_ (Finset.sum_le_sum (fun M _ => hterm M))
          have r1 : ∑ M, ρ M * ∑ j, (if j ∈ matchedSupply M then (1:ℝ) else 0) = ∑ j, y j := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => hmarg j)
          have r2 : ∑ M, ρ M * (β * ∑ e ∈ Ms,
              (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0)) = β * U := by
            have : ∀ M, ρ M * (β * ∑ e ∈ Ms,
                (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0)) =
                β * ∑ e ∈ Ms, ρ M * (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0) := by
              intro M; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro e _; ring
            simp only [this]
            rw [← Finset.mul_sum, Finset.sum_comm, hU]
            congr 1
            apply Finset.sum_congr rfl
            intro e _
            by_cases he : e.1 ∈ sA
            · rw [if_pos he]
              have : ∀ M, ρ M * (if e.1 ∈ sA ∧ e.2 ∉ matchedSupply M then (1:ℝ) else 0) =
                  ρ M - ρ M * (if e.2 ∈ matchedSupply M then (1:ℝ) else 0) := by
                intro M
                by_cases h2 : e.2 ∈ matchedSupply M <;> simp [he, h2]
              simp only [this, Finset.sum_sub_distrib, hmarg]
              rw [show ∑ M, ρ M = 1 from hρ1]
            · rw [if_neg he]; simp [he]
          simp only [mul_add, Finset.sum_add_distrib]
          rw [r1, r2]
        -- charging
        set B : D₁ ⊕ D₂ → ℝ := fun u => Sum.elim (fun i => ∑ j, x i j * H (y j)) (fun _ => 0) u
          with hBdef
        have hB0 : ∀ u, 0 ≤ B u := by
          rintro (i | b)
          · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hfeas.1 i j) (hH0 _ (hy0 j) (hy1 j)))
          · simp [hBdef]
        have hdecomp : ν * ∑ j, y j =
            ∑ j, ν * y j * (1 - H (y j)) + ν * ∑ u, B u := by
          have h1 : ∑ u, B u = ∑ j, y j * H (y j) := by
            rw [Fintype.sum_sum_type]
            simp only [hBdef, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [hy, Finset.sum_mul]
          rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
        have hS1 : ∑ e ∈ Ms, ν * y e.2 * (1 - H (y e.2)) ≤ ∑ j, ν * y j * (1 - H (y j)) := by
          rw [← Finset.sum_image (f := fun j => ν * y j * (1 - H (y j)))
            (fun e he e' he' h => hMsm.2.2 e he e' he' h)]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro j _ _
          exact mul_nonneg (mul_nonneg hν0 (hy0 j)) (by linarith [hH1 (y j)])
        have hS2 : ∑ e ∈ Ms, B e.1 ≤ ∑ u, B u := by
          rw [← Finset.sum_image (f := B) (fun e he e' he' h => hMsm.2.1 e he e' he' h)]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro u _ _
          exact hB0 u
        have hedge : ∀ e ∈ Ms, d ≤ ν * y e.2 * (1 - H (y e.2)) + ν * B e.1 +
            β * (if e.1 ∈ sA then 1 - y e.2 else 0) := by
          rintro ⟨u, j⟩ he
          obtain ⟨hE, hu, _⟩ := hMsm.1 _ he
          simp only at hE hu ⊢
          rcases u with i | b
          · have hns : (Sum.inl i : D₁ ⊕ D₂) ∉ sA := by simp [hsA, secondStage]
            rw [if_neg hns, mul_zero, add_zero]
            by_cases hyj : y j = 1
            · have := hb (y j) (hy0 j) (hy1 j)
              rw [hyj] at this ⊢
              have := mul_nonneg hν0 (hB0 (Sum.inl i))
              simp at this ⊢
              linarith
            · have hsat : ∑ j', x i j' = 1 := by
                by_contra h
                exact hyj (hL1 i j hE (lt_of_le_of_ne (hfeas.2.2.1 i) h))
              have hBge : H (y j) ≤ B (Sum.inl i) := by
                simp only [hBdef, Sum.elim_inl]
                calc H (y j) = ∑ j', x i j' * H (y j) := by rw [← Finset.sum_mul, hsat, one_mul]
                  _ ≤ ∑ j', x i j' * H (y j') := by
                    apply Finset.sum_le_sum
                    intro j' _
                    rcases eq_or_lt_of_le (hfeas.1 i j') with h0 | hpos
                    · rw [← h0]; simp
                    · apply mul_le_mul_of_nonneg_left _ hpos.le
                      exact hHmono (y j) (y j') (hy0 j') (hL2 i j j' hE hpos) (hy1 j)
              have := ha (y j) (hy0 j) (hy1 j)
              have := mul_le_mul_of_nonneg_left hBge hν0
              linarith
          · have hin : (Sum.inr b : D₁ ⊕ D₂) ∈ sA := by
              rcases Finset.mem_union.1 hu with h | h
              · simp [firstStage] at h
              · exact h
            rw [if_pos hin]
            have : B (Sum.inr b) = 0 := by simp [hBdef]
            rw [this, mul_zero, add_zero]
            exact hb (y j) (hy0 j) (hy1 j)
        have hcharge : d * Ms.card ≤ ν * ∑ j, y j + β * U := by
          have h1 : d * Ms.card = ∑ e ∈ Ms, d := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          have h2 := Finset.sum_le_sum hedge
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
          rw [hdecomp, h1, hU]
          have := mul_le_mul_of_nonneg_left hS2 hν0
          linarith
        have hYg : γ * Ms.card ≤ ∑ j, y j := by
          have := hA A hpA
          rw [← hsA, hm] at this
          linarith
        rw [hm]
        have : c * Ms.card = (1 - ν) * (γ * Ms.card) + d * Ms.card := by rw [hdd]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hYg (by linarith : (0:ℝ) ≤ 1 - ν)
        nlinarith
      have hw' : I.w = fun _ => (1:ℝ) := funext hw
      have hmw : ∀ X : Finset (D₁ ⊕ D₂),
          maxWeightMatch I.E I.w X Finset.univ = maxCard I.E X Finset.univ := by
        intro X; unfold maxCard; rw [hw']
      have hp0 : ∀ A : Finset D₂, 0 ≤ arrivalProb I A := by
        intro A
        unfold arrivalProb
        apply mul_nonneg
        · exact Finset.prod_nonneg (fun i _ => I.π_nonneg i)
        · exact Finset.prod_nonneg (fun i _ => by linarith [I.π_le_one i])
      have hmc0 : ∀ X : Finset (D₁ ⊕ D₂), 0 ≤ maxCard I.E X Finset.univ := by
        intro X
        unfold maxCard maxWeightMatch
        have := Finset.le_sup' (weight (fun _ => (1:ℝ)))
          (show (∅ : Finset ((D₁ ⊕ D₂) × S)) ∈ matchings I.E X Finset.univ by
            simp [matchings, isMatching_empty])
        have h0 : weight (fun _ => (1:ℝ)) (∅ : Finset ((D₁ ⊕ D₂) × S)) = 0 := by
          simp [weight, matchedSupply]
        rw [h0] at this; exact this
      have hOPT0 : 0 ≤ optOffline I := by
        unfold optOffline expect
        apply Finset.sum_nonneg
        intro A _
        dsimp only
        rw [hmw]
        exact mul_nonneg (hp0 A) (hmc0 _)
      have hval : c * optOffline I ≤ r.value := by
        unfold Run4.value optOffline expect
        simp only [hmw]
        rw [Finset.mul_sum]
        have : ∑ M, r.alg1.ρ M * ∑ A, arrivalProb I A * (weight I.w M + weight I.w (r.M₂ M A)) =
            ∑ A, arrivalProb I A * ∑ M, ρ M * (weight I.w M + weight I.w (r.M₂ M A)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro A _
          apply Finset.sum_congr rfl; intro M _
          ring
        rw [this]
        apply Finset.sum_le_sum
        intro A _
        rcases eq_or_lt_of_le (hp0 A) with h | h
        · rw [← h]; simp
        · have := hperA A h
          have := mul_le_mul_of_nonneg_left this (hp0 A)
          linarith
      calc (⨅ t : Set.Icc γ 1, ((t : ℝ) + β * (1 - (t : ℝ)) ^ 2)) * optOffline I
          ≤ c * optOffline I := mul_le_mul_of_nonneg_right hcinf hOPT0
        _ ≤ r.value := hval
