-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_ec3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:09:22.816773+00:00
-- url     : https://prove2.me/submissions/1b3d9f78-ef9c-4e7e-ab45-c8848b3f1943

import Mathlib
import Definitions.hex_5d.hex_99.Def_TwoStageMatch_Algorithm1

namespace TwoStageMatch.Supplement

/-- **Theorem EC.3** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.ec14; proof sketched there).
For any differentiable, monotone increasing and strictly convex function `g : ℝ → ℝ`, suppose
`{y_j}_{j ∈ S}` is the probability that each supply vertex `j ∈ S` is matched in the first stage
in Algorithm 1; then Algorithm 1 is `(min_{j ∈ S} 1 − y_j + y_j²)`-competitive against the optimum
offline benchmark `OPT_offline`.

Stated per instance and per run (the ratio depends on both): on every instance (weights `w ≥ 0`,
probabilities `π ∈ [0, 1]`) and for every run `(x*, ρ)` of Algorithm 1, with
`y_j = Pr_{M₁ ∼ ρ}[j matched by M₁]`, every `c` with `c ≤ 1 − y_j + y_j²` for all `j ∈ S` satisfies
`value ≥ c · OPT_offline`.

**Formalization Note.** Quantifying over all lower bounds `c` of `{1 − y_j + y_j²}` is the
statement for `c = min_j (1 − y_j + y_j²)` when `S` is nonempty (and holds trivially for
`S = ∅`, where `OPT_offline = 0`). On an instance with a zero weight, the published objective of
`𝒫^g` drops that supply's term (`1/0 = 0`), as for the published Theorem 1. -/
theorem theorem_ec3_p2o_stage3 (g : ℝ → ℝ) (hgd : Differentiable ℝ g) (hgm : Monotone g)
    (hgc : StrictConvexOn ℝ Set.univ g)
    {D₁ D₂ S : Type*} [Fintype D₁] [Fintype D₂] [Fintype S] [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq S] (I : Instance D₁ D₂ S) (r : Run I g) (c : ℝ)
    (hc : ∀ j : S,
      c ≤ 1 - (∑ M, r.ρ M * (if j ∈ matchedSupply M then 1 else 0)) +
        (∑ M, r.ρ M * (if j ∈ matchedSupply M then 1 else 0)) ^ 2) :
    c * optOffline I ≤ r.value := by
      classical
      have hslope : ∀ p q r s : ℝ, p < q → q ≤ r → r < s →
          (g q - g p) / (q - p) < (g s - g r) / (s - r) := by
        intro p q r s hpq hqr hrs
        have h1 := hgc.secant_strict_mono_aux2 (Set.mem_univ p) (Set.mem_univ s) hpq (by linarith)
        have h2 := hgc.secant_strict_mono_aux3 (Set.mem_univ p) (Set.mem_univ s)
          (show p < r by linarith) hrs
        linarith
      have hsm : StrictMono g := by
        intro a b hab
        rcases (hgm hab.le).lt_or_eq with h | h
        · exact h
        · exfalso
          have := hgc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
            (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
          have h3 := hgm (show a ≤ (1/2 : ℝ) • a + (1/2 : ℝ) • b by
            simp only [smul_eq_mul]; linarith)
          simp only [smul_eq_mul] at this h3
          linarith
      obtain ⟨hfeas, hmin⟩ := r.x_opt
      obtain ⟨hx0, hxE, hrow, hcol⟩ := hfeas
      obtain ⟨hρ0, hρ1, hρM, hρx⟩ := r.ρ_rounding
      set Y : S → ℝ := fun j => ∑ M, r.ρ M * (if j ∈ matchedSupply M then 1 else 0) with hYdef
      have hc' : ∀ j, c ≤ 1 - Y j + Y j ^ 2 := hc
      have hy : ∀ j, Y j = ∑ i, r.x i j := by
        intro j
        have h1 : ∀ M, r.ρ M * (if j ∈ matchedSupply M then 1 else 0) =
            ∑ i, r.ρ M * (if (Sum.inl i, j) ∈ M then 1 else 0) := by
          intro M
          by_cases hρ : r.ρ M = 0
          · simp [hρ]
          have hm : IsMatching I.E firstStage Finset.univ M := hρM M hρ
          obtain ⟨hm1, hm2, hm3⟩ := hm
          rw [← Finset.mul_sum]
          congr 1
          by_cases hj : j ∈ matchedSupply M
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
            obtain ⟨-, he1, -⟩ := hm1 e he
            simp only [firstStage, Finset.mem_image, Finset.mem_univ, true_and] at he1
            obtain ⟨i0, hi0⟩ := he1
            rw [if_pos hj, Finset.sum_eq_single i0]
            · rw [if_pos]; rw [hi0]; exact he
            · intro i _ hi
              rw [if_neg]
              intro hmem
              have := hm3 _ hmem e he rfl
              apply hi
              have h2 : (Sum.inl i : D₁ ⊕ D₂) = e.1 := by rw [← this]
              rw [← hi0] at h2
              exact Sum.inl_injective h2
            · simp
          · rw [if_neg hj]
            symm
            apply Finset.sum_eq_zero
            intro i _
            rw [if_neg]
            intro hmem
            exact hj (Finset.mem_image.2 ⟨_, hmem, rfl⟩)
        simp only [hYdef]
        rw [Finset.sum_congr rfl (fun M _ => h1 M), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        by_cases hE : I.E (Sum.inl i) j
        · exact hρx i j hE
        · rw [hxE i j hE]
          apply Finset.sum_eq_zero
          intro M hM
          by_contra hρ
          have hm : IsMatching I.E firstStage Finset.univ M := hρM M hρ
          exact hE (hm.1 _ (Finset.mem_filter.1 hM).2).1
      have hY1 : ∀ j, Y j ≤ 1 := fun j => (hy j).symm ▸ hcol j
      have hY0 : ∀ j, 0 ≤ Y j := fun j => (hy j).symm ▸ Finset.sum_nonneg (fun i _ => hx0 i j)
      have hα0 : ∀ i, 0 ≤ ∑ j', r.x i j' * (I.w j' * (1 - Y j')) := fun i =>
        Finset.sum_nonneg (fun j _ => mul_nonneg (hx0 i j)
          (mul_nonneg (I.w_nonneg j) (by linarith [hY1 j])))
      have key : ∀ i j, I.E (Sum.inl i) j →
          I.w j * (1 - Y j) ≤ ∑ j', r.x i j' * (I.w j' * (1 - Y j')) := by
        intro i j0 hE0
        have hmin' : ∀ x' : D₁ → S → ℝ, IsFeasible I x' → objective I g r.x ≤ objective I g x' :=
          fun x' hx' => (isMinOn_iff.1 hmin) x' hx'
        have ha0 : ∀ j, 0 ≤ I.w j * (1 - Y j) := fun j =>
          mul_nonneg (I.w_nonneg j) (by linarith [hY1 j])
        have hpos : ∀ j, 0 < I.w j * (1 - Y j) → 0 < I.w j ∧ Y j < 1 := by
          intro j h
          rcases (I.w_nonneg j).lt_or_eq with hw | hw
          · refine ⟨hw, ?_⟩
            by_contra hY
            push_neg at hY
            nlinarith
          · rw [← hw] at h; simp at h
        have hobj : ∀ x' : D₁ → S → ℝ, objective I g x' =
            ∑ j, (1 / I.w j) * g (I.w j * (1 - ∑ i, x' i j)) := fun _ => rfl
        by_cases hs : ∑ j, r.x i j < 1
        · have : I.w j0 * (1 - Y j0) ≤ 0 := by
            by_contra hneg
            push_neg at hneg
            obtain ⟨hw, hY⟩ := hpos j0 hneg
            obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 - ∑ j, r.x i j ∧ ε ≤ 1 - Y j0 :=
              ⟨min (1 - ∑ j, r.x i j) (1 - Y j0), lt_min (by linarith) (by linarith),
                min_le_left _ _, min_le_right _ _⟩
            let x' : D₁ → S → ℝ := fun i2 j2 =>
              r.x i2 j2 + (if i2 = i then (if j2 = j0 then ε else 0) else 0)
            have hcol' : ∀ j, ∑ i2, x' i2 j = Y j + (if j = j0 then ε else 0) := by
              intro j
              simp only [x', Finset.sum_add_distrib, hy j]
              simp
            have hrow' : ∀ i2, ∑ j, x' i2 j = ∑ j, r.x i2 j + (if i2 = i then ε else 0) := by
              intro i2
              simp only [x', Finset.sum_add_distrib]
              split_ifs <;> simp
            have hfeas' : IsFeasible I x' := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro i2 j2
                simp only [x']
                have := hx0 i2 j2
                split_ifs <;> linarith
              · intro i2 j2 hE
                simp only [x', hxE i2 j2 hE]
                split_ifs with h1 h2
                · subst h1; subst h2; exact absurd hE0 hE
                · simp
                · simp
              · intro i2
                rw [hrow']
                split_ifs with h1
                · subst h1; linarith
                · linarith [hrow i2]
              · intro j
                rw [hcol']
                split_ifs with h1
                · subst h1; linarith
                · linarith [hY1 j]
            have hlt : objective I g x' < objective I g r.x := by
              rw [hobj, hobj]
              apply Finset.sum_lt_sum
              · intro j _
                rw [hcol', ← hy]
                split_ifs with h1
                · subst h1
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact hgm (by nlinarith)
                · simp
              · refine ⟨j0, Finset.mem_univ _, ?_⟩
                rw [hcol', ← hy, if_pos rfl]
                apply mul_lt_mul_of_pos_left _ (by positivity)
                exact hsm (by nlinarith)
            linarith [hmin' x' hfeas']
          linarith [hα0 i]
        · have hrow1 : ∑ j, r.x i j = 1 := le_antisymm (hrow i) (not_lt.1 hs)
          calc I.w j0 * (1 - Y j0) = ∑ j', r.x i j' * (I.w j0 * (1 - Y j0)) := by
                rw [← Finset.sum_mul, hrow1, one_mul]
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro j1 _
              rcases (hx0 i j1).lt_or_eq with hxp | hxz
              · apply mul_le_mul_of_nonneg_left _ (hx0 i j1)
                by_contra hlt
                push_neg at hlt
                have hne : j1 ≠ j0 := by rintro rfl; exact lt_irrefl _ hlt
                obtain ⟨hw, hY⟩ := hpos j0 (lt_of_le_of_lt (ha0 j1) hlt)
                have hw1 := I.w_nonneg j1
                obtain ⟨ε, hε0, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r.x i j1 ∧ ε ≤ 1 - Y j0 ∧
                    ε * (I.w j0 + I.w j1) ≤ I.w j0 * (1 - Y j0) - I.w j1 * (1 - Y j1) := by
                  refine ⟨min (r.x i j1) (min (1 - Y j0)
                    ((I.w j0 * (1 - Y j0) - I.w j1 * (1 - Y j1)) / (I.w j0 + I.w j1))),
                    lt_min hxp (lt_min (by linarith) (div_pos (by linarith) (by linarith))),
                    min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _), ?_⟩
                  rw [← le_div_iff₀ (by linarith)]
                  exact le_trans (min_le_right _ _) (min_le_right _ _)
                let x' : D₁ → S → ℝ := fun i2 j2 => r.x i2 j2 +
                  (if i2 = i then ((if j2 = j0 then ε else 0) - (if j2 = j1 then ε else 0)) else 0)
                have hcol' : ∀ j, ∑ i2, x' i2 j =
                    Y j + ((if j = j0 then ε else 0) - (if j = j1 then ε else 0)) := by
                  intro j
                  simp only [x', Finset.sum_add_distrib, hy j]
                  simp
                have hrow' : ∀ i2, ∑ j, x' i2 j = ∑ j, r.x i2 j := by
                  intro i2
                  simp only [x', Finset.sum_add_distrib]
                  split_ifs
                  · simp [Finset.sum_sub_distrib]
                  · simp
                have hfeas' : IsFeasible I x' := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro i2 j2
                    simp only [x']
                    have := hx0 i2 j2
                    by_cases h1 : i2 = i
                    · subst h1
                      by_cases h2 : j2 = j0
                      · subst h2; simp [hne.symm]; linarith
                      · by_cases h3 : j2 = j1
                        · subst h3; simp [h2]; linarith
                        · simp [h2, h3]; linarith
                    · simp [h1]; linarith
                  · intro i2 j2 hE
                    simp only [x', hxE i2 j2 hE]
                    by_cases h1 : i2 = i
                    · subst h1
                      by_cases h2 : j2 = j0
                      · subst h2; exact absurd hE0 hE
                      · by_cases h3 : j2 = j1
                        · subst h3; rw [hxE i2 j2 hE] at hxp; exact absurd hxp (lt_irrefl _)
                        · simp [h2, h3]
                    · simp [h1]
                  · intro i2
                    rw [hrow']
                    exact hrow i2
                  · intro j
                    rw [hcol']
                    by_cases h2 : j = j0
                    · subst h2; simp [hne.symm]; linarith
                    · by_cases h3 : j = j1
                      · subst h3; simp [h2]; linarith [hY1 j]
                      · simp [h2, h3]; linarith [hY1 j]
                have hterm : ∀ j, (1 / I.w j) * g (I.w j * (1 - ∑ i2, x' i2 j)) =
                    (1 / I.w j) * g (I.w j * (1 - ∑ i2, r.x i2 j)) +
                    (if j = j0 then (1 / I.w j0) * g (I.w j0 * (1 - (Y j0 + ε))) -
                      (1 / I.w j0) * g (I.w j0 * (1 - Y j0)) else 0) +
                    (if j = j1 then (1 / I.w j1) * g (I.w j1 * (1 - (Y j1 - ε))) -
                      (1 / I.w j1) * g (I.w j1 * (1 - Y j1)) else 0) := by
                  intro j
                  rw [hcol', ← hy]
                  by_cases h2 : j = j0
                  · subst h2
                    rw [if_pos rfl, if_neg hne.symm, if_pos rfl, if_neg hne.symm]
                    ring_nf
                  · by_cases h3 : j = j1
                    · subst h3
                      rw [if_neg h2, if_pos rfl, if_neg h2, if_pos rfl]
                      ring_nf
                    · rw [if_neg h2, if_neg h3, if_neg h2, if_neg h3]
                      ring_nf
                have hd : (1 / I.w j0) * g (I.w j0 * (1 - (Y j0 + ε))) -
                      (1 / I.w j0) * g (I.w j0 * (1 - Y j0)) +
                    ((1 / I.w j1) * g (I.w j1 * (1 - (Y j1 - ε))) -
                      (1 / I.w j1) * g (I.w j1 * (1 - Y j1))) < 0 := by
                  rcases hw1.lt_or_eq with hw1' | hw1'
                  · have h := hslope (I.w j1 * (1 - Y j1)) (I.w j1 * (1 - (Y j1 - ε)))
                      (I.w j0 * (1 - (Y j0 + ε))) (I.w j0 * (1 - Y j0))
                      (by nlinarith) (by nlinarith) (by nlinarith)
                    rw [show I.w j1 * (1 - (Y j1 - ε)) - I.w j1 * (1 - Y j1) = I.w j1 * ε by ring,
                      show I.w j0 * (1 - Y j0) - I.w j0 * (1 - (Y j0 + ε)) = I.w j0 * ε by ring,
                      div_lt_div_iff₀ (by positivity) (by positivity)] at h
                    have e : (1 / I.w j0) * g (I.w j0 * (1 - (Y j0 + ε))) -
                        (1 / I.w j0) * g (I.w j0 * (1 - Y j0)) +
                        ((1 / I.w j1) * g (I.w j1 * (1 - (Y j1 - ε))) -
                        (1 / I.w j1) * g (I.w j1 * (1 - Y j1))) =
                        ((g (I.w j1 * (1 - (Y j1 - ε))) - g (I.w j1 * (1 - Y j1))) * (I.w j0 * ε) -
                        (g (I.w j0 * (1 - Y j0)) - g (I.w j0 * (1 - (Y j0 + ε)))) * (I.w j1 * ε)) /
                        (I.w j0 * I.w j1 * ε) := by
                      field_simp
                      ring
                    rw [e]
                    apply div_neg_of_neg_of_pos (by linarith) (by positivity)
                  · rw [← hw1']
                    simp only [div_zero, zero_mul, sub_zero, add_zero]
                    have : g (I.w j0 * (1 - (Y j0 + ε))) < g (I.w j0 * (1 - Y j0)) :=
                      hsm (by nlinarith)
                    have h1w : 0 < 1 / I.w j0 := by positivity
                    nlinarith
                have hlt2 : objective I g x' < objective I g r.x := by
                  rw [hobj, hobj, Finset.sum_congr rfl (fun j _ => hterm j),
                    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
                    Finset.sum_ite_eq']
                  simp only [Finset.mem_univ, if_true]
                  linarith
                linarith [hmin' x' hfeas']
              · rw [← hxz]; simp
      have perA : ∀ A : Finset D₂,
          c * maxWeightMatch I.E I.w (firstStage ∪ secondStage A) Finset.univ ≤
            ∑ M, r.ρ M * twoStageWeight I M A := by
        intro A
        obtain ⟨Ms, hMs, hMseq⟩ := Finset.exists_mem_eq_sup'
          (matchings_nonempty I.E (firstStage ∪ secondStage A) Finset.univ) (weight I.w)
        unfold maxWeightMatch
        rw [hMseq]
        have hMsm : IsMatching I.E (firstStage ∪ secondStage A) Finset.univ Ms := by
          simpa [matchings] using hMs
        obtain ⟨hMsE, hMs1, hMs2⟩ := hMsm
        have hwMs : weight I.w Ms = ∑ e ∈ Ms, I.w e.2 := by
          unfold weight matchedSupply
          exact Finset.sum_image (fun e he e' he' h => hMs2 e he e' he' h)
        have hsecond : ∀ M : Finset ((D₁ ⊕ D₂) × S), ∑ e ∈ Ms, (if e.1.isLeft then 0 else
            I.w e.2 * (1 - if e.2 ∈ matchedSupply M then 1 else 0)) ≤
            maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M) := by
          intro M
          have hN : Ms.filter (fun e => e.1.isLeft = false ∧ e.2 ∉ matchedSupply M) ∈
              matchings I.E (secondStage A) (Finset.univ \ matchedSupply M) := by
            simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              simp only [Finset.mem_filter] at he
              obtain ⟨heM, hL, hS⟩ := he
              obtain ⟨hE, h1, -⟩ := hMsE e heM
              refine ⟨hE, ?_, by simp [hS]⟩
              rcases Finset.mem_union.1 h1 with h | h
              · exfalso
                simp only [firstStage, Finset.mem_image, Finset.mem_univ, true_and] at h
                obtain ⟨i, hi⟩ := h
                rw [← hi] at hL
                simp at hL
              · exact h
            · intro e he e' he' h
              exact hMs1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
            · intro e he e' he' h
              exact hMs2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
          have := Finset.le_sup' (weight I.w) hN
          refine le_trans (le_of_eq ?_) this
          have hwt : ∀ N ⊆ Ms, weight I.w N = ∑ e ∈ N, I.w e.2 := by
            intro N hN
            unfold weight matchedSupply
            exact Finset.sum_image (fun e he e' he' h => hMs2 e (hN he) e' (hN he') h)
          rw [hwt _ (Finset.filter_subset _ _)]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e _
          by_cases hL : e.1.isLeft = true
          · simp [hL]
          · by_cases h : e.2 ∈ matchedSupply M
            · simp [hL, h]
            · simp [hL, h]
        have hfirst : ∑ M, r.ρ M * weight I.w M = ∑ j, I.w j * Y j := by
          have hw : ∀ M : Finset ((D₁ ⊕ D₂) × S), weight I.w M = ∑ j, I.w j * (if j ∈ matchedSupply M then 1 else 0) := by
            intro M
            unfold weight
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [Finset.sum_congr rfl (fun M _ => by rw [hw M])]
          simp only [hYdef, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun M _ => by ring))
        have hsecexp : ∑ M, r.ρ M * ∑ e ∈ Ms, (if e.1.isLeft then 0 else
            I.w e.2 * (1 - if e.2 ∈ matchedSupply M then 1 else 0)) =
            ∑ e ∈ Ms, (if e.1.isLeft then 0 else I.w e.2 * (1 - Y e.2)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          by_cases hL : e.1.isLeft = true
          · simp [hL]
          · simp only [hL, if_false, Bool.false_eq_true]
            have : ∑ M, r.ρ M * (I.w e.2 * (1 - if e.2 ∈ matchedSupply M then 1 else 0)) =
                I.w e.2 * (∑ M, r.ρ M - Y e.2) := by
              simp only [hYdef]
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun M _ => by ring)
            rw [this, hρ1]
        have hL : ∑ e ∈ Ms, (if e.1.isLeft then I.w e.2 * (1 - Y e.2) else 0) ≤
            ∑ i, ∑ j', r.x i j' * (I.w j' * (1 - Y j')) := by
          calc ∑ e ∈ Ms, (if e.1.isLeft then I.w e.2 * (1 - Y e.2) else 0)
              ≤ ∑ e ∈ Ms, ∑ i, (if e.1 = Sum.inl i then
                  ∑ j', r.x i j' * (I.w j' * (1 - Y j')) else 0) := by
                apply Finset.sum_le_sum
                rintro ⟨u, j⟩ he
                cases u with
                | inl i =>
                  simp only [Sum.isLeft_inl, if_true, Sum.inl.injEq]
                  rw [Finset.sum_ite_eq]
                  simp only [Finset.mem_univ, if_true]
                  exact key i j (hMsE _ he).1
                | inr k => simp
            _ = ∑ i, ∑ e ∈ Ms, (if e.1 = Sum.inl i then
                  ∑ j', r.x i j' * (I.w j' * (1 - Y j')) else 0) := Finset.sum_comm
            _ ≤ _ := by
                apply Finset.sum_le_sum
                intro i _
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
                have hcard : (Ms.filter (fun e => e.1 = Sum.inl i)).card ≤ 1 :=
                  Finset.card_le_one.2 (fun a ha b hb => hMs1 a (Finset.mem_filter.1 ha).1 b
                    (Finset.mem_filter.1 hb).1
                    ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))
                have hcard' : ((Ms.filter (fun e => e.1 = Sum.inl i)).card : ℝ) ≤ 1 := by
                  exact_mod_cast hcard
                nlinarith [hα0 i]
        have hsq : ∑ e ∈ Ms, I.w e.2 * Y e.2 ^ 2 ≤ ∑ j, I.w j * Y j ^ 2 := by
          rw [← Finset.sum_image (f := fun j => I.w j * Y j ^ 2)
            (fun e he e' he' h => hMs2 e he e' he' h)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun j => mul_nonneg (I.w_nonneg j) (sq_nonneg _))
        have hαsum : ∑ i, ∑ j', r.x i j' * (I.w j' * (1 - Y j')) =
            ∑ j, I.w j * Y j * (1 - Y j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_mul, ← hy]
          ring
        have hcsum : c * ∑ e ∈ Ms, I.w e.2 ≤ ∑ e ∈ Ms, I.w e.2 * (1 - Y e.2 + Y e.2 ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro e _
          have := mul_le_mul_of_nonneg_left (hc' e.2) (I.w_nonneg e.2)
          linarith
        have hsplit : ∑ e ∈ Ms, I.w e.2 * (1 - Y e.2 + Y e.2 ^ 2) =
            ∑ e ∈ Ms, (if e.1.isLeft then I.w e.2 * (1 - Y e.2) else 0) +
            ∑ e ∈ Ms, (if e.1.isLeft then 0 else I.w e.2 * (1 - Y e.2)) +
            ∑ e ∈ Ms, I.w e.2 * Y e.2 ^ 2 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          split_ifs <;> ring
        have hval : ∑ M, r.ρ M * weight I.w M + ∑ e ∈ Ms, (if e.1.isLeft then 0 else
            I.w e.2 * (1 - Y e.2)) ≤ ∑ M, r.ρ M * twoStageWeight I M A := by
          rw [← hsecexp, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro M _
          unfold twoStageWeight
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith [hsecond M]) (hρ0 M)
        have hYY : ∑ j, I.w j * Y j = ∑ j, I.w j * Y j ^ 2 + ∑ j, I.w j * Y j * (1 - Y j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hwMs]
        linarith
      have hP : ∀ A : Finset D₂, 0 ≤ arrivalProb I A := fun A =>
        mul_nonneg (Finset.prod_nonneg (fun i _ => I.π_nonneg i))
          (Finset.prod_nonneg (fun i _ => sub_nonneg.2 (I.π_le_one i)))
      have hv : r.value = ∑ A, arrivalProb I A * ∑ M, r.ρ M * twoStageWeight I M A := by
        unfold Run.value expect
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun M _ => by ring))
      rw [hv]
      unfold optOffline expect
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A _
      have := mul_le_mul_of_nonneg_left (perA A) (hP A)
      linarith

end TwoStageMatch.Supplement

theorem solution : type_of% @TwoStageMatch.Supplement.theorem_ec3_p2o_stage3 := @TwoStageMatch.Supplement.theorem_ec3_p2o_stage3
