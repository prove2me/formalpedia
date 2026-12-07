-- Prove2me | solution 1 for SampleMechDesign.Supplement.lemma_A_15
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:30.260484+00:00
-- url     : https://prove2.me/submissions/0e988e58-fdcf-4261-a103-84cf16f58f8d

import Mathlib
import Definitions.hex_81.hex_79.Def_SampleMechDesign_Supplement_mbaProfit

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Lemma A.15, corrected at the tie point.** Balcan, Sandholm, Vitercik,
arXiv:1705.00243v6, p.32 (proof pp.33–34). For a valuation vector `v`, let `profit_v(γ)` be the
profit of the `γ`-MBA on `v`. There is `γ* ∈ [0, ∞)` such that either `profit_v` is
non-decreasing on `[0, γ*]` and non-increasing on `(γ*, ∞)`, or it is non-decreasing on
`[0, γ*)` and non-increasing on `[γ*, ∞)`.

**Formalization Note.** Correction: the paper asserts the first alternative only, and it fails
for tie-breaking rules that pick a grand-bundle allocation at the tie point `γ*`. Counterexample
(zero cost, `n = m = 2`): buyer 1 values every bundle containing item 1 at `2`, buyer 2 every
bundle containing item 2 at `2`, all other bundles `0`; ties broken towards allocations giving the
grand bundle to a buyer. Then `profit_v(γ) = 2γ` on `[0, 2)` and `profit_v(γ) = 2` on `[2, ∞)`,
which is non-decreasing on `[0, 2)` and non-increasing on `[2, ∞)`, but has no `γ*` of the
printed kind. At `γ*` the profit jumps down by `γ*` (the boost is lost), so the value at `γ*` is
the left limit or the right value according to the tie-break; the two alternatives cover both.
The statement holds for every cost function `c`, every valuation vector and every tie-breaking
rule `tb`. -/
theorem solution {n m : ℕ} (c : Bundles n m → ℝ)
    (tb : BVal n m → Finset (Alloc n m) → Alloc n m) (htb : IsChoice tb) (v : BVal n m) :
    ∃ γs : ℝ, 0 ≤ γs ∧
      ((MonotoneOn (fun γ => mbaProfit c tb γ v) (Set.Icc 0 γs) ∧
          AntitoneOn (fun γ => mbaProfit c tb γ v) (Set.Ioi γs)) ∨
        (MonotoneOn (fun γ => mbaProfit c tb γ v) (Set.Ico 0 γs) ∧
          AntitoneOn (fun γ => mbaProfit c tb γ v) (Set.Ici γs))) := by
            classical
            let g : Alloc n m → Prop := fun Q => ∃ j, Q.bundle j = Finset.univ
            let W : Alloc n m → ℝ := fun Q => ∑ j, v j (Q.bundle j) - c Q.bundles
            let QS : ℝ → Alloc n m := fun γ => amaAllocation c tb (fun _ => 1) (mbaBoost γ) v
            let M : Fin n → ℝ → ℝ := fun j γ => amaWelfareWithout c j (fun _ => 1) (mbaBoost γ) v
            have hboost : ∀ γ Q, mbaBoost (n:=n) (m:=m) γ Q = if g Q then γ else 0 := fun _ _ => rfl
            have hscore : ∀ γ Q, amaScore c (fun _ => 1) (mbaBoost γ) v Q
                = W Q + (if g Q then γ else 0) := by
              intro γ Q; simp only [amaScore, one_mul, W, hboost]; ring
            have hopt : ∀ γ Q, W Q + (if g Q then γ else 0) ≤ W (QS γ) + (if g (QS γ) then γ else 0) := by
              intro γ Q
              have hne : (amaArgmax c (fun _ => 1) (mbaBoost γ) v).Nonempty := by
                obtain ⟨Q0, -, hQ0⟩ := Finset.exists_max_image Finset.univ
                  (amaScore c (fun _ => 1) (mbaBoost γ) v) Finset.univ_nonempty
                exact ⟨Q0, by simp only [amaArgmax, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun Q' => hQ0 Q' (Finset.mem_univ _)⟩⟩
              have hmem := htb v _ hne
              simp only [amaArgmax, Finset.mem_filter] at hmem
              have := hmem.2 Q
              rw [hscore, hscore] at this
              exact this
            have herase : ∀ (x : Fin n → ℝ) (j : Fin n), ∑ ℓ ∈ Finset.univ.erase j, x ℓ = ∑ ℓ, x ℓ - x j := by
              intro x j
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            have hprofit : ∀ γ, mbaProfit c tb γ v
                = ∑ j, M j γ - ((n:ℝ) - 1) * W (QS γ) - n * (if g (QS γ) then γ else 0) := by
              intro γ
              simp only [mbaProfit, amaProfit, amaPayment, amaScoreWithout, M, QS, W, one_mul, div_one]
              simp only [herase, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← hboost]
              ring
            have hMmono : ∀ j γ γ', γ ≤ γ' → M j γ ≤ M j γ' := by
              intro j γ γ' h
              simp only [M, amaWelfareWithout]
              apply Finset.sup'_le
              intro Q hQ
              apply Finset.le_sup'_of_le _ hQ
              simp only [amaScoreWithout, hboost]
              split_ifs <;> linarith
            have hManti : ∀ j γ γ', γ ≤ γ' → M j γ' ≤ M j γ + (γ' - γ) := by
              intro j γ γ' h
              simp only [M, amaWelfareWithout]
              apply Finset.sup'_le
              intro Q hQ
              have := Finset.le_sup' (amaScoreWithout c j (fun _ => 1) (mbaBoost γ) v) hQ
              simp only [amaScoreWithout, hboost] at this ⊢
              split_ifs at this ⊢ <;> linarith
            have hNN : ∀ γ γ', ¬ g (QS γ) → ¬ g (QS γ') → W (QS γ) = W (QS γ') := by
              intro γ γ' h1 h2
              have a1 := hopt γ (QS γ')
              have a2 := hopt γ' (QS γ)
              rw [if_neg h1, if_neg h2] at a1 a2
              linarith
            have hGG : ∀ γ γ', g (QS γ) → g (QS γ') → W (QS γ) = W (QS γ') := by
              intro γ γ' h1 h2
              have a1 := hopt γ (QS γ')
              have a2 := hopt γ' (QS γ)
              rw [if_pos h1, if_pos h2] at a1 a2
              linarith
            have hup : ∀ γ γ', γ < γ' → g (QS γ) → g (QS γ') := by
              intro γ γ' h h1
              by_contra h2
              have a1 := hopt γ (QS γ')
              have a2 := hopt γ' (QS γ)
              rw [if_pos h1, if_neg h2] at a1 a2
              linarith
            have L1 : ∀ γ γ', γ ≤ γ' → ¬ g (QS γ) → ¬ g (QS γ') →
                mbaProfit c tb γ v ≤ mbaProfit c tb γ' v := by
              intro γ γ' h h1 h2
              rw [hprofit, hprofit, if_neg h1, if_neg h2, hNN γ γ' h1 h2]
              have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hMmono j γ γ' h)
              linarith
            have L2 : ∀ γ γ', γ ≤ γ' → g (QS γ) → g (QS γ') →
                mbaProfit c tb γ' v ≤ mbaProfit c tb γ v := by
              intro γ γ' h h1 h2
              rw [hprofit, hprofit, if_pos h1, if_pos h2, hGG γ γ' h1 h2]
              have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hManti j γ γ' h)
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at this
              linarith
            by_cases hT : ∃ γ, 0 ≤ γ ∧ g (QS γ)
            · let T : Set ℝ := {γ | 0 ≤ γ ∧ g (QS γ)}
              have hne : T.Nonempty := hT
              have hbdd : BddBelow T := ⟨0, fun x hx => hx.1⟩
              have h0 : 0 ≤ sInf T := le_csInf hne (fun x hx => hx.1)
              have hlow : ∀ γ, 0 ≤ γ → γ < sInf T → ¬ g (QS γ) := by
                intro γ h0 h1 h2
                have := csInf_le hbdd ⟨h0, h2⟩
                linarith
              have hhigh : ∀ γ, sInf T < γ → g (QS γ) := by
                intro γ h
                obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt hne h
                exact hup t γ htl ht.2
              refine ⟨sInf T, h0, ?_⟩
              by_cases hs : g (QS (sInf T))
              · right
                have hG : ∀ x, sInf T ≤ x → g (QS x) := by
                  intro x hx
                  rcases eq_or_lt_of_le hx with h | h
                  · rw [← h]; exact hs
                  · exact hhigh x h
                constructor
                · intro a ha b hb hab
                  exact L1 a b hab (hlow a ha.1 ha.2) (hlow b hb.1 hb.2)
                · intro a ha b hb hab
                  exact L2 a b hab (hG a ha) (hG b hb)
              · left
                have hN : ∀ x, 0 ≤ x → x ≤ sInf T → ¬ g (QS x) := by
                  intro x hx0 hx
                  rcases eq_or_lt_of_le hx with h | h
                  · rw [h]; exact hs
                  · exact hlow x hx0 h
                constructor
                · intro a ha b hb hab
                  exact L1 a b hab (hN a ha.1 ha.2) (hN b hb.1 hb.2)
                · intro a ha b hb hab
                  exact L2 a b hab (hhigh a ha) (hhigh b hb)
            · push Not at hT
              have hng : ∀ Q, ¬ g Q := by
                intro Q hQ
                set γ : ℝ := |W (QS 0) - W Q| + 1 with hγ
                have hγ0 : 0 ≤ γ := by positivity
                have e := hNN γ 0 (hT γ hγ0) (hT 0 le_rfl)
                have a := hopt γ Q
                rw [if_pos hQ, if_neg (hT γ hγ0), e] at a
                have := le_abs_self (W (QS 0) - W Q)
                linarith
              have hb : ∀ γ, mbaBoost (n:=n) (m:=m) γ = mbaBoost 0 := by
                intro γ; funext Q; rw [hboost, hboost, if_neg (hng Q), if_neg (hng Q)]
              have hc : ∀ γ, mbaProfit c tb γ v = mbaProfit c tb 0 v := by
                intro γ; unfold mbaProfit; rw [hb γ]
              refine ⟨0, le_rfl, Or.inl ⟨?_, ?_⟩⟩
              · intro a _ b _ _; simp only [hc a, hc b, le_refl]
              · intro a _ b _ _; simp only [hc a, hc b, le_refl]
