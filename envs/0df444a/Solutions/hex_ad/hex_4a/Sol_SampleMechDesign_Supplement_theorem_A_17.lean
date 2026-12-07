-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_17
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:33:08.065217+00:00
-- url     : https://prove2.me/submissions/3d402408-f3e5-4baa-9df3-dac221c05726

import Mathlib
import Definitions.hex_17.hex_c0.Def_SampleMechDesign_Supplement_amaProfit

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.17.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.34. For any `n, m ≥ 2`
and any `β ∈ (0, 1)` there is a set of `N = n^m − n` distinct `n`-bidder, `m`-item additive
valuation vectors `V = {v^1, …, v^N}` such that for any `H ⊆ V` there is a λ-auction `M_H` with
profit `0` on `v^i` if `v^i ∉ H` and profit at least `2 − 2β` on `v^i` otherwise.

**Formalization Note.** A λ-auction is an AMA with all weights `1` and boosts `λ ≥ 0`. Zero
cost, as in the construction (Lemmas A.18–A.19 omit the cost). `V` is an injective
`N`-tuple and `H` a set of its indices. The statement holds for every tie-breaking rule `tb`. -/
theorem solution {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (tb : BVal n m → Finset (Alloc n m) → Alloc n m) (htb : IsChoice tb) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : Fin (n ^ m - n) → AVal n m, Function.Injective V ∧
      ∀ H : Set (Fin (n ^ m - n)), ∃ lam : Alloc n m → ℝ, (∀ Q, 0 ≤ lam Q) ∧
        ∀ i, (i ∉ H → amaProfit (fun _ => 0) tb (fun _ => 1) lam (additiveVal (V i)) = 0) ∧
          (i ∈ H → 2 - 2 * β ≤ amaProfit (fun _ => 0) tb (fun _ => 1) lam (additiveVal (V i))) := by
            classical
            have hcardC : Fintype.card {f : Fin m → Fin n // ∀ x y, f x = f y} = n := by
              have e : {f : Fin m → Fin n // ∀ x y, f x = f y} ≃ Fin n :=
                { toFun := fun f => f.1 ⟨0, by omega⟩
                  invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
                  left_inv := by
                    intro f
                    apply Subtype.ext
                    funext x
                    exact f.2 _ _
                  right_inv := by intro c; rfl }
              rw [Fintype.card_congr e, Fintype.card_fin]
            have hcard : Fintype.card {f : Fin m → Fin n // ¬ ∀ x y, f x = f y} = n ^ m - n := by
              rw [Fintype.card_subtype_compl, hcardC]
              simp
            let σ := (Fintype.equivFinOfCardEq hcard).symm
            let val : (Fin m → Fin n) → AVal n m := fun g j i => if g i = j then 1 else -1
            have hvalinj : ∀ g g', val g = val g' → g = g' := by
              intro g g' h
              funext i
              have := congrFun (congrFun h (g i)) i
              simp only [val, if_pos rfl] at this
              by_contra hne
              rw [if_neg (Ne.symm hne)] at this
              norm_num at this
            have key : ∀ (f h : Fin m → ℝ) (i0 : Fin m), (∀ i, f i ≤ h i) → f i0 + 1 ≤ h i0 →
                ∑ i, f i + 1 ≤ ∑ i, h i := by
              intro f h i0 h1 h2
              have := Finset.single_le_sum (f := fun i => h i - f i) (fun i _ => sub_nonneg.mpr (h1 i))
                (Finset.mem_univ i0)
              rw [Finset.sum_sub_distrib] at this
              linarith
            have main : ∀ (g : Fin m → Fin n) (lam : Alloc n m → ℝ), (∀ Q, 0 ≤ lam Q) → (∀ Q, lam Q < 1) →
                amaProfit (fun _ => 0) tb (fun _ => 1) lam (additiveVal (val g)) =
                  ∑ k, (lam (fun i => if g i = k then none else some (g i)) - lam (fun i => some (g i))) := by
              intro g lam hl0 hl1
              let s : Fin m → Option (Fin n) → ℝ := fun i o => ∑ j, if o = some j then (if g i = j then (1:ℝ) else -1) else 0
              let sk : Fin n → Fin m → Option (Fin n) → ℝ := fun k i o => ∑ j ∈ Finset.univ.erase k, if o = some j then (if g i = j then (1:ℝ) else -1) else 0
              let R : Fin n → Alloc n m := fun k i => if g i = k then none else some (g i)
              let Qg : Alloc n m := fun i => some (g i)
              have I1 : ∀ i o, s i o ≤ 1 := by
                intro i o; rcases o with _ | j <;> simp [s, Finset.sum_ite_eq] <;> split_ifs <;> norm_num
              have I2 : ∀ i o, o ≠ some (g i) → s i o + 1 ≤ 1 := by
                intro i o ho; rcases o with _ | j <;> simp [s, Finset.sum_ite_eq] at ho ⊢
                rw [if_neg (Ne.symm ho)]; norm_num
              have I3 : ∀ i, s i (some (g i)) = 1 := by
                intro i; simp [s, Finset.sum_ite_eq]
              have I4 : ∀ k i o, o ≠ some k → sk k i o ≤ sk k i (R k i) := by
                intro k i o ho
                by_cases hg : g i = k <;> rcases o with _ | j <;> simp [sk, R, hg, Finset.sum_ite_eq] at ho ⊢ <;> split_ifs <;> simp_all
              have I5 : ∀ k i o, o ≠ some k → o ≠ R k i → sk k i o + 1 ≤ sk k i (R k i) := by
                intro k i o ho ho'
                by_cases hg : g i = k <;> rcases o with _ | j <;> simp [sk, R, hg, Finset.sum_ite_eq] at ho ho' ⊢ <;> split_ifs <;> simp_all
              have I6 : ∀ k i, sk k i (some (g i)) = sk k i (R k i) := by
                intro k i
                by_cases hg : g i = k <;> simp [sk, R, hg, Finset.sum_ite_eq]
              have hS : ∀ Q, amaScore (fun _ => 0) (fun _ => 1) lam (additiveVal (val g)) Q = ∑ i, s i (Q i) + lam Q := by
                intro Q
                simp only [amaScore, additiveVal, Alloc.bundle, one_mul, sub_zero, s, val, Finset.sum_filter]
                rw [Finset.sum_comm]
              have hSk : ∀ k Q, amaScoreWithout (fun _ => 0) k (fun _ => 1) lam (additiveVal (val g)) Q = ∑ i, sk k i (Q i) + lam Q := by
                intro k Q
                simp only [amaScoreWithout, additiveVal, Alloc.bundle, one_mul, sub_zero, sk, val, Finset.sum_filter]
                rw [Finset.sum_comm]
              have hsum_le : ∀ Q : Alloc n m, Q ≠ Qg → ∑ i, s i (Q i) + 1 ≤ ∑ i, s i (Qg i) := by
                intro Q hQ
                obtain ⟨i0, hi0⟩ : ∃ i0, Q i0 ≠ Qg i0 := by
                  by_contra h; push_neg at h; exact hQ (funext h)
                exact key _ _ i0 (fun i => by simp only [Qg]; rw [I3]; exact I1 _ _)
                  (by simp only [Qg]; rw [I3]; exact I2 _ _ hi0)
              have hargmax : amaAllocation (fun _ => 0) tb (fun _ => 1) lam (additiveVal (val g)) = Qg := by
                have hmem : Qg ∈ amaArgmax (fun _ => 0) (fun _ => 1) lam (additiveVal (val g)) := by
                  simp only [amaArgmax, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro Q'
                  rw [hS, hS]
                  by_cases h : Q' = Qg
                  · rw [h]
                  · have := hsum_le Q' h; have := hl1 Q'; have := hl0 Qg; linarith
                have h1 := htb (additiveVal (val g)) _ ⟨Qg, hmem⟩
                unfold amaAllocation
                replace h1 := (Finset.mem_filter.mp h1).2
                by_contra hne
                have h2 := h1 Qg
                rw [hS, hS] at h2
                have := hsum_le _ hne
                have := hl1 (tb (additiveVal (val g)) (amaArgmax (fun x => 0) (fun x => 1) lam (additiveVal (val g))))
                have := hl0 Qg
                linarith
              have hW : ∀ k, amaWelfareWithout (fun _ => 0) k (fun _ => 1) lam (additiveVal (val g)) = ∑ i, sk k i (R k i) + lam (R k) := by
                intro k
                apply le_antisymm
                · apply Finset.sup'_le
                  intro Q hQ
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Alloc.bundle, Finset.filter_eq_empty_iff] at hQ
                  rw [hSk]
                  by_cases h : Q = R k
                  · rw [h]
                  · obtain ⟨i0, hi0⟩ : ∃ i0, Q i0 ≠ R k i0 := by
                      by_contra h'; push_neg at h'; exact h (funext h')
                    have := key (fun i => sk k i (Q i)) (fun i => sk k i (R k i)) i0
                      (fun i => I4 k i _ (hQ trivial)) (I5 k i0 _ (hQ trivial) hi0)
                    linarith [hl1 Q, hl0 (R k)]
                · rw [← hSk]
                  apply Finset.le_sup' (f := amaScoreWithout (fun _ => 0) k (fun _ => 1) lam (additiveVal (val g)))
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Alloc.bundle, Finset.filter_eq_empty_iff]
                  intro i _
                  simp only [R]
                  split_ifs with hg
                  · simp
                  · simpa using hg
              simp only [amaProfit, amaPayment, hargmax, hW, hSk, sub_zero, div_one, one_mul]
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.sum_congr rfl (fun i _ => I6 k i)]
              ring
            refine ⟨fun a => val (σ a).1, ?_, ?_⟩
            · intro a b h
              exact σ.injective (Subtype.ext (hvalinj _ _ h))
            · intro H
              let lam : Alloc n m → ℝ := fun Q => if ∃ a ∈ H, Q = fun i => some ((σ a).1 i) then 0 else 1 - β
              have hl0 : ∀ Q, 0 ≤ lam Q := by intro Q; simp only [lam]; split_ifs <;> linarith
              have hl1 : ∀ Q, lam Q < 1 := by intro Q; simp only [lam]; split_ifs <;> linarith
              refine ⟨lam, hl0, fun a => ?_⟩
              have hm := main (σ a).1 lam hl0 hl1
              rw [hm]
              constructor
              · intro ha
                apply Finset.sum_eq_zero
                intro k _
                have e1 : lam (fun i => some ((σ a).1 i)) = 1 - β := by
                  simp only [lam]; rw [if_neg]; rintro ⟨a', ha', h⟩
                  have : (σ a).1 = (σ a').1 := funext fun i => Option.some_injective _ (congrFun h i)
                  exact ha (σ.injective (Subtype.ext this) ▸ ha')
                have e2 : lam (fun i => if (σ a).1 i = k then none else some ((σ a).1 i)) = 1 - β := by
                  simp only [lam]; rw [if_neg]; rintro ⟨a', ha', h⟩
                  have : (σ a).1 = (σ a').1 := funext fun i => by
                    have := congrFun h i
                    split_ifs at this with h'
                    exact Option.some_injective _ this
                  exact ha (σ.injective (Subtype.ext this) ▸ ha')
                rw [e1, e2]; ring
              · intro ha
                obtain ⟨x, y, hxy⟩ : ∃ x y, (σ a).1 x ≠ (σ a).1 y := by
                  have := (σ a).2; push_neg at this; exact this
                have e1 : lam (fun i => some ((σ a).1 i)) = 0 := by
                  simp only [lam]; rw [if_pos ⟨a, ha, rfl⟩]
                have e2 : ∀ k x, (σ a).1 x = k →
                    lam (fun i => if (σ a).1 i = k then none else some ((σ a).1 i)) = 1 - β := by
                  intro k x hx; simp only [lam]; rw [if_neg]; rintro ⟨a', _, h⟩
                  have := congrFun h x; simp [hx] at this
                calc 2 - 2 * β
                    = (lam (fun i => if (σ a).1 i = (σ a).1 x then none else some ((σ a).1 i))
                        - lam (fun i => some ((σ a).1 i)))
                      + (lam (fun i => if (σ a).1 i = (σ a).1 y then none else some ((σ a).1 i))
                        - lam (fun i => some ((σ a).1 i))) := by
                        rw [e1, e2 _ x rfl, e2 _ y rfl]; ring
                  _ = ∑ k ∈ {(σ a).1 x, (σ a).1 y},
                        (lam (fun i => if (σ a).1 i = k then none else some ((σ a).1 i))
                          - lam (fun i => some ((σ a).1 i))) := by rw [Finset.sum_pair hxy]
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                        (fun k _ _ => by rw [e1]; linarith [hl0 (fun i => if (σ a).1 i = k then none else some ((σ a).1 i))])
