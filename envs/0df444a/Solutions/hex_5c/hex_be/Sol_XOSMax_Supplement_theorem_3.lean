-- Prove2me | solution 1 for XOSMax.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:52:07.865689+00:00
-- url     : https://prove2.me/submissions/a2e0bf07-4f52-4149-8cde-125b0feefcd1

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_6f.hex_2d.Def_XOSMax_Supplement_RandomizedProg

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg Filter Asymptotics

/-- **Theorem 3 (corrected: zero-error randomized algorithms).** Beating ratio `n^(1-ε)` for
general XOS maximization requires `δ·2^(Ω(n^c))` value-oracle calls with probability at least
`1-δ`; and one distribution of XOS instances forces every `o(n/log n)`-approximation algorithm to
make `δ·n^(ω(1))` calls with probability at least `1-δ` (Filmus, Kawase, Kobayashi & Yamaguchi,
arXiv:1811.09045v3, Theorem 3, p.2, restated p.11).

**Formalization Note** As for Theorem 5, the p.2 in-expectation definition of a randomized
approximation algorithm makes both clauses false (mix exhaustive search, with vanishing
probability, with the `n`-query best-singleton algorithm). The proof treats algorithms that find a
valuable set on every run, so `A` must return an `α`-maximizer on every program in its support and
every instance in the distribution's support. Part 1: `2^(Ω(n^c))` is `2^(C n^c)` with `C > 0`
after a threshold `N`; the distribution may depend on `n`. Part 2 keeps the printed quantifier
order: one family of distributions `D n` is fixed before the ratio `α = o(n/log n)` (with
`α ≥ 1`, the source's range of ratios), and `n^(ω(1))` is `n^(h n)` with `h → ∞`, `h` depending
only on `α`. `log` is the natural logarithm. -/
theorem solution :
    (∀ ε : ℝ, 0 < ε →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ D : PMF (Finset (Fin n) → ℝ),
          (∀ f ∈ D.support, ∃ k : ℕ, IsKXOS k f) ∧
          ∀ A : RandomizedProg (Fin n) (Finset (Fin n)),
            (∀ f ∈ D.support, ∀ p ∈ A.support,
              IsMaximizerApprox Finset.univ (Real.rpow n (1 - ε)) f (run f p).1) →
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              1 - δ ≤ ∑' f, (D f).toReal *
                ∑' p, (A p).toReal *
                  if δ * Real.rpow 2 (C * Real.rpow n c) ≤ queries f p then 1 else 0) ∧
    (∃ D : (n : ℕ) → PMF (Finset (Fin n) → ℝ),
      (∀ n, ∀ f ∈ (D n).support, ∃ k : ℕ, IsKXOS k f) ∧
      ∀ α : ℕ → ℝ, (∀ n, 1 ≤ α n) →
        α =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n) →
        ∃ h : ℕ → ℝ, Tendsto h atTop atTop ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ A : RandomizedProg (Fin n) (Finset (Fin n)),
            (∀ f ∈ (D n).support, ∀ p ∈ A.support,
              IsMaximizerApprox Finset.univ (α n) f (run f p).1) →
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              1 - δ ≤ ∑' f, (D n f).toReal *
                ∑' p, (A p).toReal *
                  if δ * Real.rpow n (h n) ≤ queries f p then 1 else 0) := by
                    -- agreement lemma
                    have hagree : ∀ {E β : Type} (p : OracleProg E β) (f g : Finset E → ℝ),
                        (∀ x ∈ trace g p, f x.1 = g x.1) → (run f p).1 = (run g p).1 := by
                      intro E β p
                      induction p with
                      | ret a => intro f g _; rfl
                      | query X k ih =>
                        intro f g h
                        have hX : f X = g X := h (X, g X) (by simp [trace])
                        simp only [run]
                        rw [hX]
                        exact ih (g X) f g (fun x hx => h x (by simp [trace, hx]))
                      | step p ih =>
                        intro f g h
                        simp only [run]
                        exact ih f g (fun x hx => h x (by simpa [trace] using hx))
                    have hq1 : ∀ {E β : Type} (p : OracleProg E β) (f g : Finset E → ℝ),
                        1 ≤ queries g p → 1 ≤ queries f p := by
                      intro E β p
                      induction p with
                      | ret a => intro f g h; simp [queries, trace] at h
                      | query X k ih => intro f g _; simp [queries, trace]
                      | step p ih => intro f g h; simp only [queries, trace] at h ⊢; exact ih f g h
                    -- final probability step
                    have hfin : ∀ {E : Type} (D : PMF (Finset E → ℝ)) (g : Finset E → ℝ) (T : ℝ)
                        (A : RandomizedProg E (Finset E)),
                        1 ≤ T → 1 - 1 / T ≤ (D g).toReal →
                        (∀ p ∈ A.support, T ≤ (queries g p : ℝ)) →
                        ∀ δ : ℝ, 0 < δ → δ < 1 →
                          1 - δ ≤ ∑' f, (D f).toReal * ∑' p, (A p).toReal *
                            if δ * T ≤ queries f p then 1 else 0 := by
                      intro E D g T A hT hDg hQ δ hδ0 hδ1
                      have hA1 : ∑' p, (A p).toReal = 1 := by
                        rw [← ENNReal.tsum_toReal_eq (fun p => PMF.apply_ne_top A p), PMF.tsum_coe]; simp
                      have hD1 : ∑' f, (D f).toReal = 1 := by
                        rw [← ENNReal.tsum_toReal_eq (fun p => PMF.apply_ne_top D p), PMF.tsum_coe]; simp
                      have hAs : Summable fun p => (A p).toReal := ENNReal.summable_toReal (by simp)
                      have hDs : Summable fun f => (D f).toReal := ENNReal.summable_toReal (by simp)
                      set G : (Finset E → ℝ) → ℝ := fun f => ∑' p, (A p).toReal *
                            if δ * T ≤ queries f p then 1 else 0 with hGdef
                      have hGs : ∀ f, Summable fun p => (A p).toReal * if δ * T ≤ queries f p then (1:ℝ) else 0 :=
                        fun f => Summable.of_nonneg_of_le (fun p => by positivity)
                          (fun p => by split_ifs <;> simp) hAs
                      have hG0 : ∀ f, 0 ≤ G f := fun f => tsum_nonneg (fun p => by positivity)
                      have hG1 : ∀ f, G f ≤ 1 := fun f => by
                        rw [← hA1]; exact (hGs f).tsum_le_tsum (fun p => by split_ifs <;> simp) hAs
                      have hGeq : ∀ f, (∀ p ∈ A.support, δ * T ≤ queries f p) → G f = 1 := by
                        intro f hf
                        rw [← hA1]
                        apply tsum_congr
                        intro p
                        by_cases hp : p ∈ A.support
                        · simp [hf p hp]
                        · have : A p = 0 := by simpa [PMF.mem_support_iff] using hp
                          simp [this]
                      have hS : Summable fun f => (D f).toReal * G f :=
                        Summable.of_nonneg_of_le (fun f => mul_nonneg ENNReal.toReal_nonneg (hG0 f))
                          (fun f => mul_le_of_le_one_right ENNReal.toReal_nonneg (hG1 f)) hDs
                      change 1 - δ ≤ ∑' f, (D f).toReal * G f
                      by_cases hc : δ * T ≤ 1
                      · have : ∀ f, G f = 1 := by
                          intro f; apply hGeq; intro p hp
                          have h1 : (1:ℝ) ≤ queries g p := le_trans hT (hQ p hp)
                          have h2 := hq1 p f g (by exact_mod_cast h1)
                          exact le_trans hc (by exact_mod_cast h2)
                        simp only [this, mul_one, hD1]; linarith
                      · push Not at hc
                        have hGg : G g = 1 := by
                          apply hGeq; intro p hp
                          have := hQ p hp
                          nlinarith
                        have hle : (D g).toReal * G g ≤ ∑' f, (D f).toReal * G f :=
                          hS.le_tsum g (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hG0 j))
                        rw [hGg, mul_one] at hle
                        have : 1 / T < δ := by rw [div_lt_iff₀ (by linarith)]; linarith
                        linarith
                    obtain ⟨F, hF⟩ : ∃ F : (n : ℕ) → ℕ → Finset (Fin n) → Finset (Fin n) → ℝ, ∀ n t S X,
                        F n t S X = max (if X.Nonempty then (1:ℝ) else 0)
                          (∑ v ∈ X, if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ)))) :=
                      ⟨fun n t S X => max (if X.Nonempty then (1:ℝ) else 0)
                          (∑ v ∈ X, if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ)))), fun _ _ _ _ => rfl⟩
                    obtain ⟨g, hg⟩ : ∃ g : (n : ℕ) → Finset (Fin n) → ℝ, ∀ n X,
                        g n X = if X.Nonempty then (1:ℝ) else 0 := ⟨fun n X => if X.Nonempty then (1:ℝ) else 0, fun _ _ => rfl⟩
                    have hsum : ∀ (n t : ℕ) (S X : Finset (Fin n)),
                        (∑ v ∈ X, if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ))))
                          = (X ∩ S).card * (1/(t:ℝ)) + (X \ S).card * (-((n:ℝ) * (1/(t:ℝ)))) := by
                      intro n t S X
                      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
                        Finset.filter_mem_eq_inter]
                      rw [Finset.filter_notMem_eq_sdiff]
                    have hbase : ∀ n, F n 0 ∅ = g n := by
                      intro n; funext X
                      rw [hF, hg]
                      simp only [Finset.notMem_empty, if_false, Nat.cast_zero, div_zero, mul_zero, neg_zero,
                        Finset.sum_const_zero]
                      split_ifs <;> simp
                    have hKL : ∀ n t (S X : Finset (Fin n)), 1 ≤ t → F n t S X ≠ g n X →
                        X ⊆ S ∧ (t:ℝ) < X.card := by
                      intro n t S X ht hne
                      have htpos : (0:ℝ) < t := by exact_mod_cast ht
                      rw [hF, hg] at hne
                      rw [hsum] at hne
                      by_cases hX : X.Nonempty
                      · simp only [hX, if_true] at hne
                        by_cases hXS : X ⊆ S
                        · refine ⟨hXS, ?_⟩
                          have h1 : X ∩ S = X := Finset.inter_eq_left.mpr hXS
                          have h2 : X \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hXS
                          rw [h1, h2] at hne
                          simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at hne
                          by_contra hlt
                          push Not at hlt
                          apply hne
                          apply max_eq_left
                          rw [mul_one_div, div_le_one htpos]; exact hlt
                        · exfalso
                          apply hne
                          apply max_eq_left
                          have hne' : (X \ S).Nonempty := by
                            rw [Finset.nonempty_iff_ne_empty]; intro h
                            exact hXS (Finset.sdiff_eq_empty_iff_subset.mp h)
                          have hc1 : (1:ℝ) ≤ (X \ S).card := by exact_mod_cast hne'.card_pos
                          have hc2 : ((X ∩ S).card : ℝ) ≤ n := by
                            have := Finset.card_le_univ (X ∩ S); simp at this; exact_mod_cast this
                          have hn0 : (0:ℝ) ≤ n := by positivity
                          have hti : 0 < 1/(t:ℝ) := by positivity
                          nlinarith [mul_le_mul_of_nonneg_right hc2 hti.le, mul_le_mul_of_nonneg_right hc1 (mul_nonneg hn0 hti.le)]
                      · simp only [hX, if_false] at hne
                        have : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
                        subst this
                        simp at hne
                    have hXOS : ∀ n t (S : Finset (Fin n)), IsKXOS (n+1) (F n t S) := by
                      intro n t S
                      let w : Fin (n+1) → Fin n → ℝ := fun i v => if h : (i:ℕ) < n then (if v = ⟨i.val, h⟩ then (1:ℝ) else 0)
                        else (if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ))))
                      refine ⟨w, ?_⟩
                      intro X
                      have hlast : (∑ v ∈ X, w (Fin.last n) v)
                          = ∑ v ∈ X, (if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ)))) :=
                        Finset.sum_congr rfl (fun v _ => dif_neg (lt_irrefl n))
                      have hsing : ∀ i : Fin (n+1), ∀ h : (i:ℕ) < n,
                          (∑ v ∈ X, w i v) = if (⟨i.val, h⟩ : Fin n) ∈ X then 1 else 0 := by
                        intro i h
                        rw [Finset.sum_congr rfl (fun v _ => (dif_pos h : w i v = _)), Finset.sum_ite_eq']
                      constructor
                      · by_cases hc : (if X.Nonempty then (1:ℝ) else 0) ≤
                            ∑ v ∈ X, (if v ∈ S then (1/(t:ℝ)) else -((n:ℝ) * (1/(t:ℝ))))
                        · refine ⟨Fin.last n, ?_⟩
                          show (∑ v ∈ X, w (Fin.last n) v) = F n t S X
                          rw [hlast, hF, max_eq_right hc]
                        · push Not at hc
                          have hX : X.Nonempty := by
                            by_contra hX
                            rw [Finset.not_nonempty_iff_eq_empty] at hX
                            subst hX
                            rw [if_neg (Finset.not_nonempty_empty), Finset.sum_empty] at hc
                            exact lt_irrefl _ hc
                          obtain ⟨v0, hv0⟩ := hX
                          refine ⟨v0.castSucc, ?_⟩
                          show (∑ v ∈ X, w v0.castSucc v) = F n t S X
                          have hXn : X.Nonempty := ⟨v0, hv0⟩
                          rw [hsing v0.castSucc v0.isLt, hF, max_eq_left hc.le, if_pos hXn]
                          exact if_pos hv0
                      · rintro _ ⟨i, rfl⟩
                        by_cases h : (i:ℕ) < n
                        · show (∑ v ∈ X, w i v) ≤ F n t S X
                          rw [hsing i h, hF]
                          apply le_trans _ (le_max_left _ _)
                          by_cases hm : (⟨i.val, h⟩ : Fin n) ∈ X
                          · rw [if_pos hm, if_pos ⟨_, hm⟩]
                          · rw [if_neg hm]
                            split_ifs <;> norm_num
                        · have : i = Fin.last n := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
                          subst this
                          show (∑ v ∈ X, w (Fin.last n) v) ≤ F n t S X
                          rw [hlast, hF]; exact le_max_right _ _
                    have hcount : ∀ n (Z : Finset (Fin n)),
                        (Finset.univ.filter (fun S => Z ⊆ S)).card * 2^Z.card ≤ 2^n := by
                      intro n Z
                      have h1 : Finset.univ.filter (fun S => Z ⊆ S) ⊆ (Zᶜ).powerset.image (fun T => T ∪ Z) := by
                        intro S hS
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
                        simp only [Finset.mem_image, Finset.mem_powerset]
                        refine ⟨S \ Z, ?_, ?_⟩
                        · intro x hx; simp [Finset.mem_sdiff] at hx; simp [hx.2]
                        · exact Finset.sdiff_union_of_subset hS
                      have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
                      rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin] at h2
                      have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
                      calc _ ≤ 2^(n - Z.card) * 2^Z.card := Nat.mul_le_mul_right _ h2
                        _ = 2^n := by rw [← pow_add, Nat.sub_add_cancel hZ]
                    have hhalf : ∀ n, 2^n ≤ 2 * (Finset.univ.filter (fun S : Finset (Fin n) => n ≤ 2*S.card)).card := by
                      intro n
                      set A := Finset.univ.filter (fun S : Finset (Fin n) => n ≤ 2*S.card)
                      have h1 : (Finset.univ : Finset (Finset (Fin n))) ⊆ A ∪ A.image (fun S => Sᶜ) := by
                        intro S _
                        by_cases hS : n ≤ 2 * S.card
                        · exact Finset.mem_union_left _ (by simp [A, hS])
                        · apply Finset.mem_union_right
                          simp only [Finset.mem_image]
                          refine ⟨Sᶜ, ?_, compl_compl S⟩
                          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_compl, Fintype.card_fin]
                          have : S.card ≤ n := by simpa using Finset.card_le_univ S
                          omega
                      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
                      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h2
                      have h3 := (Finset.card_image_le (s := A) (f := fun S => Sᶜ))
                      omega
                    have hcover : ∀ (n t : ℕ) (α : ℝ), 1 ≤ t → 0 < α → 2 * (t:ℝ) * α < n →
                        ∀ p : OracleProg (Fin n) (Finset (Fin n)),
                        (∀ S, IsMaximizerApprox Finset.univ α (F n t S) (run (F n t S) p).1) →
                        2^t ≤ queries (g n) p + 1 := by
                      intro n t α ht hα h2 p hp
                      have htpos : (0:ℝ) < t := by exact_mod_cast ht
                      set Y := (run (g n) p).1 with hY
                      set L := ((trace (g n) p).map Prod.fst).toFinset with hL
                      set A := Finset.univ.filter (fun S : Finset (Fin n) => n ≤ 2*S.card) with hA
                      let C : Finset (Fin n) → Finset (Finset (Fin n)) := fun Z =>
                        if t < Z.card then Finset.univ.filter (fun S => Z ⊆ S) else ∅
                      have hC : ∀ Z, (C Z).card * 2^(t+1) ≤ 2^n := by
                        intro Z
                        by_cases hZ : t < Z.card
                        · simp only [C, hZ, if_true]
                          calc _ ≤ (Finset.univ.filter (fun S => Z ⊆ S)).card * 2^Z.card :=
                                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hZ)
                            _ ≤ 2^n := hcount n Z
                        · simp [C, hZ]
                      have hsub : A ⊆ C Y ∪ L.biUnion C := by
                        intro S hS
                        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hS
                        by_cases hall : ∀ X ∈ L, F n t S X = g n X
                        · have hrun : (run (F n t S) p).1 = Y :=
                            hagree p (F n t S) (g n) (fun x hx => hall x.1 (by
                              rw [hL, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩))
                          have hv := (hp S).2 S (Finset.subset_univ _)
                          rw [hrun] at hv
                          have hSS : (S.card : ℝ) * (1/(t:ℝ)) ≤ F n t S S := by
                            rw [hF, hsum]; simp
                          have hgt : 1 < F n t S Y := by
                            have hS' : (n:ℝ) ≤ 2 * S.card := by exact_mod_cast hS
                            have : 1 < (1/α) * ((S.card : ℝ) * (1/(t:ℝ))) := by
                              rw [show (1/α) * ((S.card : ℝ) * (1/(t:ℝ))) = S.card / (t * α) by ring]
                              rw [lt_div_iff₀ (by positivity)]; linarith
                            calc (1:ℝ) < (1/α) * ((S.card : ℝ) * (1/(t:ℝ))) := this
                              _ ≤ (1/α) * F n t S S := by gcongr
                              _ ≤ _ := hv
                          have hne : F n t S Y ≠ g n Y := by
                            intro h; rw [h] at hgt; rw [hg] at hgt; split_ifs at hgt <;> linarith
                          obtain ⟨h1, h3⟩ := hKL n t S Y ht hne
                          apply Finset.mem_union_left
                          have : t < Y.card := by exact_mod_cast h3
                          simp [C, this, h1]
                        · push Not at hall
                          obtain ⟨X, hXL, hX⟩ := hall
                          obtain ⟨h1, h3⟩ := hKL n t S X ht hX
                          apply Finset.mem_union_right
                          rw [Finset.mem_biUnion]
                          have : t < X.card := by exact_mod_cast h3
                          exact ⟨X, hXL, by simp [C, this, h1]⟩
                      have hcardA : A.card ≤ (C Y).card + ∑ X ∈ L, (C X).card :=
                        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                          (Nat.add_le_add_left Finset.card_biUnion_le _))
                      have hsum2 : (∑ X ∈ L, (C X).card) * 2^(t+1) ≤ L.card * 2^n := by
                        rw [Finset.sum_mul]
                        calc ∑ X ∈ L, (C X).card * 2^(t+1) ≤ ∑ X ∈ L, 2^n := Finset.sum_le_sum (fun X _ => hC X)
                          _ = L.card * 2^n := by simp
                      have hfin : 2^n * 2^(t+1) ≤ 2^n * (2 * (1 + L.card)) := by
                        have h0 := hhalf n
                        rw [← hA] at h0
                        have h4 : A.card * 2^(t+1) ≤ (1 + L.card) * 2^n := by
                          have := Nat.mul_le_mul_right (2^(t+1)) hcardA
                          rw [add_mul] at this
                          have := hC Y
                          nlinarith
                        calc 2^n * 2^(t+1) ≤ (2 * A.card) * 2^(t+1) := Nat.mul_le_mul_right _ h0
                          _ = 2 * (A.card * 2^(t+1)) := by ring
                          _ ≤ 2 * ((1 + L.card) * 2^n) := Nat.mul_le_mul_left _ h4
                          _ = 2^n * (2 * (1 + L.card)) := by ring
                      have hfin2 := Nat.le_of_mul_le_mul_left hfin (by positivity)
                      have hLq : L.card ≤ queries (g n) p := by
                        simp only [hL, queries]
                        exact (List.toFinset_card_le _).trans (by simp)
                      rw [pow_succ] at hfin2
                      omega
                    have hD : ∀ n, ∃ D : PMF (Finset (Fin n) → ℝ), (∀ f ∈ D.support, ∃ t S, f = F n t S) ∧
                        (∀ t S, t ≤ n → F n t S ∈ D.support) ∧ 1 - 1/(2:ℝ)^n ≤ (D (g n)).toReal := by
                      intro n
                      have hq : ((1/2 : NNReal))^n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
                      refine ⟨(PMF.bernoulli _ hq).bind (fun b => cond b
                        (PMF.map (fun i : Finset (Fin n) × Fin (n+1) => F n i.2.val i.1) (PMF.uniformOfFintype _))
                        (PMF.pure (g n))), ?_, ?_, ?_⟩
                      · intro f hf
                        rw [PMF.mem_support_bind_iff] at hf
                        obtain ⟨b, _, hb⟩ := hf
                        cases b with
                        | true =>
                          simp only [cond_true, PMF.mem_support_map_iff] at hb
                          obtain ⟨i, _, rfl⟩ := hb
                          exact ⟨_, _, rfl⟩
                        | false =>
                          simp only [cond_false, PMF.mem_support_pure_iff] at hb
                          exact ⟨0, ∅, by rw [hb, hbase]⟩
                      · intro t S ht
                        rw [PMF.mem_support_bind_iff]
                        refine ⟨true, ?_, ?_⟩
                        · rw [PMF.mem_support_bernoulli_iff]; simp
                        · simp only [cond_true, PMF.mem_support_map_iff]
                          exact ⟨(S, ⟨t, by omega⟩), PMF.mem_support_uniformOfFintype _, rfl⟩
                      · have h1 : (PMF.bernoulli _ hq) false * (PMF.pure (g n)) (g n) ≤
                            ((PMF.bernoulli _ hq).bind (fun b => cond b
                              (PMF.map (fun i : Finset (Fin n) × Fin (n+1) => F n i.2.val i.1) (PMF.uniformOfFintype _))
                              (PMF.pure (g n)))) (g n) := by
                          rw [PMF.bind_apply]
                          exact ENNReal.le_tsum (f := fun b => (PMF.bernoulli _ hq) b * (cond b
                              (PMF.map (fun i : Finset (Fin n) × Fin (n+1) => F n i.2.val i.1) (PMF.uniformOfFintype _))
                              (PMF.pure (g n))) (g n)) false
                        rw [PMF.pure_apply_self, mul_one, PMF.bernoulli_apply] at h1
                        have h2 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
                        refine le_trans (le_of_eq ?_) h2
                        simp only [cond_false]
                        rw [ENNReal.coe_toReal, NNReal.coe_sub hq]; simp
                    choose Dn hDs hDin hDg using hD
                    -- the bound on (2:ℝ)^t - 1 used in both parts
                    have hpow : ∀ (t : ℕ) (y : ℝ), 1 ≤ t → y ≤ (t:ℝ) - 1 → Real.rpow 2 y ≤ (2:ℝ)^t - 1 := by
                      intro t y ht hy
                      have h1 : Real.rpow 2 y ≤ Real.rpow 2 ((t:ℝ) - 1) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
                      have h2 : Real.rpow 2 ((t:ℝ) - 1) = (2:ℝ)^t / 2 := by
                        change (2:ℝ) ^ ((t:ℝ) - 1) = _
                        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
                      have h3 : (2:ℝ) ≤ (2:ℝ)^t := by
                        calc (2:ℝ) = 2^1 := by norm_num
                          _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht
                      linarith
                    refine ⟨?_, ?_⟩
                    · intro ε hε
                      refine ⟨min ε 1, 1/4, lt_min hε one_pos, by norm_num, ?_⟩
                      have hc : 0 < min ε 1 := lt_min hε one_pos
                      have hev : ∀ᶠ n : ℕ in atTop, (9:ℝ) ≤ (n:ℝ)^(min ε 1) ∧ 3 ≤ n :=
                        (((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 9).and
                          (eventually_ge_atTop 3)
                      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
                      refine ⟨N, fun n hn => ⟨Dn n, ?_, ?_⟩⟩
                      · intro f hf; obtain ⟨t, S, rfl⟩ := hDs n f hf; exact ⟨_, hXOS n t S⟩
                      · intro A hA δ hδ0 hδ1
                        obtain ⟨hy9, hn3⟩ := hN n hn
                        set c := min ε 1 with hcdef
                        set y : ℝ := (n:ℝ)^c with hydef
                        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
                        have hnpos : (0:ℝ) < n := by linarith
                        have hyn : y ≤ n := by
                          have := Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right ε 1)
                          simpa [Real.rpow_one] using this
                        have hye : y ≤ (n:ℝ)^ε := Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left ε 1)
                        set t : ℕ := ⌊y/4⌋₊ + 2 with htdef
                        have ht1 : 1 ≤ t := by omega
                        have htle : (t:ℝ) ≤ y/4 + 2 := by
                          rw [htdef]; push_cast; linarith [Nat.floor_le (show 0 ≤ y/4 by linarith)]
                        have htge : y/4 + 1 ≤ (t:ℝ) := by
                          rw [htdef]; push_cast; linarith [Nat.lt_floor_add_one (y/4)]
                        have htn : t ≤ n := by
                          have : (t:ℝ) ≤ n := by linarith
                          exact_mod_cast this
                        set α : ℝ := Real.rpow n (1 - ε) with hαdef
                        have hαpos : 0 < α := Real.rpow_pos_of_pos hnpos _
                        have hmul : (n:ℝ)^ε * α = n := by
                          rw [hαdef]; change (n:ℝ)^ε * (n:ℝ)^(1-ε) = n
                          rw [← Real.rpow_add hnpos]; simp
                        have h2 : 2 * (t:ℝ) * α < n := by
                          have : 2 * (t:ℝ) < (n:ℝ)^ε := by linarith
                          nlinarith
                        have hQ : ∀ p ∈ A.support, Real.rpow 2 (1/4 * Real.rpow n c) ≤ (queries (g n) p : ℝ) := by
                          intro p hp
                          have hcov := hcover n t α ht1 hαpos h2 p (fun S => hA _ (hDin n t S htn) p hp)
                          have hcov' : (2:ℝ)^t ≤ (queries (g n) p : ℝ) + 1 := by exact_mod_cast hcov
                          have := hpow t (1/4 * Real.rpow n c) ht1 (by change 1/4 * y ≤ _; linarith)
                          linarith
                        apply hfin (Dn n) (g n) _ A _ _ hQ δ hδ0 hδ1
                        · exact Real.one_le_rpow (by norm_num) (by change 0 ≤ 1/4 * y; linarith)
                        · refine le_trans ?_ (hDg n)
                          have hT : Real.rpow 2 (1/4 * Real.rpow n c) ≤ (2:ℝ)^n := by
                            have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
                              (show 1/4 * y ≤ (n:ℝ) by linarith)
                            simpa [Real.rpow_natCast] using this
                          have hT1 : (1:ℝ) ≤ Real.rpow 2 (1/4 * Real.rpow n c) :=
                            Real.one_le_rpow (by norm_num) (by change 0 ≤ 1/4 * y; linarith)
                          have : 1 / (2:ℝ)^n ≤ 1 / Real.rpow 2 (1/4 * Real.rpow n c) :=
                            one_div_le_one_div_of_le (by linarith) hT
                          linarith
                    · refine ⟨Dn, fun n f hf => ?_, ?_⟩
                      · obtain ⟨t, S, rfl⟩ := hDs n f hf; exact ⟨_, hXOS n t S⟩
                      intro α hα1 hαo
                      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
                      have hlogn : ∀ n : ℕ, 4 ≤ n → 2 * Real.log 2 ≤ Real.log n := by
                        intro n h4
                        have : Real.log ((2:ℝ)^2) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
                        rw [← this]
                        exact Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast h4)
                      have hev : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ α n ≤ c * ((n:ℝ) / Real.log n) := by
                        intro c hc
                        filter_upwards [hαo.def hc, eventually_ge_atTop 4] with n hn h4
                        refine ⟨h4, ?_⟩
                        have hlogpos : 0 < Real.log n := by linarith [hlogn n h4]
                        have hnpos : (0:ℝ) < n := by positivity
                        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith [hα1 n]),
                          abs_of_pos (by positivity)] at hn
                        exact hn
                      obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℕ, ∀ n, t n = ⌊(n:ℝ) / (2 * α n) / 2⌋₊ := ⟨_, fun _ => rfl⟩
                      have htlow : ∀ c : ℝ, 0 < c → ∀ n : ℕ, 4 ≤ n → α n ≤ c * ((n:ℝ) / Real.log n) →
                          Real.log n / (4 * c) - 1 ≤ (t n : ℝ) := by
                        intro c hc n h4 hn
                        have hlogpos : 0 < Real.log n := by linarith [hlogn n h4]
                        have hnpos : (0:ℝ) < n := by positivity
                        have hαpos : 0 < α n := by linarith [hα1 n]
                        have hx : Real.log n / (4 * c) ≤ (n:ℝ) / (2 * α n) / 2 := by
                          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                          have h5 := mul_le_mul_of_nonneg_left hn hlogpos.le
                          have e : Real.log n * (c * ((n:ℝ) / Real.log n)) = c * n := by
                            field_simp
                          nlinarith
                        have := Nat.lt_floor_add_one ((n:ℝ) / (2 * α n) / 2)
                        rw [htdef]; linarith
                      refine ⟨fun n => ((t n : ℝ) - 1) * Real.log 2 / Real.log n, ?_, ?_⟩
                      · rw [tendsto_atTop]
                        intro B
                        have hc : 0 < Real.log 2 / (8 * (|B| + 1)) := by positivity
                        filter_upwards [hev _ hc] with n hn
                        obtain ⟨h4, hn⟩ := hn
                        have ht := htlow _ hc n h4 hn
                        have hlog4 := hlogn n h4
                        have hlogpos : 0 < Real.log n := by linarith
                        show B ≤ ((t n : ℝ) - 1) * Real.log 2 / Real.log n
                        rw [le_div_iff₀ hlogpos]
                        have e : Real.log n / (4 * (Real.log 2 / (8 * (|B| + 1)))) * Real.log 2
                            = 2 * (|B|+1) * Real.log n := by
                          field_simp; ring
                        have h6 := mul_le_mul_of_nonneg_right ht hl2.le
                        rw [sub_mul, e] at h6
                        nlinarith [abs_nonneg B, le_abs_self B]
                      · obtain ⟨N, hN⟩ := eventually_atTop.1 (hev (1/8) (by norm_num))
                        refine ⟨N, fun n hn A hA δ hδ0 hδ1 => ?_⟩
                        obtain ⟨h4, hαn⟩ := hN n hn
                        have ht := htlow (1/8) (by norm_num) n h4 hαn
                        have hlog4 := hlogn n h4
                        have hlogpos : 0 < Real.log n := by linarith
                        have hl2' := Real.log_two_gt_d9
                        have ht1 : 1 ≤ t n := by
                          have : (0:ℝ) < t n := by
                            have : Real.log n / (4 * (1/8)) = 2 * Real.log n := by ring
                            linarith
                          have : 0 < t n := by exact_mod_cast this
                          omega
                        have hαpos : 0 < α n := by linarith [hα1 n]
                        have hnpos : (0:ℝ) < n := by positivity
                        have htx : (t n : ℝ) ≤ (n:ℝ) / (2 * α n) / 2 := by
                          rw [htdef]; exact Nat.floor_le (by positivity)
                        have hmx : (n:ℝ) / (2 * α n) / 2 * α n = n / 4 := by field_simp; ring
                        have h2 : 2 * (t n : ℝ) * α n < n := by
                          have := mul_le_mul_of_nonneg_right htx hαpos.le
                          rw [hmx] at this
                          linarith
                        have htn : t n ≤ n := by
                          have h7 : (t n : ℝ) * 1 ≤ (t n : ℝ) * α n :=
                            mul_le_mul_of_nonneg_left (hα1 n) (by positivity)
                          have : (t n : ℝ) ≤ n := by linarith
                          exact_mod_cast this
                        have hT : Real.rpow n (((t n : ℝ) - 1) * Real.log 2 / Real.log n)
                            = Real.rpow 2 ((t n:ℝ) - 1) := by
                          change (n:ℝ) ^ (((t n : ℝ) - 1) * Real.log 2 / Real.log n) = (2:ℝ) ^ ((t n:ℝ) - 1)
                          rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos (by norm_num)]
                          congr 1
                          field_simp
                        have ht1r : (1:ℝ) ≤ t n := by exact_mod_cast ht1
                        have hQ : ∀ p ∈ A.support,
                            Real.rpow n (((t n : ℝ) - 1) * Real.log 2 / Real.log n) ≤ (queries (g n) p : ℝ) := by
                          intro p hp
                          have hcov := hcover n (t n) (α n) ht1 hαpos h2 p (fun S => hA _ (hDin n (t n) S htn) p hp)
                          have hcov' : (2:ℝ)^(t n) ≤ (queries (g n) p : ℝ) + 1 := by exact_mod_cast hcov
                          have := hpow (t n) ((t n : ℝ) - 1) ht1 le_rfl
                          rw [hT]; linarith
                        have hT1 : 1 ≤ Real.rpow n (((t n : ℝ) - 1) * Real.log 2 / Real.log n) := by
                          rw [hT]; exact Real.one_le_rpow (by norm_num) (by linarith)
                        apply hfin (Dn n) (g n) _ A hT1 _ hQ δ hδ0 hδ1
                        refine le_trans ?_ (hDg n)
                        have hTle : Real.rpow n (((t n : ℝ) - 1) * Real.log 2 / Real.log n) ≤ (2:ℝ)^n := by
                          rw [hT]
                          have htnr : (t n : ℝ) ≤ n := by exact_mod_cast htn
                          have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
                            (show (t n:ℝ) - 1 ≤ n by linarith)
                          simpa [Real.rpow_natCast] using this
                        have : 1 / (2:ℝ)^n ≤ 1 / Real.rpow n (((t n : ℝ) - 1) * Real.log 2 / Real.log n) :=
                          one_div_le_one_div_of_le (by linarith) hTle
                        linarith
