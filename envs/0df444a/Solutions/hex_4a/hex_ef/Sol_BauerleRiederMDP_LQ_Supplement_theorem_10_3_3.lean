-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_10_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:10:44.240248+00:00
-- url     : https://prove2.me/submissions/91f86379-216c-4fc2-b9f3-ab272e9b7193

import Mathlib
import Definitions.hex_4c.hex_d7.Def_BauerleRiederMDP_LQ_Supplement_secretaryH
import Definitions.hex_e8.hex_50.Def_BauerleRiederMDP_LQ_Supplement_secretaryKstar
import Definitions.hex_1b.hex_90.Def_BauerleRiederMDP_LQ_Supplement_IsRelRankStoppingTime
import Definitions.hex_78.hex_cb.Def_BauerleRiederMDP_LQ_Supplement_secretarySuccessProb
import Definitions.hex_bd.hex_77.Def_BauerleRiederMDP_LQ_Supplement_secretaryRule

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 10.3.3 (secretary problem)** (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 10.3.3, p.323, PDF 331, problem of §10.3.3, pp.319–322,
PDF 327–330). The optimal stopping time for the secretary problem is as follows: make interviews
with the first `k*` candidates and reject them all (`k*` given by (10.5)); afterwards take the first
candidate who is better than her predecessors. The probability for choosing the best candidate is
then `(k*/N) h(k*)`.

**Formalization Note.** `N > 2`, the case in which (10.5) defines `k*` (p.322). The candidates
arrive in uniformly random order; optimality is among all stopping rules based on relative ranks
(`IsRelRankStoppingTime`), and the threshold rule is itself one. The probability is
`secretarySuccessProb`, the uniform-permutation probability that the accepted candidate is the best;
it is not defined through the recursion of p.321. -/
theorem solution (N : ℕ) (hN : 2 < N) :
    IsRelRankStoppingTime N (secretaryRule N (secretaryKstar N) (by omega)) ∧
    (∀ τ : Equiv.Perm (Fin N) → Fin N, IsRelRankStoppingTime N τ →
      secretarySuccessProb N τ ≤
        secretarySuccessProb N (secretaryRule N (secretaryKstar N) (by omega))) ∧
    secretarySuccessProb N (secretaryRule N (secretaryKstar N) (by omega)) =
      (secretaryKstar N : ℝ) / N * secretaryH N (secretaryKstar N) := by
        classical
        obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
        have hc : ∀ a b : Fin (n+1), ∃ c : Equiv.Perm (Fin (n+1)), c a = b ∧
            ∀ u v, u ≠ a → v ≠ a → u < v → c u < c v := by
          intro a b
          refine ⟨(Fin.cycleRange a).trans (Fin.cycleRange b).symm, ?_, ?_⟩
          · simp [Fin.cycleRange_self]
          · intro u v hu hv huv
            obtain ⟨w1, rfl⟩ := Fin.exists_succAbove_eq hu
            obtain ⟨w2, rfl⟩ := Fin.exists_succAbove_eq hv
            simp only [Equiv.trans_apply, Fin.cycleRange_succAbove, Fin.cycleRange_symm_succ]
            exact Fin.succAbove_lt_succAbove_iff.2 (Fin.succAbove_lt_succAbove_iff.1 huv)
        -- pattern equivalence
        let Eqm : ℕ → Equiv.Perm (Fin (n+1)) → Equiv.Perm (Fin (n+1)) → Prop := fun m σ σ' =>
          ∀ i i' : Fin (n+1), i.val < m → i'.val < m → (σ i < σ i' ↔ σ' i < σ' i')
        have hEqm_mono : ∀ m m' σ σ', m ≤ m' → Eqm m' σ σ' → Eqm m σ σ' := by
          intro m m' σ σ' hm h i i' hi hi'
          exact h i i' (by omega) (by omega)
        have hV : ∀ (m : ℕ) (q : Fin (n+1)), m ≤ q.val → ∀ s : Finset (Equiv.Perm (Fin (n+1))),
            (∀ σ σ', Eqm m σ σ' → (σ ∈ s ↔ σ' ∈ s)) → ∀ a,
            (n+1) * (s.filter (fun σ => σ q = a)).card = s.card := by
          intro m q hmq s hs
          have hle : ∀ a b, (s.filter (fun σ => σ q = a)).card ≤ (s.filter (fun σ => σ q = b)).card := by
            intro a b
            obtain ⟨c, hca, hcm⟩ := hc a b
            apply Finset.card_le_card_of_injOn (fun σ => c * σ)
            · intro σ hσ
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ ⊢
              obtain ⟨hσs, hσq⟩ := hσ
              refine ⟨(hs σ (c * σ) ?_).1 hσs, by simp [hσq, hca]⟩
              intro i i' hi hi'
              have hia : σ i ≠ a := by
                intro h; rw [← hσq] at h; have := σ.injective h; subst this; omega
              have hia' : σ i' ≠ a := by
                intro h; rw [← hσq] at h; have := σ.injective h; subst this; omega
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              constructor
              · exact hcm _ _ hia hia'
              · intro h
                by_contra hn
                rcases lt_or_eq_of_le (not_lt.1 hn) with h2 | h2
                · exact lt_asymm h (hcm _ _ hia' hia h2)
                · rw [h2] at h; exact lt_irrefl _ h
            · intro σ _ σ' _ h
              exact mul_left_cancel h
          intro a
          have hall : ∀ b, (s.filter (fun σ => σ q = b)).card = (s.filter (fun σ => σ q = a)).card :=
            fun b => le_antisymm (hle b a) (hle a b)
          rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => σ q) (s := s) (t := Finset.univ)
            (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
          simp [hall]
        have hG : ∀ m, m ≤ n + 1 → ∀ s : Finset (Equiv.Perm (Fin (n+1))),
            (∀ σ σ', Eqm m σ σ' → (σ ∈ s ↔ σ' ∈ s)) →
            (n+1) * (s.filter (fun σ => (σ.symm (Fin.last n)).val < m)).card = m * s.card := by
          intro m hm s hs
          have h1 := Finset.card_filter_add_card_filter_not (s := s)
            (fun σ : Equiv.Perm (Fin (n+1)) => (σ.symm (Fin.last n)).val < m)
          have h2 : (s.filter (fun σ => ¬ (σ.symm (Fin.last n)).val < m)).card =
              ∑ q ∈ Finset.univ.filter (fun q : Fin (n+1) => ¬ q.val < m),
                (s.filter (fun σ => σ q = Fin.last n)).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => σ.symm (Fin.last n))
              (s := s.filter (fun σ => ¬ (σ.symm (Fin.last n)).val < m))
              (t := Finset.univ.filter (fun q : Fin (n+1) => ¬ q.val < m))]
            · apply Finset.sum_congr rfl
              intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              apply congrArg
              ext σ
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨h, _⟩, h2⟩
                exact ⟨h, by rw [← h2]; simp⟩
              · rintro ⟨h, h2⟩
                have : σ.symm (Fin.last n) = q := by rw [← h2]; simp
                exact ⟨⟨h, by rw [this]; exact hq⟩, this⟩
            · intro σ hσ
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hσ ⊢
              exact hσ.2
          have h3 : (n+1) * ∑ q ∈ Finset.univ.filter (fun q : Fin (n+1) => ¬ q.val < m),
                (s.filter (fun σ => σ q = Fin.last n)).card =
              (Finset.univ.filter (fun q : Fin (n+1) => ¬ q.val < m)).card * s.card := by
            rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rw [hV m q (by omega) s hs, one_mul]
          have h4 : (Finset.univ.filter (fun q : Fin (n+1) => ¬ q.val < m)).card = n + 1 - m := by
            have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+1))))
              (fun q : Fin (n+1) => q.val < m)
            have e2 : (Finset.univ.filter (fun q : Fin (n+1) => q.val < m)).card = m := by
              rw [Fin.card_filter_val_lt]; omega
            rw [Finset.card_univ, Fintype.card_fin] at e1
            omega
          rw [h2] at h1
          rw [h4] at h3
          zify [hm] at h1 h3 ⊢
          linear_combination (↑n + 1 : ℤ) * h1 - h3
        have hF2 : ∀ j : Fin (n+1), ∀ s : Finset (Equiv.Perm (Fin (n+1))),
            (∀ σ σ', Eqm (j.val+1) σ σ' → (σ ∈ s ↔ σ' ∈ s)) →
            (n+1) * (s.filter (fun σ => σ j = Fin.last n)).card =
              (j.val+1) * (s.filter (fun σ => ∀ i, i < j → σ i < σ j)).card := by
          intro j s hs
          have := hG (j.val+1) (by omega) (s.filter (fun σ => ∀ i, i < j → σ i < σ j)) (by
            intro σ σ' h
            simp only [Finset.mem_filter]
            rw [hs σ σ' h]
            apply and_congr Iff.rfl
            apply forall_congr'; intro i
            apply forall_congr'; intro hij
            exact h i j (by have := Fin.lt_def.1 hij; omega) (by omega))
          have heq : ((s.filter (fun σ => ∀ i, i < j → σ i < σ j)).filter
              (fun σ => (σ.symm (Fin.last n)).val < j.val + 1)) = s.filter (fun σ => σ j = Fin.last n) := by
            ext σ
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨hσ, hrec⟩, hlt⟩
              refine ⟨hσ, ?_⟩
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
              · have := hrec _ (Fin.lt_def.2 h)
                simp only [Equiv.apply_symm_apply] at this
                exact absurd (Fin.le_last (σ j)) (not_le.2 this)
              · have : σ.symm (Fin.last n) = j := Fin.ext h
                rw [← this]; simp
            · rintro ⟨hσ, hj⟩
              refine ⟨⟨hσ, ?_⟩, ?_⟩
              · intro i hi
                rw [hj]
                refine lt_of_le_of_ne (Fin.le_last _) ?_
                intro h; rw [← hj] at h; exact absurd (σ.injective h) (ne_of_lt hi)
              · have : σ.symm (Fin.last n) = j := by rw [← hj]; simp
                rw [this]; omega
          rw [heq] at this
          exact this
        have hF1 : ∀ j : Fin (n+1), ∀ s : Finset (Equiv.Perm (Fin (n+1))),
            (∀ σ σ', Eqm j.val σ σ' → (σ ∈ s ↔ σ' ∈ s)) →
            (j.val+1) * (s.filter (fun σ => ∀ i, i < j → σ i < σ j)).card = s.card := by
          intro j s hs
          have e1 := hF2 j s (fun σ σ' h => hs σ σ' (hEqm_mono _ _ σ σ' (by omega) h))
          have e2 := hV j.val j le_rfl s hs (Fin.last n)
          omega
        -- facts about h and k*
        have hnonneg : ∀ m, 0 ≤ secretaryH (n+1) m := by
          intro m; unfold secretaryH
          exact Finset.sum_nonneg (fun j _ => by positivity)
        have hanti : ∀ a b, a ≤ b → secretaryH (n+1) b ≤ secretaryH (n+1) a := by
          intro a b hab; unfold secretaryH
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
          · intro j _ _; positivity
        have hstep : ∀ m, m < n + 1 → secretaryH (n+1) m = 1 / m + secretaryH (n+1) (m+1) := by
          intro m hm; unfold secretaryH
          rw [Finset.sum_eq_sum_Ico_succ_bot hm]
        have hlast : secretaryH (n+1) (n+1) = 0 := by
          unfold secretaryH; simp
        have hk : 1 ≤ secretaryKstar (n+1) ∧ secretaryKstar (n+1) ≤ n + 1 - 2 ∧
            1 < secretaryH (n+1) (secretaryKstar (n+1)) ∧
            secretaryH (n+1) (secretaryKstar (n+1) + 1) ≤ 1 := by
          have hex : ∃ k0, 1 ≤ k0 ∧ secretaryH (n+1) (k0 + 1) ≤ 1 := by
            refine ⟨n - 1, by omega, ?_⟩
            have e : n - 1 + 1 = n := by omega
            rw [e, hstep n (by omega), hlast]
            have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
            rw [add_zero, div_le_one (by linarith)]; exact this
          suffices hmem : secretaryKstar (n+1) ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n + 1 - 2 ∧
              1 < secretaryH (n+1) k ∧ secretaryH (n+1) (k + 1) ≤ 1} from hmem
          unfold secretaryKstar
          apply Nat.sInf_mem
          refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_, (Nat.find_spec hex).2⟩
          · have := Nat.find_min' hex (m := n - 1) ⟨by omega, by
              have e : n - 1 + 1 = n := by omega
              rw [e, hstep n (by omega), hlast]
              have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
              rw [add_zero, div_le_one (by linarith)]; exact this⟩
            omega
          · by_cases h1 : Nat.find hex = 1
            · rw [h1, hstep 1 (by omega), hstep 2 (by omega)]
              have := hnonneg 3
              norm_num; linarith
            · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by have := (Nat.find_spec hex).1; omega)
              have e : Nat.find hex - 1 + 1 = Nat.find hex := by have := (Nat.find_spec hex).1; omega
              rw [e] at hmin
              push Not at hmin
              exact hmin (by have := (Nat.find_spec hex).1; omega)
        obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
        -- LP bound
        have hLP : ∀ (T : ℝ) (X : ℕ → ℝ), (∀ i, 0 ≤ X i) →
            (∀ j, j < n + 1 → (j + 1 : ℝ) * X j + ∑ i ∈ Finset.range j, X i ≤ T) →
            ∑ i ∈ Finset.range (n+1), ((i:ℝ) + 1) * X i ≤
              (secretaryKstar (n+1) : ℝ) * secretaryH (n+1) (secretaryKstar (n+1)) * T := by
          intro T X hX hcon
          set k := secretaryKstar (n+1) with hkdef
          have key : ∀ d, d ≤ n + 1 → ∑ l ∈ Finset.Ico (n+1-d) (n+1), ((l:ℝ) + 1) * X l ≤
              ((max (n+1-d) k : ℕ) : ℝ) * secretaryH (n+1) (max (n+1-d) k) *
                (T - ∑ i ∈ Finset.range (n+1-d), X i) := by
            intro d
            induction d with
            | zero =>
              intro _
              rw [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, max_eq_left (by omega), hlast]
              simp
            | succ d ih =>
              intro hd
              have ih := ih (by omega)
              obtain ⟨j, hj⟩ : ∃ j, j = n + 1 - (d + 1) := ⟨_, rfl⟩
              have hj1 : n + 1 - d = j + 1 := by omega
              rw [← hj]
              rw [hj1] at ih
              have hjlt : j < n + 1 := by omega
              rw [Finset.sum_eq_sum_Ico_succ_bot hjlt, Finset.sum_range_succ] at *
              have hc := hcon j hjlt
              have hXj := hX j
              rcases lt_or_ge j k with hjk | hjk
              · rw [max_eq_right (by omega : j + 1 ≤ k)] at ih
                rw [max_eq_right (by omega : j ≤ k)]
                have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
                have : ((j:ℝ) + 1) ≤ (k:ℝ) * secretaryH (n+1) k := by
                  have : ((j:ℝ) + 1) ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
                  nlinarith
                nlinarith [mul_le_mul_of_nonneg_right this hXj]
              · rw [max_eq_left (by omega : k ≤ j + 1)] at ih
                rw [max_eq_left hjk]
                have hj0 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
                have hs := hstep j hjlt
                have hh' : secretaryH (n+1) (j+1) ≤ 1 := le_trans (hanti (k+1) (j+1) (by omega)) hk4
                have e1 : (j:ℝ) * secretaryH (n+1) j = 1 + j * secretaryH (n+1) (j+1) := by
                  rw [hs, mul_add, mul_one_div_cancel (by linarith)]
                push_cast at ih ⊢
                rw [e1]
                set R := T - ∑ i ∈ Finset.range j, X i
                set h' := secretaryH (n+1) (j+1)
                have hR : ((j:ℝ) + 1) * X j ≤ R := by simp only [R]; linarith
                nlinarith [mul_nonneg (sub_nonneg.2 hh') (sub_nonneg.2 hR)]
          have := key (n+1) le_rfl
          rw [Nat.sub_self, ← Finset.range_eq_Ico, Finset.range_zero, Finset.sum_empty, sub_zero,
            max_eq_right (Nat.zero_le _)] at this
          exact this
        have hpos : 0 < n + 1 := by omega
        have hchar : ∀ σ j, secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ = j ↔
            (secretaryKstar (n+1) ≤ j.val ∧ ((∀ i, i < j → σ i < σ j) ∨ j.val = n) ∧
              ∀ l : Fin (n+1), secretaryKstar (n+1) ≤ l.val → l < j → ¬ ∀ i, i < l → σ i < σ l) := by
          intro σ j
          unfold secretaryRule
          dsimp only
          split_ifs with hS
          · have hm := Finset.min'_mem _ hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            constructor
            · rintro rfl
              refine ⟨hm.1, Or.inl hm.2, ?_⟩
              intro l hkl hlj hrec
              exact absurd hlj (not_lt.2 (Finset.min'_le _ l (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hkl, hrec⟩)))
            · rintro ⟨hkj, hrj, hmin⟩
              apply le_antisymm
              · rcases hrj with hr | hr
                · exact Finset.min'_le _ j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hkj, hr⟩)
                · exact Fin.le_iff_val_le_val.2 (by have := (Finset.min' _ hS).isLt; omega)
              · by_contra hlt
                exact hmin _ hm.1 (not_le.1 hlt) hm.2
          · constructor
            · rintro rfl
              refine ⟨by simp only; omega, Or.inr (by simp), ?_⟩
              intro l hkl _ hrec; exact hS ⟨l, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hkl, hrec⟩⟩
            · rintro ⟨hkj, hrj, hmin⟩
              rcases hrj with hr | hr
              · exact absurd ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hkj, hr⟩⟩ hS
              · exact Fin.ext (by simp [hr])
        have hrec_inv : ∀ (m : ℕ) σ σ' (l : Fin (n+1)), l.val < m → Eqm m σ σ' →
            ((∀ i, i < l → σ i < σ l) ↔ (∀ i, i < l → σ' i < σ' l)) := by
          intro m σ σ' l hl h
          apply forall_congr'; intro i
          apply forall_congr'; intro hil
          exact h i l (by have := Fin.lt_def.1 hil; omega) hl
        have part1 : IsRelRankStoppingTime (n+1) (secretaryRule (n+1) (secretaryKstar (n+1)) hpos) := by
          intro σ σ' j h
          have hE : Eqm (j.val+1) σ σ' := fun i i' hi hi' =>
            h i i' (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
          rw [hchar, hchar]
          apply and_congr Iff.rfl
          apply and_congr (or_congr (hrec_inv _ σ σ' j (by omega) hE) Iff.rfl)
          apply forall_congr'; intro l
          apply forall_congr'; intro _
          apply forall_congr'; intro hlj
          exact not_congr (hrec_inv _ σ σ' l (by have := Fin.lt_def.1 hlj; omega) hE)
        have hEqm_symm : ∀ m σ σ', Eqm m σ σ' → Eqm m σ' σ := fun m σ σ' h i i' hi hi' => (h i i' hi hi').symm
        have hT : (Finset.univ : Finset (Equiv.Perm (Fin (n+1)))).card = (n+1).factorial := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        let D : ℕ → Finset (Equiv.Perm (Fin (n+1))) := fun j => Finset.univ.filter (fun σ =>
          ∀ l : Fin (n+1), secretaryKstar (n+1) ≤ l.val → l.val < j → ¬ ∀ i, i < l → σ i < σ l)
        have hD_inv : ∀ j σ σ', Eqm j σ σ' → (σ ∈ D j ↔ σ' ∈ D j) := by
          intro j σ σ' h
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          apply forall_congr'; intro l
          apply forall_congr'; intro _
          apply forall_congr'; intro hl
          exact not_congr (hrec_inv j σ σ' l hl h)
        have hD : ∀ j, secretaryKstar (n+1) ≤ j → j ≤ n + 1 →
            j * (D j).card = secretaryKstar (n+1) * (n+1).factorial := by
          intro j hkj
          induction j, hkj using Nat.le_induction with
          | base =>
            intro _
            have : D (secretaryKstar (n+1)) = Finset.univ := by
              apply Finset.filter_true_of_mem
              intro σ _ l h1 h2; omega
            rw [this, hT]
          | succ j hkj ih =>
            intro hj
            have ih := ih (by omega)
            let p : Fin (n+1) := ⟨j, by omega⟩
            have e1 := Finset.card_filter_add_card_filter_not (s := D j)
              (fun σ : Equiv.Perm (Fin (n+1)) => ∀ i, i < p → σ i < σ p)
            have e2 := hF1 p (D j) (hD_inv j)
            have e3 : (D j).filter (fun σ => ¬ ∀ i, i < p → σ i < σ p) = D (j+1) := by
              ext σ
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩ l hkl hl
                rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
                · exact h1 l hkl h
                · have : l = p := Fin.ext h
                  rw [this]; exact h2
              · intro h
                exact ⟨fun l hkl hl => h l hkl (by omega), h p hkj (by simp [p])⟩
            rw [e3] at e1
            have e2' : (j + 1) * ((D j).filter (fun σ => ∀ i, i < p → σ i < σ p)).card = (D j).card := e2
            zify at e1 e2' ih ⊢
            linear_combination (↑j + 1 : ℤ) * e1 - e2' + ih
        have hsucc_rule : ∀ i (hi : i < n + 1),
            (Finset.univ.filter (fun σ => (σ (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ)).val + 1
                = n + 1 ∧ (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ).val = i)) =
            Finset.univ.filter (fun σ => secretaryKstar (n+1) ≤ i ∧ σ ⟨i, hi⟩ = Fin.last n ∧ σ ∈ D i) := by
          intro i hi
          ext σ
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            have h3 : secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ = ⟨i, hi⟩ := Fin.ext h2
            rw [h3] at h1
            obtain ⟨hk, _, hmin⟩ := (hchar σ _).1 h3
            exact ⟨hk, Fin.ext (by simp only [Fin.val_last]; omega),
              fun l hkl hl => hmin l hkl (Fin.lt_def.2 hl)⟩
          · rintro ⟨hk, h1, h2⟩
            have hr : ∀ i', i' < (⟨i, hi⟩ : Fin (n+1)) → σ i' < σ ⟨i, hi⟩ := by
              intro i' hi'; rw [h1]; refine lt_of_le_of_ne (Fin.le_last _) ?_
              intro h; rw [← h1] at h; exact absurd (σ.injective h) (ne_of_lt hi')
            have h3 : secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ = ⟨i, hi⟩ :=
              (hchar σ _).2 ⟨hk, Or.inl hr, fun l hkl hl => h2 l hkl (Fin.lt_def.1 hl)⟩
            rw [h3, h1]; simp
        have hcount_rule : ∀ i (hi : i < n + 1),
            ((Finset.univ.filter (fun σ => (σ (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ)).val + 1
                = n + 1 ∧ (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ).val = i)).card : ℝ) =
            if secretaryKstar (n+1) ≤ i then
              (secretaryKstar (n+1) : ℝ) * (n+1).factorial / (((n:ℝ)+1) * i) else 0 := by
          intro i hi
          rw [hsucc_rule i hi]
          split_ifs with hki
          · have e1 : Finset.univ.filter (fun σ => secretaryKstar (n+1) ≤ i ∧ σ ⟨i, hi⟩ = Fin.last n ∧ σ ∈ D i)
                = (D i).filter (fun σ => σ ⟨i, hi⟩ = Fin.last n) := by
              ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [e1]
            have e2 := hV i ⟨i, hi⟩ le_rfl (D i) (hD_inv i) (Fin.last n)
            have e3 := hD i hki (by omega)
            have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
            rw [eq_div_iff (by positivity)]
            have e2r : ((n:ℝ)+1) * (((D i).filter (fun σ => σ ⟨i, hi⟩ = Fin.last n)).card : ℝ)
                = (D i).card := by exact_mod_cast e2
            have e3r : (i:ℝ) * (D i).card = secretaryKstar (n+1) * (n+1).factorial := by exact_mod_cast e3
            linear_combination (i:ℝ) * e2r + e3r
          · rw [Finset.card_eq_zero.2]
            · simp
            · apply Finset.filter_false_of_mem
              intro σ _ h; exact hki h.1
        have hprob_rule : secretarySuccessProb (n+1) (secretaryRule (n+1) (secretaryKstar (n+1)) hpos) =
            (secretaryKstar (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) * secretaryH (n+1) (secretaryKstar (n+1)) := by
          unfold secretarySuccessProb
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun σ => (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ).val)
            (t := Finset.range (n+1)) (s := Finset.univ.filter _)
            (fun σ _ => Finset.mem_coe.2 (Finset.mem_range.2
              (secretaryRule (n+1) (secretaryKstar (n+1)) hpos σ).isLt))]
          rw [Nat.cast_sum]
          rw [Finset.sum_congr rfl (g := fun i => if secretaryKstar (n+1) ≤ i then
              (secretaryKstar (n+1) : ℝ) * (n+1).factorial / (((n:ℝ)+1) * i) else 0) (fun i hi => by rw [Finset.filter_filter]; exact hcount_rule i (Finset.mem_range.1 hi))]
          rw [← Finset.sum_range_add_sum_Ico _ (show secretaryKstar (n+1) ≤ n + 1 by omega)]
          rw [Finset.sum_eq_zero (fun i hi => by
            rw [if_neg]; simp only [Finset.mem_range] at hi; omega), zero_add]
          rw [Finset.sum_congr rfl (fun i hi => by
            rw [if_pos]; simp only [Finset.mem_Ico] at hi; omega)]
          unfold secretaryH
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          have hT0 : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
          push_cast
          field_simp
        have part2 : ∀ τ : Equiv.Perm (Fin (n+1)) → Fin (n+1), IsRelRankStoppingTime (n+1) τ →
            secretarySuccessProb (n+1) τ ≤
              (secretaryKstar (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) * secretaryH (n+1) (secretaryKstar (n+1)) := by
          intro τ hτ
          have hτinv : ∀ (p : Fin (n+1)) σ σ', Eqm (p.val+1) σ σ' → (τ σ = p ↔ τ σ' = p) := by
            intro p σ σ' h
            exact hτ σ σ' p (fun i i' hi hi' => h i i' (by have := Fin.le_def.1 hi; omega)
              (by have := Fin.le_def.1 hi'; omega))
          let X : ℕ → ℝ := fun i => ((Finset.univ.filter (fun σ => (τ σ).val = i ∧
            ∀ i', i' < τ σ → σ i' < σ (τ σ))).card : ℝ)
          have hX0 : ∀ i, 0 ≤ X i := fun i => Nat.cast_nonneg _
          have hsucc : ∀ i (hi : i < n+1), ((n:ℝ)+1) * ((Finset.univ.filter (fun σ =>
              (σ (τ σ)).val + 1 = n + 1 ∧ (τ σ).val = i)).card : ℝ) = ((i:ℝ)+1) * X i := by
            intro i hi
            let p : Fin (n+1) := ⟨i, hi⟩
            have e := hF2 p (Finset.univ.filter (fun σ => τ σ = p)) (by
              intro σ σ' h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hτinv p σ σ' h)
            have e1 : (Finset.univ.filter (fun σ => τ σ = p)).filter (fun σ => σ p = Fin.last n) =
                Finset.univ.filter (fun σ => (σ (τ σ)).val + 1 = n + 1 ∧ (τ σ).val = i) := by
              ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; rw [h1, h2]; simp [p]
              · rintro ⟨h1, h2⟩
                have h3 : τ σ = p := Fin.ext h2
                rw [h3] at h1
                exact ⟨h3, Fin.ext (by simp only [Fin.val_last]; omega)⟩
            have e2 : (Finset.univ.filter (fun σ => τ σ = p)).filter (fun σ => ∀ i', i' < p → σ i' < σ p) =
                Finset.univ.filter (fun σ => (τ σ).val = i ∧ ∀ i', i' < τ σ → σ i' < σ (τ σ)) := by
              ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨rfl, h2⟩
              · rintro ⟨h1, h2⟩
                have h3 : τ σ = p := Fin.ext h1
                rw [h3] at h2; exact ⟨h3, h2⟩
            rw [e1, e2] at e
            simp only [X]; exact_mod_cast e
          have hcon : ∀ j, j < n + 1 → ((j:ℝ) + 1) * X j + ∑ i ∈ Finset.range j, X i ≤
              ((n+1).factorial : ℝ) := by
            intro j hj
            let p : Fin (n+1) := ⟨j, hj⟩
            let A := Finset.univ.filter (fun σ => p ≤ τ σ)
            have hlt_inv : ∀ σ σ', Eqm j σ σ' → τ σ < p → τ σ' = τ σ := by
              intro σ σ' h hlt
              have hl : (τ σ).val < j := Fin.lt_def.1 hlt
              exact ((hτinv (τ σ) σ σ' (hEqm_mono _ _ σ σ' (by omega) h)).1 rfl)
            have hA : ∀ σ σ', Eqm j σ σ' → (σ ∈ A ↔ σ' ∈ A) := by
              intro σ σ' h
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← not_lt, ← not_lt]
              apply not_congr
              constructor
              · intro hlt; rw [hlt_inv σ σ' h hlt]; exact hlt
              · intro hlt; rw [hlt_inv σ' σ (hEqm_symm _ _ _ h) hlt]; exact hlt
            have e1 := hF1 p A hA
            have e2 : X j ≤ ((A.filter (fun σ => ∀ i', i' < p → σ i' < σ p)).card : ℝ) := by
              simp only [X]; norm_cast; apply Finset.card_le_card
              intro σ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              rintro ⟨h1, h2⟩
              have h3 : τ σ = p := Fin.ext h1
              rw [h3] at h2
              exact ⟨by rw [h3], h2⟩
            have e3 := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Equiv.Perm (Fin (n+1))))) (fun σ => p ≤ τ σ)
            rw [hT] at e3
            have e4 : ∑ i ∈ Finset.range j, X i ≤
                ((Finset.univ.filter (fun σ => ¬ p ≤ τ σ)).card : ℝ) := by
              rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => (τ σ).val) (t := Finset.range j)
                (s := Finset.univ.filter (fun σ => ¬ p ≤ τ σ))]
              · push_cast
                apply Finset.sum_le_sum
                intro i hi
                simp only [X]; norm_cast; apply Finset.card_le_card
                intro σ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
                rintro ⟨h1, h2⟩
                refine ⟨?_, h1⟩
                rw [not_le, Fin.lt_def]; simp only [p]; omega
              · intro σ hσ
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
                  Finset.coe_range, Set.mem_Iio] at hσ ⊢
                rw [not_le, Fin.lt_def] at hσ; simpa [p] using hσ
            have e1r : ((j:ℝ)+1) * ((A.filter (fun σ => ∀ i', i' < p → σ i' < σ p)).card : ℝ) =
                (A.card : ℝ) := by exact_mod_cast e1
            have e3r : (A.card : ℝ) + ((Finset.univ.filter (fun σ => ¬ p ≤ τ σ)).card : ℝ) =
                ((n+1).factorial : ℝ) := by exact_mod_cast e3
            nlinarith [mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ j + 1)]
          have hLP' := hLP ((n+1).factorial) X hX0 hcon
          unfold secretarySuccessProb
          rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => (τ σ).val) (t := Finset.range (n+1))
            (s := Finset.univ.filter _)
            (fun σ _ => Finset.mem_coe.2 (Finset.mem_range.2 (τ σ).isLt))]
          rw [Nat.cast_sum]
          rw [Finset.sum_congr rfl (g := fun i : ℕ => ((i:ℝ)+1) * X i / ((n:ℝ)+1)) (fun i hi => by
            rw [Finset.filter_filter, eq_div_iff (by positivity), mul_comm]
            exact hsucc i (Finset.mem_range.1 hi))]
          rw [← Finset.sum_div]
          have hT0 : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
          rw [div_div, div_le_iff₀ (by positivity)]
          have : (secretaryKstar (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) * secretaryH (n+1) (secretaryKstar (n+1)) *
              (((n:ℝ)+1) * (n+1).factorial) =
              (secretaryKstar (n+1) : ℝ) * secretaryH (n+1) (secretaryKstar (n+1)) * (n+1).factorial := by
            push_cast; field_simp
          rw [this]; exact hLP'
        refine ⟨part1, fun τ hτ => le_of_le_of_eq (part2 τ hτ) hprob_rule.symm, hprob_rule⟩
