-- Prove2me | solution 1 for RankRobustAssort.Supplement.lemma_EC_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:31:01.407548+00:00
-- url     : https://prove2.me/submissions/39b05c25-f573-4e58-b1a7-cd30ab5e8dd2

import Mathlib
import Definitions.hex_59.hex_4e.Def_RankRobustAssort_SHat
import Definitions.hex_5f.hex_88.Def_RankRobustAssort_Supplement_revPast
import Definitions.hex_36.hex_33.Def_RankRobustAssort_Supplement_vEC15
import Definitions.hex_f3.hex_e1.Def_RankRobustAssort_Supplement_lamEC16
import Definitions.hex_35.hex_d2.Def_RankRobustAssort_Supplement_systemEC14

namespace RankRobustAssort.Supplement

/-- **Lemma EC.5.** Suppose `ℳ = S̃`, `n ≥ 2`, `S̄ ∈ Ŝ`, and the historical data is (EC.15).
Then the system (EC.14) is nonempty and has a unique solution `λ`, which satisfies (EC.16) for
each `(i₁,…,i_n) ∈ ℒ`.

Sturt, arXiv:2112.05010v4, Lemma EC.5, p.ec27; standing assumptions of Appendix E (E.1, p.ec26);
(EC.14), (EC.15), (EC.16), p.ec27.

Formalization Note: `ℳ = S̃` is `P.S = revPast n`, the data (EC.15) is `P.v = vEC15 n S̄`. The
conclusion has two parts: the vector (EC.16) (`lamEC16`) solves (EC.14) (so the system is
nonempty), and every solution agrees with it on `ℒ` (uniqueness of `λ = (λ_t)_{t∈ℒ}`; entries off
`ℒ` are not variables of (EC.14)). The Appendix E assumption `η = 0` is not needed: the system
(EC.14) does not involve `η`. The revenues and the norm of `P` are arbitrary. -/
theorem lemma_EC_5_p2o_stage3 {n : ℕ} (hn : 2 ≤ n) (P : Problem n n) (hS : P.S = revPast n)
    (Sbar : Finset (Fin (n + 1))) (hSbar : Sbar ∈ SHat P) (hv : P.v = vEC15 n Sbar) :
    systemEC14 P (lamEC16 n Sbar) ∧
      ∀ μ : (Fin n → Fin (n + 1)) → ℝ, systemEC14 P μ →
        ∀ t, InL P t → μ t = lamEC16 n Sbar t := by
          classical
          have hmemS : ∀ (k : Fin n) (x : Fin (n+1)), x ∈ P.S k ↔ x.val ≤ k.val ∨ x = Fin.last n := by
            intro k x; rw [hS]; simp [revPast]
          have hlast0 : (Fin.last n) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hv_last : ∀ k : Fin n, P.v k (Fin.last n) = (1 + ((Finset.univ.filter (fun j : Fin (n + 1) =>
              k.val + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)).card : ℝ)) / n := by
            intro k
            have h1 : Fin.last n ∈ revPast n k := by rw [← hS, hmemS]; right; rfl
            rw [hv]; simp only [vEC15, h1, if_true, ite_true]
          have hv_zero : ∀ k : Fin n, P.v k 0 = ((Finset.univ.filter (fun j : Fin (n + 1) =>
              k.val + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)).card : ℝ) / n := by
            intro k
            have h1 : (0 : Fin (n+1)) ∈ revPast n k := by rw [← hS, hmemS]; left; simp
            rw [hv]; simp only [vEC15, h1, if_true, ite_true, hlast0.symm, if_false, ite_false]
          have hv_mid : ∀ (k : Fin n) (i : Fin (n+1)), i ≠ 0 → i ≠ Fin.last n → i.val ≤ k.val →
              P.v k i = 1 / n := by
            intro k i h0 hl hle
            have h1 : i ∈ revPast n k := by rw [← hS, hmemS]; left; exact hle
            rw [hv]; simp only [vEC15, h1, if_true, ite_true, hl, h0, if_false, ite_false]
          have h0S : (0 : Fin (n+1)) ∈ Sbar := hSbar.1
          have hlastS : Fin.last n ∈ Sbar := by
            apply hSbar.2 0 h0S (Fin.last n)
            · apply P.r_strictMono
              rw [Fin.lt_def]; simp; omega
            · intro m hm; simp [Mset, hmemS]
          have hInL_mem : ∀ t, InL P t → ∀ k, (t k).val ≤ k.val ∨ t k = Fin.last n := by
            intro t ⟨σ, hσ⟩ k; exact (hmemS k (t k)).1 (hσ k).1
          have hstep : ∀ t, InL P t → ∀ (m : ℕ) (h : m + 1 < n),
              t ⟨m+1, h⟩ = t ⟨m, by omega⟩ ∨ (t ⟨m+1, h⟩).val = m+1 := by
            intro t ⟨σ, hσ⟩ m h
            by_cases hb : (t ⟨m+1, h⟩).val = m+1
            · exact Or.inr hb
            left
            have ha := hσ ⟨m, by omega⟩
            have hb' := hσ ⟨m+1, h⟩
            have hbS : t ⟨m+1, h⟩ ∈ P.S ⟨m, by omega⟩ := by
              have := (hmemS _ _).1 hb'.1
              rw [hmemS]; simp only at this ⊢; omega
            have haS : t ⟨m, by omega⟩ ∈ P.S ⟨m+1, h⟩ := by
              have := (hmemS _ _).1 ha.1
              rw [hmemS]; simp only at this ⊢; omega
            have h1 := ha.2 _ hbS
            have h2 := hb'.2 _ haS
            exact σ.injective (le_antisymm h2 h1)
          have hfirst : ∀ t, InL P t → t ⟨0, by omega⟩ = 0 ∨ t ⟨0, by omega⟩ = Fin.last n := by
            intro t ht
            rcases hInL_mem t ht ⟨0, by omega⟩ with h | h
            · left; exact Fin.ext_iff.mpr (by rw [Fin.val_zero]; simp only at h; omega)
            · right; exact h
          have hperm : ∀ a b : Fin (n+1), a ≠ b → ∃ σ : Equiv.Perm (Fin (n+1)),
              σ a = 0 ∧ σ b = ⟨1, by omega⟩ := by
            intro a b hab
            refine ⟨(Equiv.swap 0 a).trans (Equiv.swap ⟨1, by omega⟩ (Equiv.swap 0 a b)), ?_, ?_⟩
            · have hc : Equiv.swap 0 a b ≠ 0 := by
                intro h; apply hab
                have := congrArg (Equiv.swap 0 a) h
                simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
                exact this.symm
              have h10 : (⟨1, by omega⟩ : Fin (n+1)) ≠ 0 := by
                intro h; rw [Fin.ext_iff] at h; simp at h
              simp only [Equiv.trans_apply, Equiv.swap_apply_right]
              exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h10) (Ne.symm hc)
            · simp
          have hltn : ∀ j : Fin (n+1), j ≠ Fin.last n → j.val < n := by
            intro j h; have := j.isLt; have : j.val ≠ n := fun h' => h (Fin.ext (by simp [h'])); omega
          have hnel : ∀ j : Fin (n+1), j.val < n → j ≠ Fin.last n := by
            intro j h h'; rw [h'] at h; simp at h
          have hne0 : ∀ j : Fin (n+1), 0 < j.val → j ≠ 0 := by
            intro j h h'; rw [h'] at h; simp at h
          have hpos : ∀ j : Fin (n+1), j ≠ 0 → 0 < j.val := by
            intro j h; have : j.val ≠ 0 := fun h' => h (Fin.ext (by simp [h'])); omega
          have hge1 : ∀ (σ : Equiv.Perm (Fin (n+1))) (a x : Fin (n+1)), σ a = 0 → x ≠ a →
              (⟨1, by omega⟩ : Fin (n+1)) ≤ σ x := by
            intro σ a x ha hx
            have : σ x ≠ 0 := by rw [← ha]; exact fun h => hx (σ.injective h)
            have := hpos _ this
            rw [Fin.le_def]; simp only; omega
          have hLlow : ∀ j : Fin (n+1), j ≠ 0 → j ≠ Fin.last n → InL P (tupleLow n j) := by
            intro j hj0 hjl
            obtain ⟨σ, hσj, hσ0⟩ := hperm j 0 hj0
            refine ⟨σ, fun k => ?_⟩
            simp only [IsTop, tupleLow, hmemS]
            split_ifs with hk
            · refine ⟨Or.inl (by simp), fun x hx => ?_⟩
              rw [hσ0]
              have hxj : x ≠ j := by
                rintro rfl; rcases hx with h | h
                · omega
                · exact hjl h
              exact hge1 σ j x hσj hxj
            · exact ⟨Or.inl (by omega), fun x _ => by rw [hσj]; exact Fin.zero_le _⟩
          have hLhigh : ∀ j : Fin (n+1), j ≠ 0 → j ≠ Fin.last n → InL P (tupleHigh n j) := by
            intro j hj0 hjl
            obtain ⟨σ, hσj, hσ0⟩ := hperm j (Fin.last n) hjl
            refine ⟨σ, fun k => ?_⟩
            simp only [IsTop, tupleHigh, hmemS]
            split_ifs with hk
            · refine ⟨Or.inr rfl, fun x hx => ?_⟩
              rw [hσ0]
              have hxj : x ≠ j := by
                rintro rfl; rcases hx with h | h
                · omega
                · exact hjl h
              exact hge1 σ j x hσj hxj
            · exact ⟨Or.inl (by omega), fun x _ => by rw [hσj]; exact Fin.zero_le _⟩
          have hLC : InL P (fun _ => Fin.last n) := by
            obtain ⟨σ, hσj, _⟩ := hperm (Fin.last n) 0 hlast0
            refine ⟨σ, fun k => ?_⟩
            refine ⟨(hmemS _ _).2 (Or.inr rfl), fun x _ => by rw [hσj]; exact Fin.zero_le _⟩
          have hHinj : ∀ a b : Fin (n+1), a.val < n → b.val < n → tupleHigh n a = tupleHigh n b → a = b := by
            intro a b ha hb h
            have := congrFun h ⟨n-1, by omega⟩
            simp only [tupleHigh] at this
            rwa [if_neg (by omega), if_neg (by omega)] at this
          have hLinj : ∀ a b : Fin (n+1), a.val < n → b.val < n → tupleLow n a = tupleLow n b → a = b := by
            intro a b ha hb h
            have := congrFun h ⟨n-1, by omega⟩
            simp only [tupleLow] at this
            rwa [if_neg (by omega), if_neg (by omega)] at this
          have hsum : ∀ F : Finset (Fin n → Fin (n+1)), ∑ t ∈ F, lamEC16 n Sbar t =
              ((F.filter (fun t => (∃ j ∈ Sbar, j ≠ 0 ∧ j ≠ Fin.last n ∧ t = tupleLow n j) ∨
                (∃ j, j ≠ 0 ∧ j ∉ Sbar ∧ t = tupleHigh n j) ∨ t = (fun _ => Fin.last n))).card : ℝ)
                * (1 / n) := by
            intro F; simp only [lamEC16]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have heq : ∀ (k : Fin n), ∀ i ∈ P.S k,
              ∑ t ∈ Finset.univ.filter (fun t => InL P t ∧ t k = i), lamEC16 n Sbar t = P.v k i := by
            intro k i hi
            rw [hsum, Finset.filter_filter]
            by_cases hil : i = Fin.last n
            · subst hil
              rw [hv_last]
              have hset : Finset.univ.filter (fun t : Fin n → Fin (n+1) => (InL P t ∧ t k = Fin.last n) ∧
                  ((∃ j ∈ Sbar, j ≠ 0 ∧ j ≠ Fin.last n ∧ t = tupleLow n j) ∨
                  (∃ j, j ≠ 0 ∧ j ∉ Sbar ∧ t = tupleHigh n j) ∨ t = (fun _ => Fin.last n))) =
                  insert (fun _ => Fin.last n) ((Finset.univ.filter (fun j : Fin (n + 1) =>
                    k.val + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)).image (tupleHigh n)) := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
                constructor
                · rintro ⟨⟨ht, htk⟩, (⟨j, hj, hj0, hjl, rfl⟩ | ⟨j, hj0, hjS, rfl⟩ | rfl)⟩
                  · exfalso; simp only [tupleLow] at htk; split_ifs at htk
                    · exact hlast0 htk.symm
                    · exact hjl htk
                  · right; refine ⟨j, ⟨?_, ?_, hjS⟩, rfl⟩
                    · simp only [tupleHigh] at htk; split_ifs at htk with h
                      · omega
                      · exact absurd htk.symm (by exact fun h' => hjS (h' ▸ hlastS))
                    · exact hltn j (fun h' => hjS (h' ▸ hlastS))
                  · left; rfl
                · rintro (rfl | ⟨j, ⟨hj1, hj2, hjS⟩, rfl⟩)
                  · exact ⟨⟨hLC, rfl⟩, Or.inr (Or.inr rfl)⟩
                  · have hj0 : j ≠ 0 := hne0 j (by omega)
                    have hjl : j ≠ Fin.last n := hnel j hj2
                    refine ⟨⟨hLhigh j hj0 hjl, ?_⟩, Or.inr (Or.inl ⟨j, hj0, hjS, rfl⟩)⟩
                    simp only [tupleHigh]; rw [if_pos (by omega)]
              rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
              · push_cast; ring
              · intro a ha b hb hab
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
                exact hHinj a b ha.2.1 hb.2.1 hab
              · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
                intro j hj h
                have hj2 := hj.2.1
                have := congrFun h ⟨n-1, by omega⟩
                simp only [tupleHigh] at this
                rw [if_neg (by omega)] at this
                exact hnel j hj2 this
            by_cases hi0 : i = 0
            · subst hi0
              rw [hv_zero]
              have hset : Finset.univ.filter (fun t : Fin n → Fin (n+1) => (InL P t ∧ t k = 0) ∧
                  ((∃ j ∈ Sbar, j ≠ 0 ∧ j ≠ Fin.last n ∧ t = tupleLow n j) ∨
                  (∃ j, j ≠ 0 ∧ j ∉ Sbar ∧ t = tupleHigh n j) ∨ t = (fun _ => Fin.last n))) =
                  ((Finset.univ.filter (fun j : Fin (n + 1) =>
                    k.val + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)).image (tupleLow n)) := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · rintro ⟨⟨ht, htk⟩, (⟨j, hj, hj0, hjl, rfl⟩ | ⟨j, hj0, hjS, rfl⟩ | rfl)⟩
                  · refine ⟨j, ⟨?_, hltn j hjl, hj⟩, rfl⟩
                    simp only [tupleLow] at htk; split_ifs at htk with h
                    · omega
                    · exact absurd htk hj0
                  · exfalso; simp only [tupleHigh] at htk; split_ifs at htk
                    · exact hlast0 htk
                    · exact hj0 htk
                  · exact absurd htk hlast0
                · rintro ⟨j, ⟨hj1, hj2, hjS⟩, rfl⟩
                  have hj0 : j ≠ 0 := hne0 j (by omega)
                  have hjl : j ≠ Fin.last n := hnel j hj2
                  refine ⟨⟨hLlow j hj0 hjl, ?_⟩, Or.inl ⟨j, hjS, hj0, hjl, rfl⟩⟩
                  simp only [tupleLow]; rw [if_pos (by omega)]
              rw [hset, Finset.card_image_of_injOn]
              · ring
              · intro a ha b hb hab
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
                exact hLinj a b ha.2.1 hb.2.1 hab
            have hik : i.val ≤ k.val := by
              rcases (hmemS k i).1 hi with h | h
              · exact h
              · exact absurd h hil
            rw [hv_mid k i hi0 hil hik]
            have hset : Finset.univ.filter (fun t : Fin n → Fin (n+1) => (InL P t ∧ t k = i) ∧
                  ((∃ j ∈ Sbar, j ≠ 0 ∧ j ≠ Fin.last n ∧ t = tupleLow n j) ∨
                  (∃ j, j ≠ 0 ∧ j ∉ Sbar ∧ t = tupleHigh n j) ∨ t = (fun _ => Fin.last n))) =
                  {if i ∈ Sbar then tupleLow n i else tupleHigh n i} := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨ht, htk⟩, (⟨j, hj, hj0, hjl, rfl⟩ | ⟨j, hj0, hjS, rfl⟩ | rfl)⟩
                · simp only [tupleLow] at htk; split_ifs at htk with h
                  · exact absurd htk.symm hi0
                  · subst htk; rw [if_pos hj]
                · simp only [tupleHigh] at htk; split_ifs at htk with h
                  · exact absurd htk.symm hil
                  · subst htk; rw [if_neg hjS]
                · exact absurd htk.symm hil
              · rintro rfl
                split_ifs with hiS
                · refine ⟨⟨hLlow i hi0 hil, ?_⟩, Or.inl ⟨i, hiS, hi0, hil, rfl⟩⟩
                  simp only [tupleLow]; rw [if_neg (by omega)]
                · refine ⟨⟨hLhigh i hi0 hil, ?_⟩, Or.inr (Or.inl ⟨i, hi0, hiS, rfl⟩)⟩
                  simp only [tupleHigh]; rw [if_neg (by omega)]
            rw [hset, Finset.card_singleton]; ring
          have part1 : systemEC14 P (lamEC16 n Sbar) := by
            refine ⟨heq, ?_, ?_⟩
            · have k0 : Fin n := ⟨0, by omega⟩
              have hsplit := Finset.sum_filter_add_sum_filter_not
                (Finset.univ.filter (InL P)) (fun t => t ⟨0, by omega⟩ = 0) (lamEC16 n Sbar)
              rw [Finset.filter_filter, Finset.filter_filter] at hsplit
              have hf2 : Finset.univ.filter (fun t => InL P t ∧ ¬ t ⟨0, by omega⟩ = 0) =
                  Finset.univ.filter (fun t => InL P t ∧ t ⟨0, by omega⟩ = Fin.last n) := by
                apply Finset.filter_congr
                intro t _
                constructor
                · rintro ⟨ht, h⟩; exact ⟨ht, (hfirst t ht).resolve_left h⟩
                · rintro ⟨ht, h⟩; exact ⟨ht, by rw [h]; exact hlast0⟩
              rw [hf2, heq _ _ ((hmemS _ _).2 (Or.inl (by simp))), heq _ _ ((hmemS _ _).2 (Or.inr rfl)),
                hv_zero, hv_last] at hsplit
              rw [← hsplit]
              simp only [Fin.val_mk, zero_add]
              have h := Finset.card_filter_add_card_filter_not
                (s := Finset.univ.filter (fun j : Fin (n+1) => 1 ≤ j.val ∧ j.val < n)) (fun j => j ∈ Sbar)
              rw [Finset.filter_filter, Finset.filter_filter] at h
              have hc : (Finset.univ.filter (fun j : Fin (n+1) => 1 ≤ j.val ∧ j.val < n)).card = n - 1 := by
                rw [← Finset.card_map Fin.valEmbedding]
                have : (Finset.univ.filter (fun j : Fin (n+1) => 1 ≤ j.val ∧ j.val < n)).map
                    Fin.valEmbedding = Finset.Ico 1 n := by
                  ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Fin.valEmbedding_apply, Finset.mem_Ico]
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact hj
                  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
                rw [this, Nat.card_Ico]
              rw [hc] at h
              simp only [and_assoc] at h
              have hR : ((Finset.univ.filter (fun j : Fin (n+1) => 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)).card : ℝ)
                  + ((Finset.univ.filter (fun j : Fin (n+1) => 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)).card : ℝ)
                  = (n : ℝ) - 1 := by
                have := congrArg (fun x : ℕ => (x : ℝ)) h
                simp only [Nat.cast_add] at this
                rw [this, Nat.cast_sub (by omega)]; simp
              have hn0 : (n : ℝ) ≠ 0 := by positivity
              field_simp
              linarith
            · intro t _
              simp only [lamEC16]
              split_ifs
              · positivity
              · exact le_refl _
          refine ⟨part1, ?_⟩
          intro μ hμ
          have hvz : ∀ (m : ℕ) (h : m + 1 < n), P.v ⟨m, by omega⟩ 0 = P.v ⟨m+1, h⟩ 0 +
              (if (⟨m+1, by omega⟩ : Fin (n+1)) ∈ Sbar then (1 / (n:ℝ)) else 0) := by
            intro m h
            rw [hv_zero, hv_zero]
            simp only [Fin.val_mk]
            split_ifs with hm
            · have hset : Finset.univ.filter (fun j : Fin (n + 1) => m + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)
                  = insert (⟨m+1, by omega⟩ : Fin (n+1))
                    (Finset.univ.filter (fun j : Fin (n + 1) => m + 1 + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  by_cases hx : x.val = m + 1
                  · left; exact Fin.ext hx
                  · right; exact ⟨by omega, h2, h3⟩
                · rintro (rfl | ⟨h1, h2, h3⟩)
                  · exact ⟨le_refl _, h, hm⟩
                  · exact ⟨by omega, h2, h3⟩
              rw [hset, Finset.card_insert_of_notMem]
              · push_cast; ring
              · simp
            · have hset : Finset.univ.filter (fun j : Fin (n + 1) => m + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)
                  = (Finset.univ.filter (fun j : Fin (n + 1) => m + 1 + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  by_cases hx : x.val = m + 1
                  · exfalso; apply hm; have : x = ⟨m+1, by omega⟩ := Fin.ext hx
                    rw [← this]; exact h3
                  · exact ⟨by omega, h2, h3⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨by omega, h2, h3⟩
              rw [hset, add_zero]
          have hvl : ∀ (m : ℕ) (h : m + 1 < n), P.v ⟨m, by omega⟩ (Fin.last n) = P.v ⟨m+1, h⟩ (Fin.last n) +
              (if (⟨m+1, by omega⟩ : Fin (n+1)) ∈ Sbar then (0:ℝ) else 1 / (n:ℝ)) := by
            intro m h
            rw [hv_last, hv_last]
            simp only [Fin.val_mk]
            split_ifs with hm
            · have hset : Finset.univ.filter (fun j : Fin (n + 1) => m + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)
                  = (Finset.univ.filter (fun j : Fin (n + 1) => m + 1 + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  by_cases hx : x.val = m + 1
                  · exfalso; apply h3; have : x = ⟨m+1, by omega⟩ := Fin.ext hx
                    rw [this]; exact hm
                  · exact ⟨by omega, h2, h3⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨by omega, h2, h3⟩
              rw [hset, add_zero]
            · have hset : Finset.univ.filter (fun j : Fin (n + 1) => m + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)
                  = insert (⟨m+1, by omega⟩ : Fin (n+1))
                    (Finset.univ.filter (fun j : Fin (n + 1) => m + 1 + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  by_cases hx : x.val = m + 1
                  · left; exact Fin.ext hx
                  · right; exact ⟨by omega, h2, h3⟩
                · rintro (rfl | ⟨h1, h2, h3⟩)
                  · exact ⟨le_refl _, h, hm⟩
                  · exact ⟨by omega, h2, h3⟩
              rw [hset, Finset.card_insert_of_notMem]
              · push_cast; ring
              · simp
          have hsub : ∀ (k k' : Fin n) (i i' : Fin (n+1)), i ∈ P.S k → i' ∈ P.S k' →
              (∀ t, InL P t → t k = i → t k' = i') → P.v k i = P.v k' i' →
              ∀ t, InL P t → t k' = i' → t k ≠ i → μ t = 0 := by
            intro k k' i i' hi hi' hAB hveq t ht htk' htk
            have e1 := hμ.1 k i hi
            have e2 := hμ.1 k' i' hi'
            have hAB' : Finset.univ.filter (fun t => InL P t ∧ t k = i) ⊆
                Finset.univ.filter (fun t => InL P t ∧ t k' = i') := by
              intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              exact ⟨hs.1, hAB s hs.1 hs.2⟩
            have hsd := Finset.sum_sdiff hAB' (f := μ)
            have h0 : ∑ x ∈ (Finset.univ.filter (fun t => InL P t ∧ t k' = i')) \
                (Finset.univ.filter (fun t => InL P t ∧ t k = i)), μ x = 0 := by linarith
            have hnn : ∀ x ∈ (Finset.univ.filter (fun t => InL P t ∧ t k' = i')) \
                (Finset.univ.filter (fun t => InL P t ∧ t k = i)), 0 ≤ μ x := by
              intro x hx; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hμ.2.2 x hx.1.1
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 t (by simp [ht, htk', htk])
          have hone : ∀ (k k' : Fin n) (i i' : Fin (n+1)), i ∈ P.S k → i' ∈ P.S k' →
              (∀ t, InL P t → t k = i → t k' = i') → P.v k' i' = P.v k i + 1 / n →
              ∀ t0, InL P t0 → t0 k' = i' → t0 k ≠ i →
              (∀ t, InL P t → t k' = i' → t k ≠ i → t ≠ t0 → μ t = 0) → μ t0 = 1 / n := by
            intro k k' i i' hi hi' hAB hveq t0 ht0 h1 h2 hoth
            have e1 := hμ.1 k i hi
            have e2 := hμ.1 k' i' hi'
            have hAB' : Finset.univ.filter (fun t => InL P t ∧ t k = i) ⊆
                Finset.univ.filter (fun t => InL P t ∧ t k' = i') := by
              intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              exact ⟨hs.1, hAB s hs.1 hs.2⟩
            have hsd := Finset.sum_sdiff hAB' (f := μ)
            have h1' : ∑ x ∈ (Finset.univ.filter (fun t => InL P t ∧ t k' = i')) \
                (Finset.univ.filter (fun t => InL P t ∧ t k = i)), μ x = 1 / n := by linarith
            have hs := Finset.sum_eq_single_of_mem (f := μ) t0
              (s := (Finset.univ.filter (fun t => InL P t ∧ t k' = i')) \
                (Finset.univ.filter (fun t => InL P t ∧ t k = i))) (by simp [ht0, h1, h2])
              (fun b hb hne => by
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hb
                exact hoth b hb.1.1 hb.1.2 (hb.2 hb.1.1) hne)
            rw [hs] at h1'; exact h1'
          have hW4 : ∀ t, InL P t → t ⟨n-1, by omega⟩ = 0 → μ t = 0 := by
            intro t ht h0
            have e := hμ.1 ⟨n-1, by omega⟩ 0 ((hmemS _ _).2 (Or.inl (by simp)))
            have hemp : (Finset.univ.filter (fun j : Fin (n+1) =>
                (⟨n-1, by omega⟩ : Fin n).val + 1 ≤ j.val ∧ j.val < n ∧ j ∈ Sbar)) = ∅ := by
              apply Finset.filter_false_of_mem; intro x _ ⟨h1, h2, _⟩; simp only [Fin.val_mk] at h1; omega
            rw [hv_zero, hemp] at e
            simp only [Finset.card_empty, Nat.cast_zero, zero_div] at e
            have hnn : ∀ x ∈ Finset.univ.filter (fun t => InL P t ∧ t ⟨n-1, by omega⟩ = 0), 0 ≤ μ x := by
              intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hμ.2.2 x hx.1
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 e t (by simp [ht, h0])
          have hzero : ∀ t, InL P t → ¬ ((∃ j ∈ Sbar, j ≠ 0 ∧ j ≠ Fin.last n ∧ t = tupleLow n j) ∨
                (∃ j, j ≠ 0 ∧ j ∉ Sbar ∧ t = tupleHigh n j) ∨ t = (fun _ => Fin.last n)) → μ t = 0 := by
            intro t ht hns
            by_contra hne
            apply hns
            have hpers : ∀ (m : ℕ) (h : m + 1 < n), t ⟨m, by omega⟩ ≠ 0 → t ⟨m, by omega⟩ ≠ Fin.last n →
                t ⟨m+1, h⟩ = t ⟨m, by omega⟩ := by
              intro m h h1 h2
              rcases hstep t ht m h with h3 | h3
              · exact h3
              exfalso; apply hne
              have hmv : (t ⟨m, by omega⟩).val ≤ m := by
                rcases hInL_mem t ht ⟨m, by omega⟩ with h4 | h4
                · exact h4
                · exact absurd h4 h2
              apply hsub ⟨m+1, h⟩ ⟨m, by omega⟩ (t ⟨m, by omega⟩) (t ⟨m, by omega⟩)
              · rw [hmemS]; left; simp only [Fin.val_mk]; omega
              · rw [hmemS]; left; exact hmv
              · intro s hs hsk
                rcases hstep s hs m h with h5 | h5
                · rw [← h5]; exact hsk
                · exfalso; rw [hsk] at h5; omega
              · rw [hv_mid _ _ h1 h2 (by simp only [Fin.val_mk]; omega), hv_mid _ _ h1 h2 hmv]
              · exact ht
              · rfl
              · intro h5; rw [h5] at h3; omega
            have hpersd : ∀ (m d : ℕ) (h : m + d < n), t ⟨m, by omega⟩ ≠ 0 →
                t ⟨m, by omega⟩ ≠ Fin.last n → t ⟨m+d, h⟩ = t ⟨m, by omega⟩ := by
              intro m d
              induction d with
              | zero => intro h _ _; rfl
              | succ d ih =>
                intro h h1 h2
                have h3 := ih (by omega) h1 h2
                have h4 : (⟨m + (d+1), h⟩ : Fin n) = ⟨(m+d)+1, by omega⟩ := by
                  simp only [Fin.mk.injEq]; omega
                rw [h4, hpers (m+d) (by omega) (by rw [h3]; exact h1) (by rw [h3]; exact h2), h3]
            have hfn : ∀ (m : ℕ) (h : m + 1 < n), t ⟨m, by omega⟩ = 0 → (t ⟨m+1, h⟩).val = m + 1 →
                (⟨m+1, by omega⟩ : Fin (n+1)) ∈ Sbar := by
              intro m h h1 h2
              by_contra hS'
              apply hne
              apply hsub ⟨m+1, h⟩ ⟨m, by omega⟩ 0 0 ((hmemS _ _).2 (Or.inl (by simp)))
                ((hmemS _ _).2 (Or.inl (by simp)))
              · intro s hs hsk
                rcases hstep s hs m h with h5 | h5
                · rw [← h5]; exact hsk
                · exfalso; rw [hsk] at h5; simp at h5
              · rw [hvz m h, if_neg hS', add_zero]
              · exact ht
              · exact h1
              · intro h5; rw [h5] at h2; simp at h2
            have hfl : ∀ (m : ℕ) (h : m + 1 < n), t ⟨m, by omega⟩ = Fin.last n →
                (t ⟨m+1, h⟩).val = m + 1 → (⟨m+1, by omega⟩ : Fin (n+1)) ∉ Sbar := by
              intro m h h1 h2 hS'
              apply hne
              apply hsub ⟨m+1, h⟩ ⟨m, by omega⟩ (Fin.last n) (Fin.last n) ((hmemS _ _).2 (Or.inr rfl))
                ((hmemS _ _).2 (Or.inr rfl))
              · intro s hs hsk
                rcases hstep s hs m h with h5 | h5
                · rw [← h5]; exact hsk
                · exfalso; rw [hsk] at h5; simp at h5; omega
              · rw [hvl m h, if_pos hS', add_zero]
              · exact ht
              · exact h1
              · intro h5; rw [h5] at h2; simp at h2; omega
            rcases hfirst t ht with h0 | h0
            · by_cases hex : ∃ m, ∃ h : m < n, t ⟨m, h⟩ ≠ 0
              · obtain ⟨m0, hm0n, hm0, hmin⟩ : ∃ m0, ∃ h : m0 < n, t ⟨m0, h⟩ ≠ 0 ∧
                    ∀ m (h' : m < n), m < m0 → t ⟨m, h'⟩ = 0 :=
                  ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
                    fun m h' hlt => by by_contra hc; exact Nat.find_min hex hlt ⟨h', hc⟩⟩
                cases m0 with
                | zero => exact absurd h0 hm0
                | succ m =>
                  have htm : t ⟨m, by omega⟩ = 0 := hmin m (by omega) (by omega)
                  have hval : (t ⟨m+1, hm0n⟩).val = m + 1 := by
                    rcases hstep t ht m hm0n with h5 | h5
                    · exact absurd (h5.trans htm) hm0
                    · exact h5
                  have htj : t ⟨m+1, hm0n⟩ = ⟨m+1, by omega⟩ := Fin.ext hval
                  have hjS := hfn m hm0n htm hval
                  have hj0 : (⟨m+1, by omega⟩ : Fin (n+1)) ≠ 0 := hne0 _ (by simp)
                  have hjl : (⟨m+1, by omega⟩ : Fin (n+1)) ≠ Fin.last n := hnel _ (by simp only; omega)
                  left
                  refine ⟨⟨m+1, by omega⟩, hjS, hj0, hjl, ?_⟩
                  funext k
                  simp only [tupleLow, Fin.val_mk]
                  split_ifs with hk
                  · exact hmin k.val k.isLt hk
                  · obtain ⟨d, hd⟩ : ∃ d, k.val = m + 1 + d := ⟨k.val - (m+1), by omega⟩
                    have hk' : k = ⟨m+1+d, by omega⟩ := Fin.ext hd
                    rw [hk', hpersd (m+1) d (by omega) (by rw [htj]; exact hj0) (by rw [htj]; exact hjl),
                      htj]
              · exfalso; apply hne
                push_neg at hex
                exact hW4 t ht (hex (n-1) (by omega))
            · by_cases hex : ∃ m, ∃ h : m < n, t ⟨m, h⟩ ≠ Fin.last n
              · obtain ⟨m0, hm0n, hm0, hmin⟩ : ∃ m0, ∃ h : m0 < n, t ⟨m0, h⟩ ≠ Fin.last n ∧
                    ∀ m (h' : m < n), m < m0 → t ⟨m, h'⟩ = Fin.last n :=
                  ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
                    fun m h' hlt => by by_contra hc; exact Nat.find_min hex hlt ⟨h', hc⟩⟩
                cases m0 with
                | zero => exact absurd h0 hm0
                | succ m =>
                  have htm : t ⟨m, by omega⟩ = Fin.last n := hmin m (by omega) (by omega)
                  have hval : (t ⟨m+1, hm0n⟩).val = m + 1 := by
                    rcases hstep t ht m hm0n with h5 | h5
                    · exact absurd (h5.trans htm) hm0
                    · exact h5
                  have htj : t ⟨m+1, hm0n⟩ = ⟨m+1, by omega⟩ := Fin.ext hval
                  have hjS := hfl m hm0n htm hval
                  have hj0 : (⟨m+1, by omega⟩ : Fin (n+1)) ≠ 0 := hne0 _ (by simp)
                  have hjl : (⟨m+1, by omega⟩ : Fin (n+1)) ≠ Fin.last n := hnel _ (by simp only; omega)
                  right; left
                  refine ⟨⟨m+1, by omega⟩, hj0, hjS, ?_⟩
                  funext k
                  simp only [tupleHigh, Fin.val_mk]
                  split_ifs with hk
                  · exact hmin k.val k.isLt hk
                  · obtain ⟨d, hd⟩ : ∃ d, k.val = m + 1 + d := ⟨k.val - (m+1), by omega⟩
                    have hk' : k = ⟨m+1+d, by omega⟩ := Fin.ext hd
                    rw [hk', hpersd (m+1) d (by omega) (by rw [htj]; exact hj0) (by rw [htj]; exact hjl),
                      htj]
              · right; right
                push_neg at hex
                funext k
                exact hex k.val k.isLt
          intro t ht
          simp only [lamEC16]
          split_ifs with hsp
          · rcases hsp with ⟨j, hj, hj0, hjl, rfl⟩ | ⟨j, hj0, hjS, rfl⟩ | rfl
            · obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by have := hpos j hj0; omega⟩
              have hjn := hltn j hjl
              have hjeq : j = ⟨m+1, by omega⟩ := Fin.ext hm
              apply hone ⟨m+1, by omega⟩ ⟨m, by omega⟩ 0 0 ((hmemS _ _).2 (Or.inl (by simp)))
                ((hmemS _ _).2 (Or.inl (by simp)))
              · intro s hs hsk
                rcases hstep s hs m (by omega) with h5 | h5
                · rw [← h5]; exact hsk
                · exfalso; rw [hsk] at h5; simp at h5
              · rw [hvz m (by omega), if_pos (hjeq ▸ hj)]
              · exact hLlow j hj0 hjl
              · simp only [tupleLow, Fin.val_mk]; rw [if_pos (by omega)]
              · simp only [tupleLow, Fin.val_mk]; rw [if_neg (by omega)]; exact hj0
              · intro s hs hs1 hs2 hsne
                apply hzero s hs
                rintro (⟨j', hj', hj'0, hj'l, rfl⟩ | ⟨j', hj'0, hj'S, rfl⟩ | rfl)
                · have a1 : m < j'.val := by
                    by_contra hc; simp only [tupleLow, Fin.val_mk] at hs1; rw [if_neg hc] at hs1
                    exact hj'0 hs1
                  have a2 : ¬ (m + 1 < j'.val) := by
                    intro hc; simp only [tupleLow, Fin.val_mk] at hs2; rw [if_pos hc] at hs2
                    exact hs2 rfl
                  have : j' = j := Fin.ext (by omega)
                  exact hsne (by rw [this])
                · simp only [tupleHigh, Fin.val_mk] at hs1
                  split_ifs at hs1
                  · exact hlast0 hs1
                  · exact hj'0 hs1
                · exact hlast0 hs1
            · have hjl : j ≠ Fin.last n := fun h' => hjS (h' ▸ hlastS)
              obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by have := hpos j hj0; omega⟩
              have hjn := hltn j hjl
              have hjeq : j = ⟨m+1, by omega⟩ := Fin.ext hm
              apply hone ⟨m+1, by omega⟩ ⟨m, by omega⟩ (Fin.last n) (Fin.last n)
                ((hmemS _ _).2 (Or.inr rfl)) ((hmemS _ _).2 (Or.inr rfl))
              · intro s hs hsk
                rcases hstep s hs m (by omega) with h5 | h5
                · rw [← h5]; exact hsk
                · exfalso; rw [hsk] at h5; simp at h5; omega
              · rw [hvl m (by omega), if_neg (hjeq ▸ hjS)]
              · exact hLhigh j hj0 hjl
              · simp only [tupleHigh, Fin.val_mk]; rw [if_pos (by omega)]
              · simp only [tupleHigh, Fin.val_mk]; rw [if_neg (by omega)]; exact hjl
              · intro s hs hs1 hs2 hsne
                apply hzero s hs
                rintro (⟨j', hj', hj'0, hj'l, rfl⟩ | ⟨j', hj'0, hj'S, rfl⟩ | rfl)
                · simp only [tupleLow, Fin.val_mk] at hs1
                  split_ifs at hs1
                  · exact hlast0 hs1.symm
                  · exact hj'l hs1
                · have hj'l : j' ≠ Fin.last n := fun h' => hj'S (h' ▸ hlastS)
                  have a1 : m < j'.val := by
                    by_contra hc; simp only [tupleHigh, Fin.val_mk] at hs1; rw [if_neg hc] at hs1
                    exact hj'l hs1
                  have a2 : ¬ (m + 1 < j'.val) := by
                    intro hc; simp only [tupleHigh, Fin.val_mk] at hs2; rw [if_pos hc] at hs2
                    exact hs2 rfl
                  have : j' = j := Fin.ext (by omega)
                  exact hsne (by rw [this])
                · exact hs2 rfl
            · have e := hμ.1 ⟨n-1, by omega⟩ (Fin.last n) ((hmemS _ _).2 (Or.inr rfl))
              have hemp : (Finset.univ.filter (fun j : Fin (n+1) =>
                  (⟨n-1, by omega⟩ : Fin n).val + 1 ≤ j.val ∧ j.val < n ∧ j ∉ Sbar)) = ∅ := by
                apply Finset.filter_false_of_mem; intro x _ ⟨h1, h2, _⟩; simp only [Fin.val_mk] at h1; omega
              rw [hv_last, hemp] at e
              simp only [Finset.card_empty, Nat.cast_zero, add_zero] at e
              rw [Finset.sum_eq_single_of_mem (fun _ => Fin.last n) (by simp [hLC])] at e
              · exact e
              · intro b hb hne
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
                apply hzero b hb.1
                rintro (⟨j', hj', hj'0, hj'l, rfl⟩ | ⟨j', hj'0, hj'S, rfl⟩ | rfl)
                · have h1 := hb.2
                  simp only [tupleLow, Fin.val_mk] at h1
                  split_ifs at h1
                  · exact hlast0 h1.symm
                  · exact hj'l h1
                · have hj'l : j' ≠ Fin.last n := fun h' => hj'S (h' ▸ hlastS)
                  have h1 := hb.2
                  simp only [tupleHigh, Fin.val_mk] at h1
                  rw [if_neg (by have := hltn j' hj'l; omega)] at h1
                  exact hj'l h1
                · exact hne rfl
          · exact hzero t ht hsp

end RankRobustAssort.Supplement

theorem solution : type_of% @RankRobustAssort.Supplement.lemma_EC_5_p2o_stage3 := @RankRobustAssort.Supplement.lemma_EC_5_p2o_stage3
