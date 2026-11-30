-- Prove2me | solution 1 for FairShareAlmostAll.Slack.ordered_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:11.005439+00:00
-- url     : https://prove2.me/submissions/7a3e9d46-60b9-44b3-952e-6371339fc260

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_87.hex_4d.Def_FairShareAlmostAll_Slack_FiniteAllocation
import Definitions.hex_89.hex_1e.Def_FairShareAlmostAll_Slack_Instance

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_ORD

lemma sorted_perm {m : ℕ} (v : Fin m → ℝ) : ∃ σ : Equiv.Perm (Fin m),
    Antitone (v ∘ σ) ∧ ∀ g : Fin m, rankedValue v Finset.univ (g.val + 1) = v (σ g) := by
  let f : Fin m → ℝᵒᵈ := fun g => OrderDual.toDual (v g)
  have hanti : Antitone (v ∘ Tuple.sort f) := by
    intro a b hab
    exact Tuple.monotone_sort f hab
  refine ⟨Tuple.sort f, hanti, ?_⟩
  intro g
  have hL : (Finset.univ.val.map v).sort (· ≥ ·) = List.ofFn (v ∘ Tuple.sort f) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    · exact Multiset.pairwise_sort _ _
    · exact List.sortedGE_iff_pairwise.mp (List.sortedGE_ofFn_iff.mpr hanti)
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Fin.univ_val_map]
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  unfold rankedValue
  rw [if_neg (by omega), Nat.add_sub_cancel, hL]
  simp

lemma anyPrice_perm {m : ℕ} (β : ℝ) (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    anyPrice β (addVal (v ∘ σ)) Finset.univ = anyPrice β (addVal v) Finset.univ := by
  classical
  unfold anyPrice
  let C : (Fin m → ℝ) → Prop := fun p => (∀ j ∈ Finset.univ, 0 ≤ p j) ∧ ∑ j ∈ Finset.univ, p j = 1
  let e : {p // C p} ≃ {p // C p} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr σ.symm (Equiv.refl ℝ)) (by
      intro p
      simp only [C, Finset.mem_univ, true_implies, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp_apply, id]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => h1 _, ?_⟩
        rw [← h2]; exact Equiv.sum_comp σ p
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => by simpa using h1 (σ.symm j), ?_⟩
        rw [← h2]; exact (Equiv.sum_comp σ p).symm)
  rw [← e.iInf_comp]
  apply iInf_congr
  intro p
  let D : (Finset (Fin m)) → Prop := fun T => T ⊆ Finset.univ ∧ ∑ j ∈ T, (e p).1 j ≤ β
  let D' : (Finset (Fin m)) → Prop := fun T => T ⊆ Finset.univ ∧ ∑ j ∈ T, p.1 j ≤ β
  let e2 : {T // D' T} ≃ {T // D T} :=
    Equiv.subtypeEquiv (Equiv.finsetCongr σ.symm) (by
      intro T
      simp only [D, D', Finset.subset_univ, true_and, Equiv.finsetCongr_apply]
      rw [Finset.sum_map]
      simp [e, Equiv.arrowCongr_apply])
  rw [← e2.iSup_comp]
  apply iSup_congr
  intro T
  simp only [e2, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply, addVal]
  rw [Finset.sum_map]
  simp

lemma ordered_eq {n m : ℕ} (X : Instance n m) (i : Fin n) : ∃ σ : Equiv.Perm (Fin m),
    Antitone (orderedValue X i) ∧ orderedValue X i = X.value i ∘ σ := by
  obtain ⟨σ, h1, h2⟩ := sorted_perm (X.value i)
  have : orderedValue X i = X.value i ∘ σ := by
    funext g; exact h2 g
  exact ⟨σ, this ▸ h1, this⟩

end FSAA_ORD

open FSAA_ORD in
theorem solution {n m : ℕ} (X : Instance n m) (hn : 2 ≤ n) :
    (∀ i g, 0 ≤ orderedValue X i g) ∧
    (∀ i, Antitone (orderedValue X i)) ∧
    (∀ i, AnyPriceShare.Bidding.addVal (orderedValue X i) Finset.univ =
      AnyPriceShare.Bidding.addVal (X.value i) Finset.univ) ∧
    (∀ i, AnyPriceShare.Bidding.anyPrice (X.entitlement i)
      (AnyPriceShare.Bidding.addVal (orderedValue X i)) Finset.univ = target X i) ∧
    ∀ B : Fin n → Finset (Fin m), PartialAllocation B →
      ∃ A : Fin n → Finset (Fin m), PartialAllocation A ∧
        ∀ i, AnyPriceShare.Bidding.addVal (orderedValue X i) (B i) ≤
          AnyPriceShare.Bidding.addVal (X.value i) (A i) := by
  classical
  choose σ hanti heq using ordered_eq X
  refine ⟨?_, hanti, ?_, ?_, ?_⟩
  · intro i g; rw [heq i]; exact X.value_nonneg i _
  · intro i; rw [heq i]; unfold addVal; exact Equiv.sum_comp (σ i) (X.value i)
  · intro i; rw [heq i, anyPrice_perm]; rfl
  · intro B hB
    -- the set of goods worth at least the r-th ordered value of rank r's owner
    let S : Fin n → Fin m → Finset (Fin m) := fun i r =>
      Finset.univ.filter (fun g => orderedValue X i r ≤ X.value i g)
    have hS : ∀ i r, r.val + 1 ≤ (S i r).card := by
      intro i r
      have hsub : (Finset.Iic r).image (σ i) ⊆ S i r := by
        intro g hg
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hanti i (Finset.mem_Iic.mp hk)
        rw [heq i] at this ⊢
        exact this
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (σ i).injective, Fin.card_Iic] at this
      exact this
    let t : Fin m → Finset (Fin m) := fun r =>
      if h : ∃ i, r ∈ B i then S (Classical.choose h) r else Finset.univ
    have ht : ∀ r, r.val + 1 ≤ (t r).card := by
      intro r
      by_cases h : ∃ i, r ∈ B i
      · simp only [t, h, dite_true]; exact hS _ r
      · simp only [t, h, dite_false, Finset.card_univ, Fintype.card_fin]; exact r.isLt
    have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
      intro s
      rcases s.eq_empty_or_nonempty with hs | hs
      · simp [hs]
      · have hmax := s.max'_mem hs
        have h1 : s.card ≤ (s.max' hs).val + 1 := by
          have : s ⊆ Finset.Iic (s.max' hs) := fun x hx => Finset.mem_Iic.mpr (s.le_max' x hx)
          have := Finset.card_le_card this
          rwa [Fin.card_Iic] at this
        exact le_trans h1 (le_trans (ht _) (Finset.card_le_card (Finset.subset_biUnion_of_mem t hmax)))
    obtain ⟨φ, hφinj, hφ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
    refine ⟨fun i => (B i).image φ, ?_, ?_⟩
    · intro i k hik
      rw [Finset.disjoint_image hφinj]
      exact hB i k hik
    · intro i
      unfold addVal
      rw [Finset.sum_image (fun x _ y _ h => hφinj h)]
      apply Finset.sum_le_sum
      intro r hr
      have hex : ∃ i, r ∈ B i := ⟨i, hr⟩
      have hc : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB _ _ hne) (Classical.choose_spec hex) hr
      have := hφ r
      simp only [t, hex, dite_true, hc, S, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
