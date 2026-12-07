-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:01.845672+00:00
-- url     : https://prove2.me/submissions/85946ec1-b4b7-46dd-91b4-2f7bec0c9414

import Mathlib
import Definitions.hex_09.hex_7c.Def_FoundationsML_Regression_Shatters
import Definitions.hex_ef.hex_c3.Def_SampleMechDesign_Supplement_itemPricingProfit
import Definitions.hex_95.hex_62.Def_SampleMechDesign_Supplement_secondPriceProfit

open SampleMechDesign
open SampleMechDesign.Supplement

open FoundationsML.Regression

/-- **Theorem 4.6.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.16 (proof p.45). Let `M`
and `M′` be the classes of anonymous and non-anonymous item-pricing mechanisms. Then
`Pdim(M) ≥ m` and `Pdim(M′) ≥ nm`. The same holds for second-price item auctions with anonymous
and non-anonymous reserves.

"`Pdim(F) ≥ k`" is written as: some `k`-tuple of valuation vectors is shattered by `F`
(Definition 3.6, the published `Shatters`).

**Formalization Note.** The statement holds for every cost function `c`, every arrival order
`ord`, and every tie-breaking rule; the shattered valuation vectors are additive and the prices or
reserves nonnegative, so the bound also holds for any larger class (all real prices, general
valuations). `1 ≤ n`: with no buyer every mechanism has profit `−c(∅)` and nothing is
shattered. -/
theorem solution {n m : ℕ} (hn : 1 ≤ n) (ord : Fin n ≃ Fin n)
    (tb : BVal n m × Fin n → Finset (Finset (Fin m)) → Finset (Fin m)) (htb : IsChoice tb)
    (tbI : AVal n m × Fin m → Finset (Fin n) → Fin n) (htbI : IsChoice tbI)
    (c : Bundles n m → ℝ) :
    (∃ z : Fin m → AVal n m, Shatters (anonItemPricingClass ord tb c) z) ∧
    (∃ z : Fin (n * m) → AVal n m, Shatters (itemPricingClass ord tb c) z) ∧
    (∃ z : Fin m → AVal n m, Shatters (anonSecondPriceClass tbI c) z) ∧
    (∃ z : Fin (n * m) → AVal n m, Shatters (secondPriceClass tbI c) z) := by
      classical
      let E : Fin n → Fin m → AVal n m := fun j0 i0 j i => if j = j0 ∧ i = i0 then 3 else 0
      let A : Fin n → Fin m → Bundles n m := fun j0 i0 j => if j = j0 then {i0} else ∅
      have hsumneg : ∀ s : Finset (Fin m), ∀ f : Fin m → ℝ, (∀ i ∈ s, f i < 0) → s.Nonempty →
          ∑ i ∈ s, f i < 0 := by
        intro s f h hs
        have := Finset.sum_pos (f := fun i => -f i) (fun i hi => neg_pos.mpr (h i hi)) hs
        simp only [Finset.sum_neg_distrib] at this
        linarith
      have key_sp : ∀ r : Fin n → Fin m → ℝ, (∀ j i, 1 ≤ r j i ∧ r j i ≤ 2) → ∀ j0 i0,
          secondPriceProfit tbI c r (E j0 i0) = r j0 i0 - c (A j0 i0) := by
        intro r hr j0 i0
        have hTop : spaTop (E j0 i0) i0 = {j0} := by
          ext j
          simp only [spaTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, E]
          constructor
          · intro h
            by_contra hj
            have := h j0
            simp [hj] at this
            norm_num at this
          · rintro rfl j'
            split_ifs <;> simp_all
        have hW : spaWinner tbI (E j0 i0) i0 = j0 := by
          have := htbI (E j0 i0, i0) (spaTop (E j0 i0) i0) (by rw [hTop]; exact Finset.singleton_nonempty _)
          rw [hTop, Finset.mem_singleton] at this
          unfold spaWinner
          rw [hTop]
          exact this
        have hP : spaPrice r (E j0 i0) j0 i0 = r j0 i0 := by
          apply le_antisymm
          · apply Finset.max'_le
            intro y hy
            rw [Finset.mem_insert, Finset.mem_image] at hy
            rcases hy with rfl | ⟨j', hj', rfl⟩
            · exact le_rfl
            · have : j' ≠ j0 := Finset.ne_of_mem_erase hj'
              simp only [E, this, false_and, if_false]
              linarith [hr j0 i0]
          · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
        have hAlloc : spaAllocation tbI r (E j0 i0) = A j0 i0 := by
          funext j
          ext i
          simp only [spaAllocation, Finset.mem_filter, Finset.mem_univ, true_and, A]
          by_cases hi : i = i0
          · subst hi
            rw [hW]
            by_cases hj : j = j0
            · subst hj
              have := hr j i
              simp only [E, and_self, if_true, Finset.mem_singleton, iff_true]
              refine ⟨trivial, ?_⟩
              linarith
            · simp only [hj, if_false, Finset.notMem_empty, iff_false]
              rintro ⟨h, _⟩
              exact hj h.symm
          · have h1 : ¬ (r j i < E j0 i0 j i) := by
              simp only [E, hi, and_false, if_false]
              linarith [hr j i]
            simp only [h1, and_false, false_iff]
            split_ifs <;> simp [hi]
        unfold secondPriceProfit
        rw [hAlloc]
        congr 1
        rw [Finset.sum_eq_single i0]
        · rw [hW, hP]
          simp only [E, and_self, if_true]
          rw [if_pos]
          linarith [hr j0 i0]
        · intro i _ hi
          rw [if_neg]
          simp only [E, hi, and_false, if_false]
          linarith [hr (spaWinner tbI (E j0 i0) i) i]
        · intro h; exact absurd (Finset.mem_univ _) h
      have key_ip : ∀ p : Fin n → Fin m → ℝ, (∀ j i, 1 ≤ p j i ∧ p j i ≤ 2) → ∀ j0 i0,
          ipProfit ord tb c p (additiveVal (E j0 i0)) = p j0 i0 - c (A j0 i0) := by
        intro p hp j0 i0
        have hU : ∀ j q, additiveVal (E j0 i0) j q - ∑ i ∈ q, p j i
            = ∑ i ∈ q, (E j0 i0 j i - p j i) := by
          intro j q
          simp only [additiveVal, Finset.sum_sub_distrib]
        have hneg : ∀ j i, ¬ (j = j0 ∧ i = i0) → E j0 i0 j i - p j i < 0 := by
          intro j i h
          simp only [E, h, if_false]
          linarith [hp j i]
        have hpos : 0 < E j0 i0 j0 i0 - p j0 i0 := by
          simp only [E, and_self, if_true]
          linarith [hp j0 i0]
        have D1 : ∀ j, j ≠ j0 → ∀ R, ipDemand (additiveVal (E j0 i0)) p j R = {∅} := by
          intro j hj R
          ext q
          simp only [ipDemand, hU, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨hq, h⟩
            by_contra hne
            have h1 := h ∅ (Finset.empty_subset _)
            have h2 := hsumneg q (fun i => E j0 i0 j i - p j i)
              (fun i _ => hneg j i (fun h => hj h.1)) (Finset.nonempty_iff_ne_empty.mpr hne)
            simp only [Finset.sum_empty] at h1
            linarith
          · rintro rfl
            refine ⟨Finset.empty_subset _, fun q' _ => ?_⟩
            simp only [Finset.sum_empty]
            exact Finset.sum_nonpos (fun i _ => le_of_lt (hneg j i (fun h => hj h.1)))
        have D2 : ipDemand (additiveVal (E j0 i0)) p j0 Finset.univ = {{i0}} := by
          have hle : ∀ q : Finset (Fin m), i0 ∉ q → ∑ i ∈ q, (E j0 i0 j0 i - p j0 i) ≤ 0 := by
            intro q hq
            exact Finset.sum_nonpos (fun i hi => le_of_lt (hneg j0 i (fun h => hq (h.2 ▸ hi))))
          ext q
          simp only [ipDemand, hU, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩
            have h1 := h {i0} (Finset.subset_univ _)
            rw [Finset.sum_singleton] at h1
            by_cases hi : i0 ∈ q
            · rw [← Finset.add_sum_erase q _ hi] at h1
              by_cases he : (q.erase i0).Nonempty
              · have := hsumneg (q.erase i0) (fun i => E j0 i0 j0 i - p j0 i)
                  (fun i hi' => hneg j0 i (fun h => (Finset.ne_of_mem_erase hi') h.2)) he
                linarith
              · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at he
                rcases he with he | he
                · rw [he] at hi; simp at hi
                · exact he
            · have := hle q hi
              linarith
          · rintro rfl
            refine ⟨Finset.subset_univ _, fun q' _ => ?_⟩
            rw [Finset.sum_singleton]
            by_cases hi : i0 ∈ q'
            · rw [← Finset.add_sum_erase q' _ hi]
              have := hle (q'.erase i0) (Finset.notMem_erase _ _)
              linarith
            · have := hle q' hi
              linarith
        have hst : ∀ k, k ≤ n → ipState ord tb (additiveVal (E j0 i0)) p k =
            if (ord.symm j0).val < k then (Finset.univ \ {i0}, A j0 i0)
            else (Finset.univ, fun _ => ∅) := by
          intro k
          induction k with
          | zero => intro _; simp [ipState]
          | succ k ih =>
            intro hk
            have hk' : k < n := hk
            rw [ipState, dif_pos hk', ih hk'.le]
            by_cases hj : ord ⟨k, hk'⟩ = j0
            · have hs : (ord.symm j0).val = k := by rw [← hj]; simp
              simp only [hs, lt_irrefl, if_false, Nat.lt_succ_self, if_true]
              rw [hj, D2]
              have := htb (additiveVal (E j0 i0), j0) {{i0}} (Finset.singleton_nonempty _)
              rw [Finset.mem_singleton] at this
              rw [this]
              ext1
              · rfl
              · funext j
                simp only [A]
                by_cases h : j = j0
                · subst h; simp
                · simp [h]
            · have hs : (ord.symm j0).val ≠ k := by
                intro h; apply hj
                have h' : ord.symm j0 = ⟨k, hk'⟩ := Fin.ext h
                rw [← h']; simp
              have hiff : (ord.symm j0).val < k + 1 ↔ (ord.symm j0).val < k := by omega
              simp only [hiff]
              rw [D1 _ hj]
              have := htb (additiveVal (E j0 i0), ord ⟨k, hk'⟩) {∅} (Finset.singleton_nonempty _)
              rw [Finset.mem_singleton] at this
              split_ifs with hlt
              · rw [this]
                ext1
                · simp
                · funext j
                  simp only [A]
                  by_cases h : j = ord ⟨k, hk'⟩
                  · subst h; simp [hj]
                  · simp [h]
              · rw [this]
                ext1
                · simp
                · funext j
                  by_cases h : j = ord ⟨k, hk'⟩
                  · subst h; simp
                  · simp [h]
        have hAl : ipAllocation ord tb (additiveVal (E j0 i0)) p = A j0 i0 := by
          unfold ipAllocation
          rw [hst n le_rfl, if_pos (ord.symm j0).isLt]
        unfold ipProfit
        rw [hAl]
        congr 1
        rw [Finset.sum_eq_single j0]
        · simp [A]
        · intro j _ hj
          simp [A, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hb : ∀ x : Bool, 1 ≤ (if x then (2:ℝ) else 1) ∧ (if x then (2:ℝ) else 1) ≤ 2 := by
        intro x; cases x <;> norm_num
      have hb' : ∀ x : Bool, (x = true ↔ (3:ℝ)/2 < (if x then (2:ℝ) else 1)) := by
        intro x; cases x <;> norm_num
      let j0 : Fin n := ⟨0, by omega⟩
      let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
      refine ⟨⟨fun k => E j0 k, fun k => 3/2 - c (A j0 k), fun b => ?_⟩,
        ⟨fun k => E (e k).1 (e k).2, fun k => 3/2 - c (A (e k).1 (e k).2), fun b => ?_⟩,
        ⟨fun k => E j0 k, fun k => 3/2 - c (A j0 k), fun b => ?_⟩,
        ⟨fun k => E (e k).1 (e k).2, fun k => 3/2 - c (A (e k).1 (e k).2), fun b => ?_⟩⟩
      · refine ⟨_, ⟨fun i => if b i then 2 else 1, fun i => by linarith [(hb (b i)).1], rfl⟩, ?_⟩
        intro i
        simp only
        rw [key_ip (fun _ i => if b i then 2 else 1) (fun _ i => hb (b i)) j0 i]
        beta_reduce
        rw [sub_lt_sub_iff_right]
        exact hb' _
      · refine ⟨_, ⟨fun j i => if b (e.symm (j, i)) then 2 else 1,
          fun j i => by linarith [(hb (b (e.symm (j, i)))).1], rfl⟩, ?_⟩
        intro k
        simp only
        rw [key_ip (fun j i => if b (e.symm (j, i)) then 2 else 1) (fun j i => hb _) _ _]
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
        beta_reduce
        rw [sub_lt_sub_iff_right]
        exact hb' _
      · refine ⟨_, ⟨fun i => if b i then 2 else 1, fun i => by linarith [(hb (b i)).1], rfl⟩, ?_⟩
        intro i
        rw [key_sp (fun _ i => if b i then 2 else 1) (fun _ i => hb (b i)) j0 i]
        beta_reduce
        rw [sub_lt_sub_iff_right]
        exact hb' _
      · refine ⟨_, ⟨fun j i => if b (e.symm (j, i)) then 2 else 1,
          fun j i => by linarith [(hb (b (e.symm (j, i)))).1], rfl⟩, ?_⟩
        intro k
        rw [key_sp (fun j i => if b (e.symm (j, i)) then 2 else 1) (fun j i => hb _) _ _]
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
        beta_reduce
        rw [sub_lt_sub_iff_right]
        exact hb' _
