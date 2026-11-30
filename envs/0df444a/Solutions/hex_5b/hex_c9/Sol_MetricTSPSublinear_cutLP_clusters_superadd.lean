-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_clusters_superadd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:01:40.731943+00:00
-- url     : https://prove2.me/submissions/7a3fa499-5838-47b8-a548-5735a74801ae

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear

lemma dsum_W {n : ℕ} (W : Finset (Fin n)) (g : Sym2 (Fin n) → ℝ) (hg : ∀ a, g s(a, a) = 0) :
    ∑ u ∈ W, ∑ v ∈ W, g s(u, v) = 2 * ∑ e ∈ pairsIn W, g e := by
  classical
  unfold pairsIn
  rw [Finset.sum_sym2_filter_not_isDiag]
  rw [← Finset.sum_product']
  have hsplit := Finset.sum_filter_add_sum_filter_not (W ×ˢ W : Finset (Fin n × Fin n))
    (fun p => p.1 < p.2) (fun p => g s(p.1, p.2))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((W ×ˢ W : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2))
    (fun p => p.2 < p.1) (fun p => g s(p.1, p.2))
  have hdiag0 : ∑ p ∈ ((W ×ˢ W : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => ¬ p.2 < p.1), g s(p.1, p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter] at hp
    have : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1.2)
    rw [this, hg]
  have hswap : ∑ p ∈ ((W ×ˢ W : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => p.2 < p.1), g s(p.1, p.2)
      = ∑ p ∈ (W ×ˢ W : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), g s(p.1, p.2) := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.2⟩
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, not_lt.mpr (le_of_lt hp.2)⟩, hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; simp [Sym2.eq_swap]
  have hoff : W.offDiag.filter (fun i => i.1 < i.2)
      = (W ×ˢ W : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, ne_of_lt h.2⟩, h.2⟩⟩
  rw [hoff, ← hsplit, ← hsplit2, hdiag0, hswap]
  ring

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (hL : 2 ≤ (S.image g).card) (δ : ℕ → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, g a = g b → d a b ≤ δ (g a))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, g a ≠ g b → δ (g a) + δ (g b) + lam ≤ d a b) :
    ∑ l ∈ S.image g, cutLP d (S.filter (fun v => g v = l)) + lam * (S.image g).card / 2 ≤
      cutLP d S := by
  classical
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => rw [hcmk]; exact hdn u v
  have hne : ∀ W : Finset (Fin n), ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e}).Nonempty := by
    intro W
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ W, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges W A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  -- one side: redirect the cross edges of `P` to a hub `p0 ∈ P`
  have side : ∀ (P Q : Finset (Fin n)) (p0 : Fin n) (δ : ℝ), Disjoint P Q → p0 ∈ P → Q.Nonempty →
      (∀ a ∈ P, ∀ b ∈ P, d a b ≤ δ) → ∀ x : Sym2 (Fin n) → ℝ, IsCutFeasible (P ∪ Q) x →
      cutLP d P ≤ ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * x e +
        δ * ∑ p ∈ P, ∑ q ∈ Q, x s(p, q) := by
    intro P Q p0 δ hPQ hp0 hQne hδ x hx
    have hδ0 : 0 ≤ δ := le_trans (hdn p0 p0) (hδ p0 hp0 p0 hp0)
    set X : Fin n → ℝ := fun p => ∑ q ∈ Q, x s(p, q) with hX
    have hX0 : ∀ p, 0 ≤ X p := fun p => Finset.sum_nonneg (fun q _ => hx.1 _)
    let R : Sym2 (Fin n) → ℝ := fun e => ∑ p ∈ P, (if e = s(p, p0) then X p else 0)
    let xP : Sym2 (Fin n) → ℝ := fun e => (if e ∈ pairsIn P then x e else 0) + R e
    have hR0 : ∀ e, 0 ≤ R e := fun e => Finset.sum_nonneg (fun p _ => by split_ifs; exact hX0 p; exact le_refl 0)
    have hRsum : ∀ C : Finset (Sym2 (Fin n)), ∑ e ∈ C, R e =
        ∑ p ∈ P, (if s(p, p0) ∈ C then X p else 0) := by
      intro C
      simp only [R]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_ite_eq']
    have hcutP : ∀ A, A ⊆ P → cutEdges P A ⊆ pairsIn P := by
      intro A hA e he
      unfold cutEdges at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_sdiff] at hab
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
      exact ⟨⟨hA hab.1, hab.2.1⟩, fun h => hab.2.2 (h ▸ hab.1)⟩
    have hfeas : IsCutFeasible P xP := by
      refine ⟨fun e => add_nonneg (by split_ifs; exact hx.1 e; exact le_refl 0) (hR0 e),
        fun A hA hAne hAP => ?_⟩
      have hxPcut : ∑ e ∈ cutEdges P A, xP e =
          ∑ e ∈ cutEdges P A, x e + ∑ p ∈ P, (if s(p, p0) ∈ cutEdges P A then X p else 0) := by
        simp only [xP]
        rw [Finset.sum_add_distrib, hRsum]
        congr 1
        exact Finset.sum_congr rfl (fun e he => if_pos (hcutP A hA he))
      rw [hxPcut]
      -- the cut A' of P ∪ Q
      obtain ⟨b, hbP, hbA⟩ : ∃ b ∈ P, b ∉ A := by
        by_contra h; push Not at h; exact hAP (Finset.Subset.antisymm hA h)
      obtain ⟨q0, hq0⟩ := hQne
      have hqP : ∀ q ∈ Q, q ∉ P := fun q hq hqP => Finset.disjoint_left.mp hPQ hqP hq
      set A' : Finset (Fin n) := if p0 ∈ A then A ∪ Q else A with hA'
      have hA'sub : A' ⊆ P ∪ Q := by
        simp only [hA']; split_ifs
        · exact Finset.union_subset_union hA (le_refl Q)
        · exact hA.trans Finset.subset_union_left
      have hA'ne : A'.Nonempty := by
        simp only [hA']; split_ifs
        · exact hAne.mono Finset.subset_union_left
        · exact hAne
      have hA'ne' : A' ≠ P ∪ Q := by
        simp only [hA']; split_ifs
        · intro h
          have : b ∈ A ∪ Q := h ▸ Finset.mem_union_left Q hbP
          rcases Finset.mem_union.mp this with h1 | h1
          · exact hbA h1
          · exact hqP b h1 hbP
        · intro h
          have : q0 ∈ A := h ▸ Finset.mem_union_right P hq0
          exact hqP q0 hq0 (hA this)
      have hc1 := hx.2 A' hA'sub hA'ne hA'ne'
      refine hc1.trans ?_
      -- split the cut of A' into P-internal and cross parts
      set C := cutEdges (P ∪ Q) A' with hC
      have hcross : C \ cutEdges P A ⊆
          ((P ×ˢ Q).filter (fun pq => s(pq.1, p0) ∈ cutEdges P A)).image (fun pq => s(pq.1, pq.2)) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        obtain ⟨heC, henot⟩ := he
        rw [hC] at heC
        unfold cutEdges at heC
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp heC
        simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_union] at hpq
        obtain ⟨hpA', hqU, hqA'⟩ := hpq
        by_cases h0 : p0 ∈ A
        · simp only [hA', if_pos h0, Finset.mem_union] at hpA' hqA'
          push Not at hqA'
          have hqP' : q ∈ P := by rcases hqU with h | h; exact h; exact absurd h hqA'.2
          rcases hpA' with hpA | hpQ
          · exfalso; apply henot; unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
              ⟨hpA, Finset.mem_sdiff.mpr ⟨hqP', hqA'.1⟩⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hqP', hpQ⟩, ?_⟩, Sym2.eq_swap⟩
            unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p0, q), Finset.mem_product.mpr
              ⟨h0, Finset.mem_sdiff.mpr ⟨hqP', hqA'.1⟩⟩, Sym2.eq_swap⟩
        · simp only [hA', if_neg h0] at hpA' hqA'
          rcases hqU with hqP' | hqQ
          · exfalso; apply henot; unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
              ⟨hpA', Finset.mem_sdiff.mpr ⟨hqP', hqA'⟩⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hA hpA', hqQ⟩, ?_⟩, rfl⟩
            unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, p0), Finset.mem_product.mpr
              ⟨hpA', Finset.mem_sdiff.mpr ⟨hp0, h0⟩⟩, rfl⟩
      have hsplit : ∑ e ∈ C, x e ≤ ∑ e ∈ cutEdges P A, x e + ∑ e ∈ C \ cutEdges P A, x e := by
        rw [← Finset.sum_inter_add_sum_sdiff C (cutEdges P A)]
        gcongr
        · exact fun e _ _ => hx.1 e
        · exact Finset.inter_subset_right
      refine hsplit.trans (add_le_add_right ?_ _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcross (fun e _ _ => hx.1 e)).trans ?_
      refine (Finset.sum_image_le_of_nonneg (fun e _ => hx.1 e)).trans (le_of_eq ?_)
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp [X]
    refine (csInf_le (hbdd P) ⟨xP, hfeas, rfl⟩).trans ?_
    have hcost : ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * xP e =
        ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * x e +
          ∑ p ∈ P, (if s(p, p0) ∈ pairsIn P then DoublingMST.edgeCost d s(p, p0) * X p else 0) := by
      simp only [xP, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl (fun e he => by rw [if_pos he])
      · simp only [R, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
    rw [hcost]
    refine add_le_add_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    split_ifs
    · rw [hcmk]; exact mul_le_mul_of_nonneg_right (hδ p hp p0 hp0) (hX0 p)
    · exact mul_nonneg hδ0 (hX0 p)
  refine le_csInf (hne _) ?_
  rintro t ⟨x, hx, rfl⟩
  set L := S.image g with hLdef
  set C : ℕ → Finset (Fin n) := fun l => S.filter (fun v => g v = l) with hCdef
  set X : ℕ → ℝ := fun l => ∑ p ∈ C l, ∑ q ∈ S \ C l, x s(p, q) with hXdef
  have hCS : ∀ l, C l ⊆ S := fun l => Finset.filter_subset _ _
  have hCne : ∀ l ∈ L, (C l).Nonempty := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hother : ∀ l ∈ L, ∃ v ∈ S, g v ≠ l := by
    intro l hl
    by_contra hh; push Not at hh
    have : L ⊆ {l} := by
      intro m hm
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_singleton.mpr (hh v hv)
    have := Finset.card_le_card this
    simp at this; omega
  have hQne : ∀ l ∈ L, (S \ C l).Nonempty := by
    intro l hl
    obtain ⟨v, hv, hvl⟩ := hother l hl
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h => hvl (Finset.mem_filter.mp h).2⟩⟩
  -- per-cluster redirect bound
  have hloc : ∀ l ∈ L, cutLP d (C l) ≤ ∑ e ∈ pairsIn (C l), DoublingMST.edgeCost d e * x e +
      δ l * X l := by
    intro l hl
    obtain ⟨p0, hp0⟩ := hCne l hl
    have hU : C l ∪ (S \ C l) = S := Finset.union_sdiff_of_subset (hCS l)
    have hx' : IsCutFeasible (C l ∪ (S \ C l)) x := by rw [hU]; exact hx
    refine side (C l) (S \ C l) p0 (δ l) Finset.disjoint_sdiff hp0 (hQne l hl) ?_ x hx'
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have := hdiam a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm)
    rwa [ha'.2] at this
  -- each cluster is crossed at least once
  have hX1 : ∀ l ∈ L, 1 ≤ X l := by
    intro l hl
    have hneS : C l ≠ S := by
      intro h
      obtain ⟨v, hv, hvl⟩ := hother l hl
      have : v ∈ C l := h ▸ hv
      exact hvl (Finset.mem_filter.mp this).2
    have hcut := hx.2 (C l) (hCS l) (hCne l hl) hneS
    refine hcut.trans ?_
    unfold cutEdges
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hx.1 e)).trans (le_of_eq ?_)
    rw [Finset.sum_product]
  -- ordered double sums
  set F : Fin n → Fin n → ℝ := fun p q => d p q * x s(p, q) with hF
  have hdsW : ∀ W : Finset (Fin n), ∑ p ∈ W, ∑ q ∈ W, F p q =
      2 * ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e := by
    intro W
    rw [← dsum_W W (fun e => DoublingMST.edgeCost d e * x e)
      (fun a => by rw [hcmk, (hd.1 a a).2 rfl, zero_mul])]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by rw [hcmk]))
  have hmaps : ∀ p ∈ S, g p ∈ L := fun p hp => Finset.mem_image_of_mem g hp
  have hfib : ∀ f : Fin n → ℝ, ∑ p ∈ S, f p = ∑ l ∈ L, ∑ p ∈ C l, f p := by
    intro f
    exact (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  have hsame : ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then F p q else 0) =
      ∑ l ∈ L, ∑ p ∈ C l, ∑ q ∈ C l, F p q := by
    rw [hfib]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p hp => ?_))
    have hpl := (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Finset.mem_filter, hCdef]; rw [hpl]; exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have hdiffX : ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else (δ (g p) + lam / 2) * x s(p, q)) =
      ∑ l ∈ L, (δ l + lam / 2) * X l := by
    rw [hfib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [hXdef, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpl := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ (fun q _ => by rw [hpl])
    ext q; simp only [Finset.mem_filter, Finset.mem_sdiff, hCdef]; rw [hpl]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.2.symm⟩, fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'.symm⟩⟩⟩
  have hdiffLB : 2 * ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else (δ (g p) + lam / 2) * x s(p, q)) ≤
      ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else F p q) := by
    have hsym : ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else (δ (g q) + lam / 2) * x s(p, q)) =
        ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else (δ (g p) + lam / 2) * x s(p, q)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      by_cases h : g q = g p
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]
    rw [two_mul]
    nth_rewrite 2 [← hsym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    by_cases h : g p = g q
    · simp [h]
    · rw [if_neg h, if_neg h, if_neg h, hF, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hx.1 _)
      linarith [hsep p hp q hq h]
  have htot : ∑ p ∈ S, ∑ q ∈ S, F p q = ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then F p q else 0) +
      ∑ p ∈ S, ∑ q ∈ S, (if g p = g q then 0 else F p q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs <;> ring
  have hloc2 : ∑ l ∈ L, ∑ p ∈ C l, ∑ q ∈ C l, F p q ≥
      ∑ l ∈ L, 2 * (cutLP d (C l) - δ l * X l) := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    rw [hdsW]
    linarith [hloc l hl]
  have hXsum : (L.card : ℝ) ≤ ∑ l ∈ L, X l := by
    have : (L.card : ℝ) = ∑ l ∈ L, (1 : ℝ) := by simp
    rw [this]; exact Finset.sum_le_sum hX1
  have hmain := hdsW S
  show ∑ l ∈ L, cutLP d (C l) + lam * L.card / 2 ≤ ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e
  have e1 : ∑ l ∈ L, 2 * (cutLP d (C l) - δ l * X l) =
      2 * ∑ l ∈ L, cutLP d (C l) - 2 * ∑ l ∈ L, δ l * X l := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  have e2 : ∑ l ∈ L, (δ l + lam / 2) * X l = ∑ l ∈ L, δ l * X l + lam / 2 * ∑ l ∈ L, X l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hlamX : lam * L.card ≤ lam * ∑ l ∈ L, X l := mul_le_mul_of_nonneg_left hXsum hlam
  linarith
