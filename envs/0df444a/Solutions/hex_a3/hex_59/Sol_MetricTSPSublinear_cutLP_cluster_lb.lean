-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_cluster_lb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:41.968733+00:00
-- url     : https://prove2.me/submissions/9463a01b-620f-40b6-adc6-a90497002f3e

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (hL : 2 ≤ (S.image g).card) (D : ℝ) (hD : 0 ≤ D)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, g u ≠ g v → D ≤ d u v) :
    ((S.image g).card : ℝ) * D ≤ 2 * cutLP d S := by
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
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  set L := S.image g with hLdef
  -- "e touches cluster l"
  let P : ℕ → Sym2 (Fin n) → Prop := fun l e => ∃ v ∈ e, g v = l
  have hdiv : 0 ≤ 2 * cutLP d S - (L.card : ℝ) * D := by
    have : (L.card : ℝ) / 2 * D ≤ cutLP d S := by
      refine le_csInf hne ?_
      rintro t ⟨x, hx, rfl⟩
      set y : Sym2 (Fin n) → ℝ := fun e => DoublingMST.edgeCost d e * x e with hy
      have hy0 : ∀ e, 0 ≤ y e := fun e => mul_nonneg (hc e) (hx.1 e)
      have h1 : ∀ l ∈ L, D ≤ ∑ e ∈ (pairsIn S).filter (fun e => P l e), y e := by
        intro l hl
        set A := S.filter (fun v => g v = l) with hA
        have hAS : A ⊆ S := Finset.filter_subset _ _
        have hAne : A.Nonempty := by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        have hAS' : A ≠ S := by
          intro h
          obtain ⟨l', hl', hne'⟩ : ∃ l' ∈ L, l' ≠ l := by
            by_contra hh; push Not at hh
            have : L ⊆ {l} := fun m hm => Finset.mem_singleton.mpr (hh m hm)
            have := Finset.card_le_card this
            simp at this; omega
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl'
          rw [← h] at hw
          exact hne' (Finset.mem_filter.mp hw).2
        have hcut := hx.2 A hAS hAne hAS'
        have hcsub : cutEdges S A ⊆ (pairsIn S).filter (fun e => P l e) := by
          intro e he
          unfold cutEdges at he
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
          simp only [Finset.mem_product, Finset.mem_sdiff, hA, Finset.mem_filter] at hab
          simp only [Finset.mem_filter, pairsIn, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
          refine ⟨⟨⟨hab.1.1, hab.2.1⟩, fun h => ?_⟩, ⟨a, Sym2.mem_mk_left a b, hab.1.2⟩⟩
          subst h; exact hab.2.2 ⟨hab.2.1, hab.1.2⟩
        have hge : ∀ e ∈ cutEdges S A, D * x e ≤ y e := by
          intro e he
          unfold cutEdges at he
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
          simp only [Finset.mem_product, Finset.mem_sdiff, hA, Finset.mem_filter] at hab
          simp only [hy]
          rw [hcmk]
          refine mul_le_mul_of_nonneg_right (hsep a hab.1.1 b hab.2.1 ?_) (hx.1 _)
          intro h; exact hab.2.2 ⟨hab.2.1, h ▸ hab.1.2⟩
        calc D = D * 1 := (mul_one _).symm
          _ ≤ D * ∑ e ∈ cutEdges S A, x e := mul_le_mul_of_nonneg_left hcut hD
          _ = ∑ e ∈ cutEdges S A, D * x e := Finset.mul_sum _ _ _
          _ ≤ ∑ e ∈ cutEdges S A, y e := Finset.sum_le_sum hge
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcsub (fun e _ _ => hy0 e)
      have h2 : (L.card : ℝ) * D ≤ ∑ l ∈ L, ∑ e ∈ (pairsIn S).filter (fun e => P l e), y e := by
        have : (L.card : ℝ) * D = ∑ l ∈ L, D := by simp
        rw [this]; exact Finset.sum_le_sum h1
      have h3 : ∑ l ∈ L, ∑ e ∈ (pairsIn S).filter (fun e => P l e), y e =
          ∑ e ∈ pairsIn S, ∑ l ∈ L, (if P l e then y e else 0) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      have h4 : ∀ e ∈ pairsIn S, ∑ l ∈ L, (if P l e then y e else 0) ≤ 2 * y e := by
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (L.filter (fun l => P l e)).card ≤ 2 := by
          induction e with
          | _ a b =>
            calc (L.filter (fun l => P l s(a, b))).card ≤ ({g a, g b} : Finset ℕ).card := by
                  apply Finset.card_le_card
                  intro l hl
                  simp only [Finset.mem_filter, P, Sym2.mem_iff] at hl
                  obtain ⟨_, v, hv, rfl⟩ := hl
                  rcases hv with rfl | rfl <;> simp
              _ ≤ 2 := Finset.card_le_two
        have : ((L.filter (fun l => P l e)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right this (hy0 e)
      have h5 := Finset.sum_le_sum h4
      rw [← Finset.mul_sum] at h5
      show (L.card : ℝ) / 2 * D ≤ ∑ e ∈ pairsIn S, y e
      nlinarith
    linarith
  linarith
