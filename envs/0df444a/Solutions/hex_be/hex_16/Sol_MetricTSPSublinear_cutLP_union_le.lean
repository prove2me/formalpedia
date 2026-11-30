-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_union_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:25.394218+00:00
-- url     : https://prove2.me/submissions/c2e5663f-c3b1-4d6a-808d-a29a2fb014d5

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (s t : Fin n) (hs : s ∈ S) (ht : t ∈ T) :
    cutLP d (S ∪ T) ≤ cutLP d S + cutLP d T + d s t := by
  classical
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => exact le_min (hdn u v) (hdn v u)
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  set obj : Finset (Fin n) → (Sym2 (Fin n) → ℝ) → ℝ :=
    fun W x => ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e with hobj
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = obj W x} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  have hne : ∀ W : Finset (Fin n), ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = obj W x}).Nonempty := by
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
  have hK : ∀ W, cutLP d W = sInf {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = obj W x} := fun W => rfl
  have hpairs_mono : ∀ {A B : Finset (Fin n)}, A ⊆ B → pairsIn A ⊆ pairsIn B := by
    intro A B hAB e he
    simp only [pairsIn, Finset.mem_filter] at he ⊢
    exact ⟨Finset.sym2_mono hAB he.1, he.2⟩
  have hcut_sub : ∀ (W A : Finset (Fin n)), A ⊆ W → ∀ U : Finset (Fin n), W ⊆ U →
      ∀ B : Finset (Fin n), B ∩ W = A → cutEdges W A ⊆ cutEdges U B := by
    intro W A hAW U hWU B hBA e he
    unfold cutEdges at he ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_sdiff] at hab
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · have : a ∈ B ∩ W := by rw [hBA]; exact hab.1
      exact (Finset.mem_inter.mp this).1
    · refine Finset.mem_sdiff.mpr ⟨hWU hab.2.1, fun hbB => hab.2.2 ?_⟩
      rw [← hBA]; exact Finset.mem_inter.mpr ⟨hbB, hab.2.1⟩
  -- restriction keeps feasibility values on cuts of W
  have hcutPairs : ∀ (W A : Finset (Fin n)), A ⊆ W → cutEdges W A ⊆ pairsIn W := by
    intro W A hAW e he
    unfold cutEdges at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_sdiff] at hab
    simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
    exact ⟨⟨hAW hab.1, hab.2.1⟩, fun h => hab.2.2 (h ▸ hab.1)⟩
  have key : ∀ xS xT : Sym2 (Fin n) → ℝ, IsCutFeasible S xS → IsCutFeasible T xT →
      cutLP d (S ∪ T) ≤ obj S xS + obj T xT + d s t := by
    intro xS xT hS hT
    let rS : Sym2 (Fin n) → ℝ := fun e => if e ∈ pairsIn S then xS e else 0
    let rT : Sym2 (Fin n) → ℝ := fun e => if e ∈ pairsIn T then xT e else 0
    let ind : Sym2 (Fin n) → ℝ := fun e => if e = s(s, t) then 1 else 0
    let x : Sym2 (Fin n) → ℝ := fun e => rS e + rT e + ind e
    have hrS : ∀ e, 0 ≤ rS e := fun e => by simp only [rS]; split_ifs; exact hS.1 e; exact le_refl 0
    have hrT : ∀ e, 0 ≤ rT e := fun e => by simp only [rT]; split_ifs; exact hT.1 e; exact le_refl 0
    have hind : ∀ e, 0 ≤ ind e := fun e => by simp only [ind]; split_ifs <;> norm_num
    have hfeas : IsCutFeasible (S ∪ T) x := by
      refine ⟨fun e => by simp only [x]; linarith [hrS e, hrT e, hind e], fun A hA hAne hA' => ?_⟩
      have hge : ∀ C : Finset (Sym2 (Fin n)), ∀ (f : Sym2 (Fin n) → ℝ), (∀ e, f e ≤ x e) →
          C ⊆ cutEdges (S ∪ T) A → ∑ e ∈ C, f e ≤ ∑ e ∈ cutEdges (S ∪ T) A, x e := by
        intro C f hf hC
        exact (Finset.sum_le_sum (fun e _ => hf e)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hC (fun e _ _ => by simp only [x]; linarith [hrS e, hrT e, hind e]))
      by_cases h1 : (A ∩ S).Nonempty ∧ A ∩ S ≠ S
      · have hsub := hcut_sub S (A ∩ S) Finset.inter_subset_right (S ∪ T) Finset.subset_union_left A rfl
        have hc1 := hS.2 (A ∩ S) Finset.inter_subset_right h1.1 h1.2
        refine hc1.trans (le_of_eq_of_le ?_ (hge _ rS (fun e => by simp only [x]; linarith [hrT e, hind e]) hsub))
        refine Finset.sum_congr rfl (fun e he => ?_)
        exact (if_pos (hcutPairs S _ Finset.inter_subset_right he)).symm
      by_cases h2 : (A ∩ T).Nonempty ∧ A ∩ T ≠ T
      · have hsub := hcut_sub T (A ∩ T) Finset.inter_subset_right (S ∪ T) Finset.subset_union_right A rfl
        have hc2 := hT.2 (A ∩ T) Finset.inter_subset_right h2.1 h2.2
        refine hc2.trans (le_of_eq_of_le ?_ (hge _ rT (fun e => by simp only [x]; linarith [hrS e, hind e]) hsub))
        refine Finset.sum_congr rfl (fun e he => ?_)
        exact (if_pos (hcutPairs T _ Finset.inter_subset_right he)).symm
      -- A is a union of whole blocks
      have hS' : A ∩ S = ∅ ∨ A ∩ S = S := by
        rcases (A ∩ S).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · right; by_contra hh; exact h1 ⟨h, hh⟩
      have hT' : A ∩ T = ∅ ∨ A ∩ T = T := by
        rcases (A ∩ T).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · right; by_contra hh; exact h2 ⟨h, hh⟩
      have hsA : s ∈ A ↔ A ∩ S = S := by
        constructor
        · intro hsA; rcases hS' with h | h
          · exfalso; have : s ∈ A ∩ S := Finset.mem_inter.mpr ⟨hsA, hs⟩; rw [h] at this; simp at this
          · exact h
        · intro h; have : s ∈ A ∩ S := by rw [h]; exact hs
          exact (Finset.mem_inter.mp this).1
      have htA : t ∈ A ↔ A ∩ T = T := by
        constructor
        · intro htA; rcases hT' with h | h
          · exfalso; have : t ∈ A ∩ T := Finset.mem_inter.mpr ⟨htA, ht⟩; rw [h] at this; simp at this
          · exact h
        · intro h; have : t ∈ A ∩ T := by rw [h]; exact ht
          exact (Finset.mem_inter.mp this).1
      have hAeq : A = A ∩ S ∪ A ∩ T := by
        rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hA).symm
      have hcross : (s ∈ A ∧ t ∉ A) ∨ (t ∈ A ∧ s ∉ A) := by
        rcases hS' with h3 | h3 <;> rcases hT' with h4 | h4
        · exfalso; obtain ⟨a, ha⟩ := hAne; rw [hAeq, h3, h4] at ha; simp at ha
        · right; exact ⟨htA.mpr h4, fun h => by have hh := Finset.mem_inter.mpr ⟨h, hs⟩; rw [h3] at hh; simp at hh⟩
        · left; exact ⟨hsA.mpr h3, fun h => by have hh := Finset.mem_inter.mpr ⟨h, ht⟩; rw [h4] at hh; simp at hh⟩
        · exfalso; apply hA'; rw [hAeq, h3, h4]
      have hmem : s(s, t) ∈ cutEdges (S ∪ T) A := by
        unfold cutEdges
        rcases hcross with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr
            ⟨h5, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ht, h6⟩⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr
            ⟨h5, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hs, h6⟩⟩, Sym2.eq_swap⟩
      have := hge {s(s, t)} ind (fun e => by simp only [x]; linarith [hrS e, hrT e])
        (Finset.singleton_subset_iff.mpr hmem)
      simp only [Finset.sum_singleton, ind] at this
      exact this
    refine (csInf_le (hbdd _) ⟨x, hfeas, rfl⟩).trans ?_
    have hsplit : obj (S ∪ T) x = obj (S ∪ T) rS + obj (S ∪ T) rT + obj (S ∪ T) ind := by
      simp only [hobj, x, mul_add, Finset.sum_add_distrib]
    have hres : ∀ (W : Finset (Fin n)) (hW : W ⊆ S ∪ T) (y : Sym2 (Fin n) → ℝ),
        obj (S ∪ T) (fun e => if e ∈ pairsIn W then y e else 0) = obj W y := by
      intro W hW y
      simp only [hobj]
      rw [← Finset.sum_subset (hpairs_mono hW) (fun e _ he => by rw [if_neg he, mul_zero])]
      exact Finset.sum_congr rfl (fun e he => by rw [if_pos he])
    have hind_le : obj (S ∪ T) ind ≤ d s t := by
      simp only [hobj, ind, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs
      · rw [hcmk]
      · exact hdn s t
    rw [hsplit, hres S Finset.subset_union_left, hres T Finset.subset_union_right]
    linarith
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨a, ⟨xS, hxS, rfl⟩, haS⟩ := exists_lt_of_csInf_lt (hne S)
    (lt_add_of_pos_right (cutLP d S) (half_pos hε))
  obtain ⟨b, ⟨xT, hxT, rfl⟩, hbT⟩ := exists_lt_of_csInf_lt (hne T)
    (lt_add_of_pos_right (cutLP d T) (half_pos hε))
  have := key xS xT hxS hxT
  linarith
