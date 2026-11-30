-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:51.767888+00:00
-- url     : https://prove2.me/submissions/5fb3a2ac-2995-47d7-a09e-7f7cc6f43df5

import Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cutLP d {a, b, c} = (d a b + d b c + d c a) / 2 := by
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
  set S : Finset (Fin n) := {a, b, c} with hSdef
  apply le_antisymm
  · -- upper bound: half the triangle tour
    have h := cutLP_le_half_cycle d hd S 3 ![a, b, c] (by
      intro v
      simp only [hSdef, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ,
        Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (h | h | h | h)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
        · exact h.elim)
    have h0 : finRotate 3 0 = 1 := by decide
    have h1 : finRotate 3 1 = 2 := by decide
    have h2 : finRotate 3 2 = 0 := by decide
    rw [Fin.sum_univ_three, h0, h1, h2] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    linarith
  · -- lower bound: singleton cuts with dual weights y_a, y_b, y_c
    have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
        t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e}).Nonempty := by
      refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
      obtain ⟨u, hu⟩ := hAne
      obtain ⟨w, hw, hwA⟩ : ∃ w ∈ S, w ∉ A := by
        by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
      have hmem : s(u, w) ∈ cutEdges S A := by
        unfold cutEdges
        exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_product.mpr
          ⟨hu, Finset.mem_sdiff.mpr ⟨hw, hwA⟩⟩, rfl⟩
      exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
    refine le_csInf hne ?_
    rintro t ⟨x, hx, rfl⟩
    have haS : a ∈ S := by simp [hSdef]
    have hbS : b ∈ S := by simp [hSdef]
    have hcS : c ∈ S := by simp [hSdef]
    have hpS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ pairsIn S := by
      intro u hu v hv huv
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
      exact ⟨⟨hu, hv⟩, huv⟩
    have hne1 : s(a, b) ≠ s(a, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbc h
      · exact hac h
    have hne2 : s(a, b) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab h
      · exact hac h
    have hne3 : s(a, c) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hab h
      · exact hbc h.symm
    have hobj : d a b * x s(a, b) + d a c * x s(a, c) + d b c * x s(b, c) ≤
        ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e := by
      have hsub : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) ⊆ pairsIn S := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hpS a haS b hbS hab
        · exact hpS a haS c hcS hac
        · exact hpS b hbS c hcS hbc
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => mul_nonneg (by induction e with | _ u v => rw [hcmk]; exact hdn u v) (hx.1 e)))
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton, hcmk, hcmk, hcmk]
      ring
    -- singleton cut at w: x(δ{w}) ≤ sum over the two edges at w
    have hcutw : ∀ w ∈ S, ∀ u v : Fin n, u ≠ v →
        (∀ z ∈ S, z ≠ w → z = u ∨ z = v) →
        1 ≤ x s(w, u) + x s(w, v) := by
      intro w hw u v huv hz
      have hsub : ({w} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hw
      have hneS : ({w} : Finset (Fin n)) ≠ S := by
        intro h
        have ha' : a ∈ ({w} : Finset (Fin n)) := by rw [h]; exact haS
        have hb' : b ∈ ({w} : Finset (Fin n)) := by rw [h]; exact hbS
        rw [Finset.mem_singleton] at ha' hb'
        exact hab (ha'.trans hb'.symm)
      have hc := hx.2 {w} hsub (Finset.singleton_nonempty w) hneS
      refine hc.trans ?_
      have hsub2 : cutEdges S {w} ⊆ {s(w, u), s(w, v)} := by
        intro e he
        unfold cutEdges at he
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at hpq
        obtain ⟨rfl, hq, hqw⟩ := hpq
        rcases hz q hq hqw with rfl | rfl <;> simp
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun e _ _ => hx.1 e)).trans (le_of_eq ?_)
      have : s(w, u) ≠ s(w, v) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact huv h
        · exact huv (h2.trans h1)
      rw [Finset.sum_insert (by simp [this]), Finset.sum_singleton]
    have hS3 : ∀ z ∈ S, z = a ∨ z = b ∨ z = c := by
      intro z hz; simpa [hSdef] using hz
    have ca := hcutw a haS b c hbc (fun z hz hza => by rcases hS3 z hz with h | h | h <;> simp_all)
    have cb := hcutw b hbS a c hac (fun z hz hzb => by rcases hS3 z hz with h | h | h <;> simp_all)
    have cc := hcutw c hcS a b hab (fun z hz hzc => by rcases hS3 z hz with h | h | h <;> simp_all)
    rw [Sym2.eq_swap (a := b) (b := a)] at cb
    rw [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := c) (b := b)] at cc
    -- dual weights
    have ya : 0 ≤ d a b + d a c - d b c := by have := hd.2.2 b a c; rw [hd.2.1 b a] at this; linarith
    have yb : 0 ≤ d a b + d b c - d a c := by have := hd.2.2 a b c; linarith
    have yc : 0 ≤ d a c + d b c - d a b := by have := hd.2.2 a c b; rw [hd.2.1 c b] at this; linarith
    have hca : d c a = d a c := hd.2.1 c a
    rw [hca]
    nlinarith [mul_le_mul_of_nonneg_left ca ya, mul_le_mul_of_nonneg_left cb yb,
      mul_le_mul_of_nonneg_left cc yc]
