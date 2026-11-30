-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:02:11.092888+00:00
-- url     : https://prove2.me/submissions/6156a56b-0b08-4847-af03-5e12c65c049f

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) :
    ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧ (∀ e, x e ≤ 1) ∧
      cutLP d S = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e := by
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
  set obj : (Sym2 (Fin n) → ℝ) → ℝ := fun x => ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e
    with hobj
  set F : Set (Sym2 (Fin n) → ℝ) := {x | IsCutFeasible S x ∧ ∀ e, x e ≤ 1} with hF
  have hone : (fun _ => (1 : ℝ)) ∈ F := by
    refine ⟨⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, fun _ => le_refl 1⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  -- F is compact
  have hclosed : IsClosed F := by
    have h1 : IsClosed {x : Sym2 (Fin n) → ℝ | ∀ e, 0 ≤ x e} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
    have h2 : IsClosed {x : Sym2 (Fin n) → ℝ | ∀ A ⊆ S, A.Nonempty → A ≠ S →
        1 ≤ ∑ e ∈ cutEdges S A, x e} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun A => isClosed_iInter (fun _ => isClosed_iInter
        (fun _ => isClosed_iInter (fun _ => isClosed_le continuous_const ?_))))
      exact continuous_finsetSum _ (fun e _ => continuous_apply e)
    have h3 : IsClosed {x : Sym2 (Fin n) → ℝ | ∀ e, x e ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun e => isClosed_le (continuous_apply e) continuous_const)
    have : F = {x : Sym2 (Fin n) → ℝ | ∀ e, 0 ≤ x e} ∩ {x | ∀ A ⊆ S, A.Nonempty → A ≠ S →
        1 ≤ ∑ e ∈ cutEdges S A, x e} ∩ {x | ∀ e, x e ≤ 1} := by
      ext x; simp only [hF, IsCutFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact (h1.inter h2).inter h3
  have hbounded : Bornology.IsBounded F := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro e
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1.1 e], hx.2 e⟩
  have hcompact : IsCompact F := Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hcont : Continuous obj :=
    continuous_finsetSum _ (fun e _ => continuous_const.mul (continuous_apply e))
  obtain ⟨x0, hx0F, hmin⟩ := hcompact.exists_isMinOn ⟨_, hone⟩ hcont.continuousOn
  refine ⟨x0, hx0F.1, hx0F.2, ?_⟩
  have hbdd : BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧ t = obj x} := by
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  apply le_antisymm
  · exact csInf_le hbdd ⟨x0, hx0F.1, rfl⟩
  · refine le_csInf ⟨_, ⟨_, hone.1, rfl⟩⟩ ?_
    rintro t ⟨x, hx, rfl⟩
    -- truncate x at 1
    set z : Sym2 (Fin n) → ℝ := fun e => min (x e) 1 with hz
    have hzF : z ∈ F := by
      refine ⟨⟨fun e => le_min (hx.1 e) zero_le_one, fun A hA hAne hA' => ?_⟩, fun e => min_le_right _ _⟩
      by_cases hall : ∀ e ∈ cutEdges S A, x e ≤ 1
      · have := hx.2 A hA hAne hA'
        refine this.trans (le_of_eq (Finset.sum_congr rfl (fun e he => ?_)))
        simp only [hz]; rw [min_eq_left (hall e he)]
      · push Not at hall
        obtain ⟨e, he, hgt⟩ := hall
        have : z e = 1 := by simp only [hz]; rw [min_eq_right hgt.le]
        rw [← this]
        exact Finset.single_le_sum (fun e' _ => le_min (hx.1 e') zero_le_one) he
    have h1 := hmin hzF
    simp only [Set.mem_ofPred_eq] at h1
    refine h1.trans (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_ (hc e)))
    exact min_le_left _ _
