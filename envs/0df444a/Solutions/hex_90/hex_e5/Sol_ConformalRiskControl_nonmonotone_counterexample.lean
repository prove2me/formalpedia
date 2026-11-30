-- Prove2me | solution 1 for ConformalRiskControl.nonmonotone_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:31:21.671716+00:00
-- url     : https://prove2.me/submissions/dd44e149-7185-4b0c-84a6-90236375e8c1

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution (n : ℕ) (hn : 0 < n) (B α ε : ℝ)
    (hα₁ : B / (n + 1) < α) (hα₂ : α < B) (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L : Fin (n + 1) → Ω → ℝ → ℝ),
      IsExchangeable P (Set.Icc 0 1) L ∧
      (∀ i ω, IsRightContOn (Set.Icc 0 1) (L i ω)) ∧
      (∀ i ω, LossBounds (Set.Icc 0 1) B α (L i ω) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L i ω x) ∧
      (∃ i ω, ¬ AntitoneOn (L i ω) (Set.Icc 0 1)) ∧
      Measurable (fun ω =>
        L (Fin.last n) ω (lhat (Set.Icc 0 1) B α (fun i : Fin n => L i.castSucc ω))) ∧
      ((B - ε : ℝ) : EReal) ≤
        upperExp P B (fun ω =>
          L (Fin.last n) ω (lhat (Set.Icc 0 1) B α (fun i : Fin n => L i.castSucc ω))) := by
  classical
  let I := Fin (n+1)
  let Ω := Equiv.Perm I
  letI : MeasurableSpace Ω := ⊤
  let P : Measure Ω := ProbabilityTheory.uniformOn Set.univ
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let c := (((n:ℝ)+1)*α-B)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : c * n = ((n:ℝ)+1)*α-B := div_mul_cancel₀ _ hn'.ne'
  have hc0 : 0 ≤ c := by
    apply div_nonneg _ hn'.le
    have := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hα₁
    linarith
  have hca : c < α := by
    apply (div_lt_iff₀ hn').2
    linarith
  let p (i : I) : ℝ := (i.val : ℝ)/(n+1)
  let q (i : I) : ℝ := ((i.val : ℝ)+1)/(n+1)
  let L (i : I) (s : Ω) (x : ℝ) := if x ∈ Set.Ico (p (s i)) (q (s i)) then B else c
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hpq (i : I) : p i < q i := (div_lt_div_iff_of_pos_right hd).2 (by linarith)
  have hq (i : I) : q i ≤ 1 := by
    apply (div_le_iff₀ hd).2
    have ht : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have : (i.val:ℝ) ≤ n := by exact_mod_cast ht
    linarith
  have hp (i : I) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (hpq i).le.trans (hq i)⟩
  have hsep {i j : I} (h : i < j) : q i ≤ p j := by
    apply (div_le_div_iff_of_pos_right hd).2
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hunique {i j : I} {x : ℝ} (hi : x ∈ Set.Ico (p i) (q i))
      (hj : x ∈ Set.Ico (p j) (q j)) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hi.2.trans_le (hsep h)).not_ge hj.1)
    · exact h
    · exact False.elim ((hj.2.trans_le (hsep h)).not_ge hi.1)
  have hcover {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
      ∃ j : I, x ∈ Set.Ico (p j) (q j) := by
    let t := x*((n:ℝ)+1)
    have ht : 0 ≤ t := mul_nonneg hx hd.le
    have hj : ⌊t⌋₊ < n+1 := (Nat.floor_lt ht).2 (by push_cast; dsimp [t]; nlinarith)
    exact ⟨⟨_,hj⟩, (div_le_iff₀ hd).2 (Nat.floor_le ht), (lt_div_iff₀ hd).2 (Nat.lt_floor_add_one _)⟩
  have hselect (s : Ω) :
      lhat (Set.Icc 0 1) B α (fun i : Fin n => L i.castSucc s) = p (s (Fin.last n)) := by
    let j := s (Fin.last n)
    let S := {x ∈ Set.Icc (0:ℝ) 1 | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc s) x+B/(n+1) ≤ α}
    have crit (x : ℝ) : (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc s) x+B/(n+1) ≤ α ↔
        (∑ i : Fin n, L i.castSucc s x) ≤ n*c := by
      unfold empRisk
      field_simp [hn'.ne', hd.ne']
      constructor <;> intro h <;> nlinarith
    have hmem : p j ∈ S := by
      refine ⟨hp _, (crit _).2 ?_⟩
      have he (i : Fin n) : L i.castSucc s (p j) = c := by
        apply if_neg
        intro h
        exact Fin.castSucc_ne_last i (s.injective (hunique h ⟨le_rfl,hpq j⟩))
      simp [he]
    change infOrMax _ S = _
    rw [infOrMax, if_pos ⟨_, hmem⟩]
    apply le_antisymm (csInf_le (show BddBelow S from ⟨0,fun x hx => hx.1.1⟩) hmem)
    apply le_csInf ⟨_,hmem⟩
    intro x hx
    by_contra! h
    obtain ⟨v,hv⟩ := hcover hx.1.1 (h.trans_le (hp j).2)
    have hvj : v ≠ j := by rintro rfl; exact h.not_ge hv.1
    let u := s.symm v
    have hu : u ≠ Fin.last n := by intro e; apply hvj; change v = s (Fin.last n); rw [← e]; exact (s.apply_symm_apply v).symm
    let i := u.castPred hu
    have he : L i.castSucc s x = B := by
      apply if_pos
      simpa only [i, Fin.castSucc_castPred, u, s.apply_symm_apply] using hv
    have hlt : (∑ _i : Fin n, c) < ∑ k : Fin n, L k.castSucc s x := by
      apply Finset.sum_lt_sum
      · intro k _
        dsimp [L]; split <;> linarith
      · exact ⟨i, Finset.mem_univ _, he ▸ hca.trans hα₂⟩
    have := (crit x).1 hx.2
    simp at hlt
    linarith
  refine ⟨Ω, inferInstance, P, inferInstance, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ => measurable_of_countable _, fun σ => ?_⟩
    let e : Ω ≃ Ω := Equiv.mulRight (σ : Equiv.Perm I)
    have hm : P.map e = P := by
      ext A hA
      rw [Measure.map_apply (measurable_of_countable _) hA]
      simp [P, uniformOn_univ, Measure.count_apply, hA, hA.preimage (measurable_of_countable e), Set.encard_preimage_of_bijective e.bijective]
    let F := fun (s : Ω) (i : I) (x : Set.Icc (0:ℝ) 1) => L i s x
    change P.map (F ∘ e) = P.map F
    rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hm]
  · intro i s x hx
    apply ContinuousWithinAt.mono _ Set.inter_subset_right
    by_cases hl : x < p (s i)
    · apply (continuousWithinAt_const (b := c)).congr_of_eventuallyEq
      · filter_upwards [Ico_mem_nhdsGE hl] with y hy
        exact if_neg (fun h => hy.2.not_ge h.1)
      · exact if_neg (fun h => hl.not_ge h.1)
    by_cases hr : x < q (s i)
    · apply (continuousWithinAt_const (b := B)).congr_of_eventuallyEq
      · filter_upwards [Ico_mem_nhdsGE hr] with y hy
        exact if_pos ⟨(le_of_not_gt hl).trans hy.1, hy.2⟩
      · exact if_pos ⟨le_of_not_gt hl, hr⟩
    · apply (continuousWithinAt_const (b := c)).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact if_neg (fun h => (le_of_not_gt hr |>.trans hy).not_gt h.2)
      · exact if_neg (fun h => hr h.2)
  · intro i s
    refine ⟨⟨fun x _ => ?_, ?_⟩, fun x _ => ?_⟩
    · dsimp [L]; split <;> linarith
    · rw [show sSup (Set.Icc (0:ℝ) 1) = 1 by simp]
      exact (if_neg (fun h => (hq (s i)).not_gt h.2)).le.trans hca.le
    · dsimp [L]; split <;> linarith
  · let i : I := ⟨1, by omega⟩
    refine ⟨i,1,fun ha => ?_⟩
    have hi : 0 < p i := by dsimp [p,i]; positivity
    have H := ha (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (hp i) hi.le
    change (if p i ∈ Set.Ico (p i) (q i) then B else c) ≤ (if 0 ∈ Set.Ico (p i) (q i) then B else c) at H
    rw [if_pos ⟨le_rfl,hpq i⟩, if_neg (fun h => hi.not_ge h.1)] at H
    linarith
  · exact measurable_of_countable _
  · have he (s : Ω) : L (Fin.last n) s (lhat (Set.Icc 0 1) B α (fun i : Fin n => L i.castSucc s)) = B := by
      rw [hselect]; exact if_pos ⟨le_rfl,hpq _⟩
    simpa [upperExp, he, ← EReal.coe_sub] using (show B - ε ≤ B by linarith)

end ConformalRiskControl
