-- Prove2me | solution 1 for strictNewMaximumRecordHasLaterContactsImmediatelyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:58:36.052249+00:00
-- url     : https://prove2.me/submissions/6ab7acac-0b32-4a8c-8162-ae879b836a79

import Theorems.hex_7e.hex_d1.Thm_intermediateLevelFirstStrictPassageIsMaximumContactV1
import Theorems.hex_f6.hex_0d.Thm_Kyprianou_Ch05_unkilledStrictUpcrossing_eq_firstHittingTime
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- On any path satisfying the simultaneous post-passage regular germ,
each strict upward record has another maximum contact arbitrarily soon
to its right. In particular, the final contact before a flat interval
cannot itself be an unseen jump of the running maximum. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hG : ∀ c : ℚ,
      let τ := Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w
      τ ≠ ⊤ → ∀ d : ℚ, 0 < d →
        ∃ q : ℚ, 0 < q ∧ q < d ∧
          X (τ.untopD 0 + (q:ℝ).toNNReal) w ≥ X (τ.untopD 0) w) :
    ∀ t : NNReal, 0 < t → ∀ b : ℝ,
      (∀ a < t, runningMaximum X a w ≤ b) → b < runningMaximum X t w →
      ∀ u > t, ∃ v : NNReal, t < v ∧ v < u ∧ X v w = runningMaximum X v w := by
  classical
  intro t ht b hPre hRec u hu
  let M (v : NNReal) := runningMaximum X v w
  have hXM (v : NNReal) : X v w ≤ M v :=
    le_csSup (hB v) ⟨v,⟨zero_le,le_rfl⟩,rfl⟩
  have hXt : M t = X t w := by
    apply le_antisymm _ (hXM t)
    have hE : M t ≤ max b (X t w) := by
      apply csSup_le (show ((fun v => X v w) '' Icc 0 t).Nonempty from
        ⟨X t w,t,⟨zero_le,le_rfl⟩,rfl⟩)
      rintro _ ⟨v,hv,rfl⟩
      rcases hv.2.lt_or_eq with h | rfl
      · exact ((hXM v).trans (hPre v h)).trans (le_max_left _ _)
      · exact le_max_right _ _
    by_contra! hf
    exact (not_lt_of_ge hE) (max_lt hRec hf)
  obtain ⟨c,hbc,hcX⟩ := exists_rat_btwn (hRec.trans_le hXt.le)
  let death : Ω → WithTop NNReal := fun _ => ⊤
  have hS : Kyprianou.Ch05.strictUpcrossing X death (c:ℝ) w = (t:WithTop NNReal) := by
    unfold Kyprianou.Ch05.strictUpcrossing
    apply le_antisymm
    · apply sInf_le
      exact ⟨t,⟨ht,WithTop.coe_lt_top _,hcX⟩,rfl⟩
    · apply le_sInf
      rintro _ ⟨v,hv,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! hvt
      exact (not_lt_of_ge (((hXM v).trans (hPre v hvt)).trans hbc.le)) hv.2.2
  have hHit :
      Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w = (t:WithTop NNReal) := by
    rw [← Kyprianou.Ch05.unkilledStrictUpcrossing_eq_firstHittingTime
      X death (fun _ => rfl) (c:ℝ) w]
    exact hS
  have hGap : (0:ℝ) < (u:ℝ)-(t:ℝ) := sub_pos.mpr (by exact_mod_cast hu)
  obtain ⟨d,hd,hdu⟩ := exists_rat_btwn hGap
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have hh := hG c
  rw [hHit] at hh
  dsimp only at hh
  rw [WithTop.untopD_coe] at hh
  obtain ⟨q,hq,hqd,hqr⟩ := hh (ne_of_lt (WithTop.coe_lt_top t)) d hD
  let v := t+(q:ℝ).toNNReal
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqdR : (q:ℝ) < (d:ℝ) := by exact_mod_cast hqd
  have htv : t < v := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hqR)
  have hvu : v < u := by
    have h : (v:ℝ) = (t:ℝ)+(q:ℝ) := by
      rw [show v = t+(q:ℝ).toNNReal from rfl,NNReal.coe_add,Real.coe_toNNReal _ hqR.le]
    exact_mod_cast (show (v:ℝ) < (u:ℝ) by rw [h]; linarith)
  by_cases he : M t = M v
  · exact ⟨v,htv,hvu,le_antisymm (hXM v) (by change M v ≤ X v w; rw [← he,hXt]; exact hqr)⟩
  · have hMv : M t ≤ M v := by
      apply csSup_le_csSup (hB v) (show ((fun u => X u w) '' Icc 0 t).Nonempty from
        ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩)
      exact image_mono (Icc_subset_Icc_right htv.le)
    obtain ⟨z,htz,hzv⟩ := exists_between (lt_of_le_of_ne hMv he)
    obtain ⟨hta,hav,_,hC⟩ :=
      intermediateLevelFirstStrictPassageIsMaximumContactV1 X w hR hB t v z htz hzv
    exact ⟨_,hta,hav.trans_lt hvu,hC⟩
