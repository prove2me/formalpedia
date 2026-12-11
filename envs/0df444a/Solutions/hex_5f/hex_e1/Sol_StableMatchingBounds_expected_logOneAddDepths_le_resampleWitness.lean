-- Prove2me | solution 1 for StableMatchingBounds.expected_logOneAddDepths_le_resampleWitness
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:12:09.571731+00:00
-- url     : https://prove2.me/submissions/e913395f-cc6a-4936-b5dc-4623cca98529

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_5e.hex_2e.Thm_StableMatchingBounds_Cone_isUnrevealedAtDepth_iff_le_maxUnrevealedDepth
import Theorems.hex_71.hex_b1.Thm_StableMatchingBounds_integrable_logOneAddDepths

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

/-- `m` より後に公開される男性が増えると、最大未公開深度は小さくならない。 -/
private theorem Cone.maxUnrevealedDepth_le_of_revealedBefore
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U V : RevealPriority smp) (m : smp.Man)
    (h : ∀ v : smp.Man, v ≠ m → U.RevealedBefore m v → V.RevealedBefore m v) :
    Cone.maxUnrevealedDepth D dir U m ≤ Cone.maxUnrevealedDepth D dir V m := by
  let k := Cone.maxUnrevealedDepth D dir U m
  obtain ⟨S, hS, hLater⟩ :=
    (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m k).mpr le_rfl
  exact (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir V m k).mp
    ⟨S, hS, fun v hv => h v (fun heq => hv.2 (Set.mem_singleton_iff.mpr heq)) (hLater v hv)⟩

/-- `m` の優先度が同じなら、各優先度を上げても最大未公開深度は小さくならない。 -/
private theorem maxUnrevealedDepth_le_of_priority_le
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) {U V : RevealPriority smp} (hm : U m = V m)
    (h : ∀ w, U w ≤ V w) :
    Cone.maxUnrevealedDepth D dir U m ≤ Cone.maxUnrevealedDepth D dir V m := by
  apply Cone.maxUnrevealedDepth_le_of_revealedBefore D dir U V m
  intro w _ hw
  change V m < V w
  rw [← hm]
  exact hw.trans_le (h w)

/-- 固定した座標集合での優先度の置き換えは可測である。 -/
private theorem measurable_resampleOn {n : ℕ} {smp : SMP n} (S : Finset smp.Man) :
    Measurable (fun uv : RevealPriority smp × RevealPriority smp => uv.1.resampleOn S uv.2) := by
  apply measurable_pi_iff.mpr
  intro w
  by_cases hw : w ∈ S
  · simp only [RevealPriority.resampleOn, if_pos hw]
    exact (measurable_pi_apply w).comp measurable_snd
  · simp only [RevealPriority.resampleOn, if_neg hw]
    exact (measurable_pi_apply w).comp measurable_fst

/-- 後退・前進の深度が同時に増える組より、増減が逆の組の対数和が大きい。 -/
private theorem logDepth_cross_le {l₀ l₁ r₀ r₁ : ℕ}
    (hl : l₀ ≤ l₁) (hr : r₀ ≤ r₁) :
    Real.log (1 + (l₀ : ℝ) + (r₀ : ℝ)) + Real.log (1 + (l₁ : ℝ) + (r₁ : ℝ)) ≤
      Real.log (1 + (l₀ : ℝ) + (r₁ : ℝ)) + Real.log (1 + (l₁ : ℝ) + (r₀ : ℝ)) := by
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have hl' : (l₀ : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl
  have hr' : (r₀ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hr')]

/-- 固定優先度の分布を構成する各座標は確率測度である。 -/
private theorem isProbabilityMeasure_fixedCoordinate
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) (v : smp.Man) :
    IsProbabilityMeasure (if v = m then Measure.dirac x
      else (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  split
  · infer_instance
  · constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp

/-- 2つの独立標本の1座標を交換する可測同値は積測度を保存する。 -/
private theorem exists_measurePreserving_swapPriorityAt
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) (v : smp.Man) :
    let μ := revealPriorityMeasureWithFixed m x
    ∃ e : (RevealPriority smp × RevealPriority smp) ≃ᵐ
        (RevealPriority smp × RevealPriority smp),
      MeasurePreserving e (μ.prod μ) (μ.prod μ) ∧
        ∀ uv w, (e uv).1 w = (if w = v then uv.2 w else uv.1 w) ∧
          (e uv).2 w = (if w = v then uv.1 w else uv.2 w) := by
  classical
  let ν (w : smp.Man) : Measure ℝ :=
    if w = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI (w : smp.Man) : IsProbabilityMeasure (ν w) := isProbabilityMeasure_fixedCoordinate m x w
  let unpair := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ smp.Man
  let exchange (w : smp.Man) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    if w = v then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  let swapAt := MeasurableEquiv.piCongrRight exchange
  let e := unpair.symm.trans (swapAt.trans unpair)
  refine ⟨e, ?_, ?_⟩
  · have hPair := measurePreserving_arrowProdEquivProdArrow ℝ ℝ smp.Man ν ν
    have hExchange (w : smp.Man) :
        MeasurePreserving (exchange w) ((ν w).prod (ν w)) ((ν w).prod (ν w)) := by
      by_cases hw : w = v
      · simp only [exchange, if_pos hw]
        exact Measure.measurePreserving_swap
      · simp only [exchange, if_neg hw]
        exact MeasurePreserving.id ((ν w).prod (ν w))
    have hSwapAt : MeasurePreserving swapAt
        (Measure.pi fun w => (ν w).prod (ν w))
        (Measure.pi fun w => (ν w).prod (ν w)) :=
      measurePreserving_pi _ _ hExchange
    exact hPair.comp (hSwapAt.comp (MeasurePreserving.symm unpair hPair))
  · intro uv w
    change (exchange w (uv.1 w, uv.2 w)).1 = _ ∧ (exchange w (uv.1 w, uv.2 w)).2 = _
    by_cases hw : w = v
    · simp only [exchange, if_pos hw]
      exact ⟨rfl, rfl⟩
    · simp [exchange, hw]

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) (x : ℝ)
    (S : Finset smp.Man) (v : smp.Man) (hvS : v ∉ S) (hvm : v ≠ m) :
    let μ := revealPriorityMeasureWithFixed m x
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 (uv.1.resampleOn S uv.2) m] ≤
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 (uv.1.resampleOn (insert v S) uv.2) m] := by
  let μ := revealPriorityMeasureWithFixed m x
  let old (uv : RevealPriority smp × RevealPriority smp) := uv.1.resampleOn S uv.2
  let new (uv : RevealPriority smp × RevealPriority smp) := uv.1.resampleOn (insert v S) uv.2
  let f (uv : RevealPriority smp × RevealPriority smp) := Cone.logOneAddDepths D uv.1 (old uv) m
  let g (uv : RevealPriority smp × RevealPriority smp) := Cone.logOneAddDepths D uv.1 (new uv) m
  change (∫ uv, f uv ∂(μ.prod μ)) ≤ (∫ uv, g uv ∂(μ.prod μ))
  obtain ⟨e, hPreserve, hE⟩ := exists_measurePreserving_swapPriorityAt m x v
  have hInvolutive (uv : RevealPriority smp × RevealPriority smp) : e (e uv) = uv := by
    apply Prod.ext
    · funext w
      rw [(hE (e uv) w).1, (hE uv w).1, (hE uv w).2]
      by_cases hw : w = v <;> simp [hw]
    · funext w
      rw [(hE (e uv) w).2, (hE uv w).1, (hE uv w).2]
      by_cases hw : w = v <;> simp [hw]
  have hOldSwap (uv : RevealPriority smp × RevealPriority smp) (w : smp.Man) :
      old (e uv) w = (if w = v then uv.2 w else old uv w) := by
    by_cases hw : w = v
    · subst w
      simp [old, RevealPriority.resampleOn, hvS, (hE uv v).1]
    · simp [old, RevealPriority.resampleOn, hw, (hE uv w).1, (hE uv w).2]
  have hNew (uv : RevealPriority smp × RevealPriority smp) : new uv = old (e uv) := by
    funext w
    rw [hOldSwap]
    by_cases hw : w = v
    · subst w
      simp [new, RevealPriority.resampleOn]
    · simp [new, old, RevealPriority.resampleOn, hw]
  have hAscending (uv : RevealPriority smp × RevealPriority smp) (hv : uv.1 v ≤ uv.2 v) :
      f uv + f (e uv) ≤ g uv + g (e uv) := by
    have hLeft :
        Cone.maxUnrevealedDepth D .backward uv.1 m ≤
          Cone.maxUnrevealedDepth D .backward (e uv).1 m := by
      apply maxUnrevealedDepth_le_of_priority_le D .backward m
      · rw [(hE uv m).1, if_neg hvm.symm]
      · intro w
        rw [(hE uv w).1]
        by_cases hw : w = v
        · simpa [hw] using hv
        · simp [hw]
    have hRight :
        Cone.maxUnrevealedDepth D .forward (old uv) m ≤
          Cone.maxUnrevealedDepth D .forward (old (e uv)) m := by
      apply maxUnrevealedDepth_le_of_priority_le D .forward m
      · rw [hOldSwap, if_neg hvm.symm]
      · intro w
        rw [hOldSwap]
        by_cases hw : w = v
        · simpa [old, RevealPriority.resampleOn, hw, hvS] using hv
        · simp [hw]
    simpa only [f, g, hNew, hInvolutive, Cone.logOneAddDepths] using logDepth_cross_le hLeft hRight
  have hPointwise (uv : RevealPriority smp × RevealPriority smp) :
      f uv + f (e uv) ≤ g uv + g (e uv) := by
    rcases le_total (uv.1 v) (uv.2 v) with h | h
    · exact hAscending uv h
    · have hSwap : (e uv).1 v ≤ (e uv).2 v := by
        simp only [(hE uv v).1, (hE uv v).2, if_pos rfl, if_true]
        exact h
      have hReverse := hAscending (e uv) hSwap
      rw [hInvolutive, add_comm (f (e uv)), add_comm (g (e uv))] at hReverse
      exact hReverse
  have hf : Integrable f (μ.prod μ) :=
    integrable_logOneAddDepths (μ.prod μ) D m measurable_fst (measurable_resampleOn S)
  have hg : Integrable g (μ.prod μ) :=
    integrable_logOneAddDepths (μ.prod μ) D m measurable_fst (measurable_resampleOn (insert v S))
  have hfSwap : Integrable (fun uv => f (e uv)) (μ.prod μ) :=
    (hPreserve.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hgSwap : Integrable (fun uv => g (e uv)) (μ.prod μ) :=
    (hPreserve.integrable_comp_emb e.measurableEmbedding).mpr hg
  have hIntegral := integral_mono_ae (hf.add hfSwap) (hg.add hgSwap)
    (Filter.Eventually.of_forall hPointwise)
  change (∫ uv, f uv + f (e uv) ∂(μ.prod μ)) ≤
    (∫ uv, g uv + g (e uv) ∂(μ.prod μ)) at hIntegral
  rw [integral_add hf hfSwap, integral_add hg hgSwap,
    hPreserve.integral_comp' f, hPreserve.integral_comp' g] at hIntegral
  linarith
