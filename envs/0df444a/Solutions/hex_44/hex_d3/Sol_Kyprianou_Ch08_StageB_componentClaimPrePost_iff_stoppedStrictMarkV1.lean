-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentClaimPrePost_iff_stoppedStrictMarkV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:50:33.036623+00:00
-- url     : https://prove2.me/submissions/e596acfb-8af3-463e-9d00-c93d9113c1ad

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_6d.hex_31.Thm_Kyprianou_Ch08_StageB_leftReserveNonnegativeBeforeStrictLowerPassageV1
import Theorems.hex_3a.hex_f8.Thm_Kyprianou_Ch08_StageB_preAtPassage_eq_of_positiveLeftLimitV1
import Theorems.hex_a8.hex_4b.Thm_Kyprianou_Ch08_StageB_competingReserveLeftLimitAndUniqueJumpV1
import Theorems.hex_a4.hex_aa.Thm_Kyprianou_Ch08_StageB_competingReserveRightContinuousV1
import Theorems.hex_02.hex_17.Thm_Kyprianou_Ch08_StageB_p2m810_finite_lower_crossing_value
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (w : Ω)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    (ComponentClaimPrePost n C i x A w ↔
      ∃ t : ℝ≥0, 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ∧ Z t ≠ 0 ∧
        L t + Z t < 0 ∧ (L t,L t+Z t) ∈ A) := by
  intro Y τ L Z hDisj hZero
  let l := fun t => Function.leftLim (fun s => C.component i s w) t
  change (RuinedByComponent n C i x w ∧
    (preAtPassage Y τ w,(postPassageValue Y τ w).getD 0) ∈ A) ↔ _
  constructor
  · rintro ⟨⟨t,v,v',c,hτ,hPre,hPost,hPreI,hEq,hLt⟩,hA⟩
    change (t : WithTop ℝ≥0) = τ at hτ
    change IsPrePassageValue Y τ w v at hPre
    change IsPrePassageValue (C.component i) τ w c at hPreI
    change postPassageValue Y τ w = some v' at hPost
    obtain ⟨u,hu,hL⟩ := hPre
    obtain ⟨s,hs,hI⟩ := hPreI
    have hut := WithTop.coe_inj.mp (hu.trans hτ.symm)
    have hst := WithTop.coe_inj.mp (hs.trans hτ.symm)
    subst u
    subst s
    have ht := hL.1
    let _ : (𝓝[<] t : Filter ℝ≥0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have hv : v = L t :=
      tendsto_nhds_unique hL.2 (tendsto_leftLim_of_tendsto ⟨_,hL.2⟩)
    have hc : c = l t :=
      tendsto_nhds_unique hI.2 (tendsto_leftLim_of_tendsto (hCad i t).2)
    have hPay : v' = L t + Z t := by rw [hEq,hv,hc]
    have hz : Z t ≠ 0 := by
      intro hz
      rw [hPay,hv,hz,add_zero] at hLt
      exact (lt_irrefl _) hLt
    have hv' : Y t w = v' := by
      rw [← hτ] at hPost
      exact Option.some.inj hPost
    have hLE : (t : WithTop ℝ≥0) ≤ τ := hτ.le
    have hB : L t + Z t ≤ 0 := by
      rw [← hPay,← hv']
      exact p2m810_finite_lower_crossing_value Ω Y w 0 t
        (competingReserveRightContinuousV1 n C x w hCad t) hτ.symm
    have hStrict := lt_of_le_of_ne hB (hZero t ht hLE hz)
    refine ⟨t,ht,hLE,hz,hStrict,?_⟩
    rw [← hτ, preAtPassage_eq_of_positiveLeftLimitV1 Y w t v hL] at hA
    change (v, (some (Y t w)).getD 0) ∈ A at hA
    simpa only [Option.getD_some,hv,hv',hPay] using hA
  · rintro ⟨t,ht,hLE,hZn,hStrict,hA⟩
    obtain ⟨hL,hYt⟩ := competingReserveLeftLimitAndUniqueJumpV1 n C x w hCad t ht i
      (hDisj t ht hZn)
    change IsLeftLimit Y t w (L t) at hL
    change Y t w = L t + Z t at hYt
    have hNegative : Y t w < 0 := hYt.symm ▸ hStrict
    have hlow : 0 ≤ L t := leftReserveNonnegativeBeforeStrictLowerPassageV1 Y w t _ hL hLE
    have hm : (t : WithTop ℝ≥0) ∈
        {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = v ∧ Y u w < 0} :=
      ⟨t,ht,rfl,hNegative⟩
    have hτ : (t : WithTop ℝ≥0) = τ := le_antisymm hLE (sInf_le hm)
    have hI : IsLeftLimit (C.component i) t w (l t) :=
      ⟨ht,tendsto_leftLim_of_tendsto (hCad i t).2⟩
    have hPost : postPassageValue Y τ w = some (Y t w) := by rw [← hτ]; rfl
    refine ⟨⟨t, L t, Y t w, l t, hτ, ⟨t,hτ,hL⟩, hPost, ⟨t,hτ,hI⟩,
      hYt, hNegative.trans_le hlow⟩,?_⟩
    rw [← hτ,preAtPassage_eq_of_positiveLeftLimitV1 Y w t _ hL]
    change (L t, Y t w) ∈ A
    rw [hYt]
    exact hA
