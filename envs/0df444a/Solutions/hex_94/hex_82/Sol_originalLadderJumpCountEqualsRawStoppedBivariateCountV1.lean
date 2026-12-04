-- Prove2me | solution 1 for originalLadderJumpCountEqualsRawStoppedBivariateCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:41:58.283403+00:00
-- url     : https://prove2.me/submissions/a79e26a8-2a87-40ce-b9f2-3854aa57ad99

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

/-- The intrinsic jump count of Exercise 7.5 is literally the raw
stopped bivariate count when applied to the actual ladder clock. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hM : ∀ t : NNReal, 0 ≤ runningMaximum X t w)
    (hMono : Monotone (fun t => runningMaximum X t w))
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ) :
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then
        (τ s,(runningMaximum X ((τ s).untopD 0) w).toNNReal) else (⊤,⊤)
    let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
    let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
          (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) =
      ∑' s : NNReal, if 0 < s ∧ s ≤ h then
        if τ s ≠ ⊤ ∧ inverseLocalTimeLeft L s w ≠ ⊤ ∧
          ( (τ s).untopD 0 - (inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧
            runningMaximum X ((τ s).untopD 0) w -
              sSup {a : ℝ | ∃ r : NNReal, r < s ∧ τ r ≠ ⊤ ∧
                a = runningMaximum X ((τ r).untopD 0) w} ∈ Ah) then (1:ENNReal) else 0
      else 0 := by
  classical
  dsimp only
  let τ (s : NNReal) := inverseLocalTime L s w
  let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let M (s : NNReal) := runningMaximum X ((τ s).untopD 0) w
  let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D then (τ s,(M s).toNNReal) else (⊤,⊤)
  let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
  let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
  have hS (r : NNReal) : (r:WithTop NNReal) < D ↔ τ r ≠ ⊤ :=
    (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r
  apply tsum_congr
  intro s
  change (if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
          (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) = _
  by_cases he : 0 < s ∧ s ≤ h
  · rw [if_pos he]
    by_cases hfin : τ s ≠ ⊤
    · have hs := (hS s).mpr hfin
      have hr (r : NNReal) (hr : r < s) : (r:WithTop NNReal) < D :=
        (WithTop.coe_lt_coe.mpr hr).trans hs
      have hP (r : NNReal) (hr : r < s) : p r = (τ r,((M r).toNNReal:WithTop NNReal)) := if_pos (by
        change (r:WithTop NNReal) < D
        exact (WithTop.coe_lt_coe.mpr hr).trans hs)
      have hps : p s = (τ s,((M s).toNNReal:WithTop NNReal)) := if_pos hs
      have hxr : xl s = inverseLocalTimeLeft L s w := by
        rw [inverseLocalTimeLeft,if_neg he.1.ne']
        apply le_antisymm
        · apply iSup_le
          intro r
          by_cases h : r < s
          · rw [if_pos h,hP r h]
            exact le_sSup ⟨r,h,rfl⟩
          · rw [if_neg h]; exact bot_le
        · apply sSup_le
          rintro _ ⟨r,hr,rfl⟩
          have hh := le_iSup (fun r : NNReal => if r < s then (p r).1 else ⊥) r
          change τ r ≤ xl s
          have hrr : r < s := hr
          change (if r < s then (p r).1 else ⊥) ≤ xl s at hh
          rw [if_pos hrr,hP r hrr] at hh
          exact hh
      have hR (r : NNReal) (h : r < s) : M r ≤ M s := by
        have hrt := (hS r).mp (hr r h)
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hrt
        obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hβ := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 h.le
        change τ r ≤ τ s at hβ
        rw [← hu,← hv,WithTop.coe_le_coe] at hβ
        simpa only [M,← hu,← hv,WithTop.untopD_coe] using hMono hβ
      let H : Set ℝ := {a | ∃ r : NNReal, r < s ∧ τ r ≠ ⊤ ∧ a = M r}
      let m := sSup H
      have hH : H.Nonempty := ⟨M 0,0,he.1,(hS 0).mp (hr 0 he.1),rfl⟩
      have hB : BddAbove H := ⟨M s,by rintro a ⟨r,hr,_,rfl⟩; exact hR r hr⟩
      have hmp : 0 ≤ m := (hM _).trans (le_csSup hB ⟨0,he.1,(hS 0).mp (hr 0 he.1),rfl⟩)
      have hms : m ≤ M s := csSup_le hH (by rintro a ⟨r,hr,_,rfl⟩; exact hR r hr)
      have hy : yl s = (m.toNNReal:WithTop NNReal) := by
        apply le_antisymm
        · apply iSup_le
          intro r
          by_cases h : r < s
          · rw [if_pos h,hP r h,WithTop.coe_le_coe]
            exact Real.toNNReal_le_toNNReal (le_csSup hB ⟨r,h,(hS r).mp (hr r h),rfl⟩)
          · rw [if_neg h]; exact bot_le
        · have hyF : yl s ≤ ((M s).toNNReal:WithTop NNReal) := by
            apply iSup_le
            intro r
            by_cases h : r < s
            · rw [if_pos h,hP r h,WithTop.coe_le_coe]
              exact Real.toNNReal_le_toNNReal (hR r h)
            · rw [if_neg h]; exact bot_le
          obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp
            (ne_top_of_lt (hyF.trans_lt (WithTop.coe_lt_top _)))
          rw [← hk,WithTop.coe_le_coe]
          have hmk : m ≤ (k:ℝ) := by
            apply csSup_le hH
            rintro _ ⟨r,hr,_,rfl⟩
            have hh := le_iSup (fun r : NNReal => if r < s then (p r).2 else ⊥) r
            change (if r < s then (p r).2 else ⊥) ≤ yl s at hh
            rw [if_pos hr,hP r hr,← hk,WithTop.coe_le_coe] at hh
            have hp := NNReal.coe_le_coe.mpr hh
            have hMr : 0 ≤ M r := hM _
            rwa [Real.coe_toNNReal _ hMr] at hp
          simpa using Real.toNNReal_le_toNNReal hmk
      change (if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
          (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈ (fun u : NNReal => (u:ℝ)) ⁻¹' Ah
        then (1:ENNReal) else 0) =
        (if τ s ≠ ⊤ ∧ inverseLocalTimeLeft L s w ≠ ⊤ ∧
          ((τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧ M s-m ∈ Ah)
        then (1:ENNReal) else 0)
      rw [hps,hxr,hy]
      have hN : 0 ≤ M s := hM _
      have hCo : (((M s).toNNReal-m.toNNReal:NNReal):ℝ) = M s-m := by
        rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hms),
          Real.coe_toNNReal _ hN,Real.coe_toNNReal _ hmp]
      have hMt : ((M s).toNNReal:WithTop NNReal) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top _)
      have hmt : (m.toNNReal:WithTop NNReal) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top _)
      simp only [he.1,he.2,true_and,WithTop.untopD_coe,mem_preimage,hCo]
      let C := τ s ≠ ⊤ ∧ ((M s).toNNReal:WithTop NNReal) ≠ ⊤ ∧
        inverseLocalTimeLeft L s w ≠ ⊤ ∧ (m.toNNReal:WithTop NNReal) ≠ ⊤ ∧
        (τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧ M s-m ∈ Ah
      let C' := τ s ≠ ⊤ ∧ inverseLocalTimeLeft L s w ≠ ⊤ ∧
        (τ s).untopD 0-(inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧ M s-m ∈ Ah
      have heq : C = C' := propext ⟨fun ⟨a,_,b,_,c,d⟩ => ⟨a,b,c,d⟩,
        fun ⟨a,b,c,d⟩ => ⟨a,hMt,b,hmt,c,d⟩⟩
      change (if C then (1:ENNReal) else 0) = if C' then 1 else 0
      by_cases hc : C
      · have hc' : C' := heq ▸ hc
        rw [if_pos hc,if_pos hc']
      · have hc' : ¬ C' := fun h => hc (heq.symm ▸ h)
        rw [if_neg hc,if_neg hc']
    · have hs : ¬ (s:WithTop NNReal) < D := fun hs => hfin ((hS s).mp hs)
      have hp : p s = (⊤,⊤) := if_neg hs
      rw [if_neg (fun hh => hh.2.2.1 (congrArg Prod.fst hp))]
      exact (if_neg (fun hh => hfin hh.1)).symm
  · rw [if_neg (fun hh => he ⟨hh.1,hh.2.1⟩),if_neg he]
