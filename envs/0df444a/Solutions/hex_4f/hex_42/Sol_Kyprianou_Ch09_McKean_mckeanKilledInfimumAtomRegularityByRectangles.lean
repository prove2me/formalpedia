-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanKilledInfimumAtomRegularityByRectangles
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:21:16.287731+00:00
-- url     : https://prove2.me/submissions/d6b79bb0-9e03-4ca3-968a-6f6fd2cf63bb

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_b0.hex_2c.Thm_Kyprianou_Ch09_McKean_zeroDiscountRegularOfNoAtom
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The positive-rate backward implication follows just from independent
rectangles: if the atom is zero, no sample can have a positive initial
negative-free interval with positive probability. At rate zero apply
the fresh-perpetual-infimum comparison after a finite first passage. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (hStop : AdmissibleStop F (firstStrictBelow X 0)) :
    (P.prod ν) {p : Ω × E | pathInfAt X (e p.2) p.1 = 0} = 0 ↔ RegularBelow P X := by
  let I := fun p : Ω × E => pathInfAt X (e p.2) p.1
  have hComp : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, BddBelow ((fun s => X s w) '' Icc 0 t)) ∧
      (Tendsto (fun t => X t w) atTop atTop → BddBelow (range (fun t => X t w))) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    obtain ⟨hB,hUp,_⟩ := Kyprianou.Ch09.McKean.compactAndDriftPathBounds (fun t => X t w)
      (fun t => (hw t).1) (fun t => (hw t).2)
    exact ⟨fun t => (hB t).1,hUp⟩
  have hDom : ∀ᵐ p : Ω × E ∂P.prod ν, 0 < e p.2 ∧
      BddBelow ((fun s => X s p.1) '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ e p.2}) := by
    rcases hDomain.2 with hq | ⟨hq,hDrift⟩
    · let M := ν.map e
      obtain ⟨hM,hSurv⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e he hDomain.1
      haveI : IsProbabilityMeasure M := hM
      have hMass : M {⊤} = 0 := by
        apply eq_bot_iff.mpr
        have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hc : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-q * (n : ℝ)))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg (neg_lt_zero.mpr hq)))
        refine ge_of_tendsto hc (Eventually.of_forall fun n => ?_)
        rw [← NNReal.coe_natCast, ← hSurv]
        exact measure_mono (by intro z hz; rw [mem_singleton_iff.mp hz]; exact WithTop.coe_lt_top _)
      have hTopM : ∀ᵐ z ∂M, z ≠ ⊤ := by
        rw [ae_iff, show {z : WithTop ℝ≥0 | ¬ z ≠ ⊤} = {⊤} by ext z; simp]
        exact hMass
      have hPosM : ∀ᵐ z ∂M, 0 < z :=
        (ae_mem_iff_measure_eq (μ := M) (measurableSet_Ioi (a := (0 : WithTop ℝ≥0))).nullMeasurableSet).mpr
          (by rw [show (0 : WithTop ℝ≥0) = ((0:ℝ≥0) : WithTop ℝ≥0) from rfl, hSurv]; simp)
      have hGe : ∀ᵐ u ∂ν, 0 < e u ∧ e u ≠ ⊤ := ae_of_ae_map he (hPosM.and hTopM)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hComp,
        Measure.quasiMeasurePreserving_snd.ae hGe] with p hp hE
      refine ⟨hE.1,?_⟩
      lift e p.2 to ℝ≥0 using hE.2 with t
      have hSet : {a : ℝ≥0 | (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
        ext a
        exact WithTop.coe_le_coe.trans ⟨fun ha => ⟨zero_le,ha⟩,And.right⟩
      rw [hSet]
      exact hp.1 t
    · have hTop : ∀ᵐ u ∂ν, e u = ⊤ :=
        (hDomain.1.resolve_right (fun h => h.1.ne' hq)).2
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hComp,
        Measure.quasiMeasurePreserving_fst.ae hDrift,
        Measure.quasiMeasurePreserving_snd.ae hTop] with p hp hD hE
      refine ⟨?_,(hp.2 hD).mono (image_subset_range _ _)⟩
      rw [hE]
      exact WithTop.coe_lt_top (0:ℝ≥0)
  constructor
  swap
  · intro h
    suffices hA : ∀ᵐ p ∂P.prod ν, I p ≠ 0 by
      simpa only [I,not_not] using ae_iff.mp hA
    filter_upwards [hDom,Measure.quasiMeasurePreserving_fst.ae h] with p hp hReg
    change I p ≠ 0
    have hh : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : WithTop ℝ≥0) ≤ e p.2 := by
      by_cases htop : e p.2 = ⊤
      · exact ⟨1,zero_lt_one,htop.symm ▸ le_top⟩
      · lift e p.2 to ℝ≥0 using htop with δ hδ
        exact ⟨δ,WithTop.coe_lt_coe.mp hp.1,le_rfl⟩
    obtain ⟨δ,hδ,hδ'⟩ := hh
    obtain ⟨t,_,ht,hN⟩ := hReg δ hδ
    exact ((csInf_le hp.2 ⟨t,(WithTop.coe_le_coe.mpr ht.le).trans hδ',rfl⟩).trans_lt hN).ne
  · intro h
    have hNon : ∀ᵐ p ∂P.prod ν, I p ≠ 0 :=
      ae_iff.mpr (by simpa only [I,not_not] using h)
    rcases hDomain.2 with hq | ⟨hq,hDrift⟩
    · let A := fun s : ℝ≥0 => {w | ∀ t : ℝ≥0, t ≤ s → 0 ≤ X t w}
      have hA (s : ℝ≥0) (hs : 0 < s) : P (A s) = 0 := by
        let B := {u | e u ≤ (s : WithTop ℝ≥0)}
        have hB : ν B ≠ 0 := by
          let M := ν.map e
          obtain ⟨hM,hSurv⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e he hDomain.1
          haveI : IsProbabilityMeasure M := hM
          intro hn
          have hOne : M (Ioi (s : WithTop ℝ≥0)) = 1 := by
            have hNull : M (Iic (s : WithTop ℝ≥0)) = 0 := by
              rw [Measure.map_apply_of_aemeasurable he measurableSet_Iic]; exact hn
            rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),hNull,measure_univ,tsub_zero]
          rw [hSurv] at hOne
          have hExp : Real.exp (-q * (s : ℝ)) < 1 :=
            Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (NNReal.coe_pos.mpr hs))
          exact (ENNReal.ofReal_lt_ofReal_iff Real.zero_lt_one |>.mpr hExp).ne (by simpa using hOne)
        have hZ : (P.prod ν) (A s ×ˢ B) = 0 := by
          have hAE : ∀ᵐ p ∂P.prod ν, p ∈ A s ×ˢ B → I p = 0 := by
            filter_upwards [hDom] with p hp hab
            have ha : ∀ t : ℝ≥0, t ≤ s → 0 ≤ X t p.1 := hab.1
            have hb : e p.2 ≤ (s : WithTop ℝ≥0) := hab.2
            have h0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ e p.2} :=
              (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ e p.2 from bot_le)
            have hn := congrFun hX.1.start_zero p.1
            apply le_antisymm (csInf_le hp.2 ⟨0,h0,hn⟩)
            have hNe : ((fun t => X t p.1) '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ e p.2}).Nonempty :=
              ⟨0,0,h0,hn⟩
            exact le_csInf hNe (by
              rintro _ ⟨t,ht,rfl⟩
              exact ha _ (WithTop.coe_le_coe.mp (ht.trans hb)))
          have hAvoid : ∀ᵐ p ∂P.prod ν, p ∉ A s ×ˢ B := by
            filter_upwards [hAE,hNon] with p hp hn hab
            exact hn (hp hab)
          simpa only [not_not,setOf_mem_eq] using ae_iff.mp hAvoid
        rw [Measure.prod_prod] at hZ
        exact (mul_eq_zero.mp hZ).resolve_right hB
      have hAll : ∀ᵐ w ∂P, ∀ n : ℕ, w ∉ A ((1:ℝ≥0)/(n+1)) := by
        rw [ae_all_iff]; intro n
        exact ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using hA _ (by positivity))
      filter_upwards [hAll] with w hw
      intro δ hδ
      obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
      have hs : (1:ℝ≥0)/(n+1) < δ := by
        apply (div_lt_iff₀ (by positivity : (0:ℝ≥0) < n+1)).mpr
        calc
          (1:ℝ≥0) = (1/δ)*δ := (div_mul_cancel₀ 1 hδ.ne').symm
          _ < (n:ℝ≥0)*δ := mul_lt_mul_of_pos_right hn hδ
          _ ≤ δ*(n+1) := by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) zero_le
      obtain ⟨t,ht,hn⟩ : ∃ t : ℝ≥0, t ≤ (1:ℝ≥0)/(n+1) ∧ X t w < 0 := by
        by_contra! hNo
        exact (hw n) (fun t ht => hNo t ht)
      have ht' : 0 < t := bot_lt_iff_ne_bot.mpr (fun h => by
        rw [show t=0 from h, congrFun hX.1.start_zero w] at hn
        exact lt_irrefl _ hn)
      exact ⟨t,ht',ht.trans_lt hs,hn⟩
    · have hTop : ∀ᵐ u ∂ν, e u = ⊤ := (hDomain.1.resolve_right (fun h => h.1.ne' hq)).2
      have hNeg : ∀ᵐ w ∂P, pathInfAt X ⊤ w ≠ 0 := by
        have hp : ∀ᵐ p ∂P.prod ν, pathInfAt X ⊤ p.1 ≠ 0 := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hTop,hNon] with p heq hn
          simpa only [I,heq] using hn
        have hP := ae_iff.mp (hp.mono (fun p hp =>
          show ¬ p ∈ {w | pathInfAt X ⊤ w = 0} ×ˢ (univ : Set E) from fun h => hp h.1))
        rw [show {p : Ω × E | ¬ ¬ p ∈ {w | pathInfAt X ⊤ w = 0} ×ˢ (univ : Set E)} =
          {w | pathInfAt X ⊤ w = 0} ×ˢ (univ : Set E) by ext; simp only [mem_ofPred_eq, not_not],
          Measure.prod_prod,measure_univ,mul_one] at hP
        exact ae_iff.mpr (by simpa only [not_not] using hP)
      have hBdd : ∀ᵐ w ∂P, BddBelow (range (fun t => X t w)) := by
        filter_upwards [hComp,hDrift] with w hw hd
        exact hw.2 hd
      have hFin : ∀ᵐ w ∂P, firstStrictBelow X 0 w ≠ ⊤ := by
        filter_upwards [hBdd,hNeg] with w hb hn
        have hS : {t : ℝ≥0 | (t:WithTop ℝ≥0) ≤ ⊤} = univ := by
          ext t; change (t : WithTop ℝ≥0) ≤ ⊤ ↔ True
          exact iff_of_true le_top trivial
        rw [pathInfAt,hS,image_univ] at hn
        by_contra hno
        have hAll : ∀ t : ℝ≥0, 0 ≤ X t w := by
          intro t
          by_contra! h
          have ht : 0 < t := bot_lt_iff_ne_bot.mpr (fun heq => by
            rw [show t=0 from heq, congrFun hX.1.start_zero w] at h
            exact lt_irrefl _ h)
          have hle : firstStrictBelow X 0 w ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,ht,h,rfl⟩
          exact (not_le_of_gt (WithTop.coe_lt_top t)) (hno ▸ hle)
        have h0 := congrFun hX.1.start_zero w
        exact hn (le_antisymm (csInf_le hb ⟨0,h0⟩) (le_csInf (range_nonempty _) (by
          rintro _ ⟨t,rfl⟩; exact hAll t)))
      exact Kyprianou.Ch09.McKean.zeroDiscountRegularOfNoAtom P F X hX hBdd hFin hStop
