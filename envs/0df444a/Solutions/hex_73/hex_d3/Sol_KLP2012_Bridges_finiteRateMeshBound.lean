-- Prove2me | solution 1 for KLP2012.Bridges.finiteRateMeshBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:49:54.19616+00:00
-- url     : https://prove2.me/submissions/bb39ad40-fdff-4fb5-8837-c3b23b915636

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_80.hex_c5.Thm_KLP2012_Bridges_originalRateMeshCell
import Theorems.hex_a2.hex_b4.Thm_KLP2012_Bridges_finiteControlledBudgetLedger
import Theorems.hex_c6.hex_c9.Thm_KLP2012_Bridges_cumulativeRateRegularity
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q ε : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (B M L : ℝ) (hL0 : 0 ≤ L)
    (hf0 : ∀ y,0 ≤ f y) (hBF : ∀ y,‖f y‖≤B) (hMF : ∀ y,‖deriv f y‖≤M)
    (hLip : ∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hGm : Measurable (discountedGenerator X q f))
    (U : ℝ≥0 → Ω → ℝ) (hU : U = KLP2012.riskProcess X x l)
    (hUm : Measurable (Function.uncurry U))
    (u : ℕ → ℝ≥0) (n : ℕ) (h : ℝ≥0) (hh : 0 < h)
    (hu0 : u 0=0) (hu : ∀ i < n,u (i+1)=u i+h)
    (k : Ω → ℕ) (hkm : Measurable k)
    (hA : ∀ i < n,MeasurableSet[𝓕 (u i)] {ω | i < k ω})
    (hGi : ∀ i < n,IntegrableOn (fun ω=>discountedGenerator X q f (U (u i) ω)) {ω|i < k ω} P)
    (hHJB : ∀ i < n,∀ ω, i < k ω → ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f (U (u i) ω)+r*(1-deriv f (U (u i) ω)) ≤ 0)
    (hSmall : ∀ i < n,∀ ω,i < k ω →
      |Real.exp (-q*(h:ℝ))*(∫ ξ,f (U (u i) ω+X.X h ξ) ∂P) -
      f (U (u i) ω) - (h:ℝ)*discountedGenerator X q f (U (u i) ω)| ≤ (h:ℝ)*ε) :
    let D := KLP2012.cumulative l
    let E (t : ℝ≥0) := Real.exp (-q*(t:ℝ))
    (∫ ω,∑ i ∈ Finset.range n,(if i < k ω then E (u (i+1))*(D (u (i+1)) ω-D (u i) ω) else 0) ∂P) ≤
      f x+(n:ℝ)*((h:ℝ)*ε+δ*(h:ℝ)*(∫ ξ,min (2*M) (L*(‖X.X h ξ‖+δ*(h:ℝ))) ∂P)) := by
  intro D E
  haveI := X.isProbability
  let F (i : ℕ) (ω : Ω) := E (u i)*f (U (u i) ω)
  let C (i : ℕ) (ω : Ω) := E (u (i+1))*(D (u (i+1)) ω-D (u i) ω)
  let e := (h:ℝ)*ε+δ*(h:ℝ)*(∫ ξ,min (2*M) (L*(‖X.X h ξ‖+δ*(h:ℝ))) ∂P)
  have hF0 (ω : Ω) : F 0 ω=f x := by
    simp [F,E,hu0,hU,KLP2012.riskProcess,KLP2012.cumulative,X.X_zero]
  have hFpos (i : ℕ) (ω : Ω) : 0 ≤ F i ω :=
    mul_nonneg (Real.exp_nonneg _) (hf0 _)
  have hEm : Measurable E := by dsimp only [E]; fun_prop
  have hFI (i : ℕ) (hi : i ≤ n) : Integrable (fun ω=>F (min i (k ω)) ω) P := by
    have hm : Measurable (fun ω : Ω=>u (min i (k ω))) :=
      (measurable_of_countable u).comp (measurable_const.min hkm)
    have H : Measurable (fun ω=>F (min i (k ω)) ω) :=
      (hEm.comp hm).mul (hf.continuous.measurable.comp (hUm.comp (hm.prodMk measurable_id)))
    apply (integrable_const B).mono' H.aestronglyMeasurable
    filter_upwards [] with ω
    dsimp only [F]
    rw [norm_mul,Real.norm_eq_abs (E (u (min i (k ω)))),abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (b:=1) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (u (min i (k ω))).2))
      (hBF _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hCI (i : ℕ) (hi : i < n) : Integrable (fun ω => if i < k ω then C i ω else 0) P := by
    have hDm (s : ℝ≥0) : Measurable (D s) := (hl.2.2 s).mono (𝓕.le s) le_rfl
    have hm : Measurable (C i) := ((hDm (u (i+1))).sub (hDm (u i))).const_mul (E (u (i+1)))
    have H : Measurable (fun ω=>if i < k ω then C i ω else 0) :=
      hm.ite (measurableSet_lt measurable_const hkm) measurable_const
    have hStep (ω : Ω) := (KLP2012.Bridges.cumulativeRateRegularity X x δ l hl ω).1
      (u i) (u (i+1)) (by rw [hu i hi]; exact le_add_of_nonneg_right h.2)
    apply (integrable_const (δ*(h:ℝ))).mono' H.aestronglyMeasurable
    filter_upwards [] with ω
    by_cases hω : i < k ω
    · rw [if_pos hω]
      change ‖E (u (i+1))*(D (u (i+1)) ω-D (u i) ω)‖≤δ*(h:ℝ)
      rw [norm_mul,Real.norm_eq_abs (E _),Real.norm_eq_abs (_-_),
        abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (hStep ω).1]
      have hE : E (u (i+1)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (u (i+1)).2)
      have hB := (hStep ω).2
      have hw : (u (i+1):ℝ)-(u i:ℝ)=(h:ℝ) := by rw [hu i hi]; push_cast; ring
      rw [hw] at hB
      exact (mul_le_mul hE hB (hStep ω).1 zero_le_one).trans_eq (one_mul _)
    · rw [if_neg hω,norm_zero]
      exact mul_nonneg hδ h.2
  have hStep (i : ℕ) (hi : i < n) :
      (∫ ω, (F (min (i+1) (k ω)) ω-F (min i (k ω)) ω)+(if i < k ω then C i ω else 0) ∂P) ≤ e := by
    let A := {ω : Ω | i < k ω}
    have ht : u i < u (i+1) := by rw [hu i hi]; exact lt_add_of_pos_right _ hh
    have eH : u (i+1)-u i=h := by rw [hu i hi,add_tsub_cancel_left]
    have hZ := KLP2012.Bridges.originalRateMeshCell X x δ q ε hδ hq hε l hl (u i) (u (i+1)) ht A
      (hA i hi) f hf B M L hL0 hBF hMF hLip hGm
      (by simpa only [hU] using hGi i hi)
      (fun ω hω r hr=>by simpa only [hU] using hHJB i hi ω (show i < k ω from hω) r hr)
      (fun ω hω=>by simpa only [eH,hU] using hSmall i hi ω (show i < k ω from hω))
    have hZ' : (∫ ω in A,F (i+1) ω-F i ω+C i ω ∂P) ≤ e := by
      simpa only [F,C,e,eH,D,E,hU] using hZ
    rw [←integral_indicator (𝓕.le _ _ (hA i hi))] at hZ'
    convert hZ' using 1
    congr 1
    funext ω
    by_cases hω : i < k ω
    · have H : ω∈{ω : Ω | i < k ω} := hω
      rw [indicator_of_mem H,min_eq_left (Nat.succ_le_of_lt hω),min_eq_left hω.le,if_pos hω]
    · have H : ω∉{ω : Ω | i < k ω} := hω
      have hj : k ω ≤ i := le_of_not_gt hω
      rw [indicator_of_notMem H,min_eq_right hj,min_eq_right (hj.trans (Nat.le_succ _)),if_neg hω,sub_self,zero_add]

  have H := KLP2012.Bridges.finiteControlledBudgetLedger P n F C k (fun _=>e) (f x)
    hF0 hFpos (integrable_const _) hFI hCI hStep
  simpa only [C,e,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using H
