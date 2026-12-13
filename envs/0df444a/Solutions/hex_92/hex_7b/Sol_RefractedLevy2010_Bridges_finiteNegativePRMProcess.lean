-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteNegativePRMProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:36:01.779901+00:00
-- url     : https://prove2.me/submissions/9794fb7e-7d50-46d8-b35b-fddbdccf8468

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_87.hex_6c.Thm_ProbabilityTheory_iIndep_prmEvalSigma
import Theorems.hex_4f.hex_b1.Thm_AvramDividend_Classical_measure_eq_of_pos_mgf_on_ray
import Theorems.hex_c0.hex_b4.Thm_RefractedLevy2010_Bridges_finiteNegativePRMWindow
import Theorems.hex_c2.hex_33.Thm_RefractedLevy2010_Bridges_weightedNonpositiveCumulativeCadlag
import Theorems.hex_a0.hex_ef.Thm_RefractedLevy2010_Bridges_integrableOnFinitePoissonRegion

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology Function
noncomputable section
set_option maxHeartbeats 800000

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hBn : B⊆Iic 0) (hBf : ν B<⊤) :
    let N := poissonRandomMeasure K J
    let W (s t : ℝ) (ω : Ω) := -(∫⁻ z in Ioc s t ×ˢ B,ENNReal.ofReal (-z.2) ∂N ω).toReal
    let X (t : ℝ≥0) (ω : Ω) := W 0 t ω
    IsLevyProcess X P ∧ (∀ t,Measurable (X t)) ∧
      (∀ᵐ ω ∂P,Monotone (fun t : ℝ≥0 => -X t ω)) ∧
      ∀ t θ,0≤θ → (∫ ω,Real.exp (θ*X t ω) ∂P) =
        Real.exp ((t:ℝ)*(∫ y in B,Real.exp (θ*y)-1 ∂ν)) := by
  intro N W X
  let μ := (volume : Measure ℝ).prod ν
  have hWindow (s t : ℝ) (h : s≤t) :=
    Bridges.finiteNegativePRMWindow hd B hB hBn hBf s t h
  have hWm (s t : ℝ) (h : s≤t) : Measurable (W s t) :=
    (hWindow s t h).1.mono (prmEvalSigma_le hd.measurable_count hd.measurable_point _) le_rfl
  have hXm (t : ℝ≥0) : Measurable (X t) := hWm 0 t t.2
  have hX0 : X 0=fun _ => 0 := by funext ω; simp [X,W]
  have hVol (t : ℝ) : μ (Ioc 0 t ×ˢ B)<⊤ := volume_prod_Ioc_prod_lt_top hBf
  have hNh : ∀ᵐ ω ∂P, ∀ u : ℝ,N ω (Ioc 0 u ×ˢ B)<⊤ := by
    have H : ∀ᵐ ω ∂P,∀ k : ℕ,N ω (Ioc (0:ℝ) k ×ˢ B)<⊤ :=
      ae_all_iff.mpr fun k => ae_poissonRandomMeasure_apply_lt_top hd (measurableSet_Ioc.prod hB) (hVol k)
    filter_upwards [H] with ω hw u
    obtain ⟨k,hk⟩ := exists_nat_ge u
    exact (measure_mono (prod_mono (Ioc_subset_Ioc_right hk) Subset.rfl)).trans_lt (hw k)
  have hInt : ∀ᵐ ω ∂P, ∀ u : ℝ, IntegrableOn (fun z : ℝ × ℝ => z.2) (Ioc 0 u ×ˢ B) (N ω) :=
    hNh.mono fun ω h u => Bridges.integrableOnFinitePoissonRegion K J ω _ (measurableSet_Ioc.prod hB)
      (h u) _ measurable_snd
  have hId (s t : ℝ) (h : s≤t) : W s t =ᵐ[P] fun ω => ∫ z in Ioc s t ×ˢ B,z.2 ∂N ω :=
    (hWindow s t h).2.1
  have hInc (s t : ℝ≥0) (hst : s≤t) :
      increment X s t =ᵐ[P] W s t := by
    filter_upwards [hId 0 s s.2,hId 0 t t.2,hId s t (by exact_mod_cast hst),hInt] with ω hs ht hst' hi
    change W 0 t ω-W 0 s ω=W s t ω
    rw [hs,ht,hst']
    let A₁ := Ioc (0:ℝ) (s:ℝ) ×ˢ B
    let A₂ := Ioc (s:ℝ) (t:ℝ) ×ˢ B
    have hA : A₁ ∪ A₂ = Ioc (0:ℝ) (t:ℝ) ×ˢ B := by
      change (Ioc (0:ℝ) (s:ℝ) ×ˢ B) ∪ (Ioc (s:ℝ) (t:ℝ) ×ˢ B) = _
      rw [← union_prod,Set.Ioc_union_Ioc_eq_Ioc (show (0:ℝ) ≤ (s:ℝ) from s.2) (show (s:ℝ) ≤ (t:ℝ) from NNReal.coe_le_coe.mpr hst)]
    have hA₂ : A₂ ⊆ Ioc (0:ℝ) (t:ℝ) ×ˢ B := prod_mono (Ioc_subset_Ioc_left s.2) Subset.rfl
    have hEq := setIntegral_union (μ := N ω)
      (Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le le_rfl) _ _)
      (measurableSet_Ioc.prod hB) (hi s) ((hi t).mono_set hA₂)
    change (∫ z in A₁ ∪ A₂,z.2 ∂N ω) = _ at hEq
    rw [hA] at hEq
    linarith
  have hL0 (s t : ℝ) (hst : s≤t) :
      IdentDistrib (W s t) (W 0 (t-s)) P P := by
    have hs := hWm s t hst
    have ht := hWm 0 (t-s) (sub_nonneg.mpr hst)
    refine ⟨hs.aemeasurable,ht.aemeasurable,?_⟩
    haveI : IsProbabilityMeasure (P.map (W s t)) := Measure.isProbabilityMeasure_map hs.aemeasurable
    haveI : IsProbabilityMeasure (P.map (W 0 (t-s))) := Measure.isProbabilityMeasure_map ht.aemeasurable
    have hx (a b θ : ℝ) (h : a≤b) (hθ : 0<θ) :
        Integrable (fun x : ℝ => Real.exp (θ*x)) (P.map (W a b)) := by
      apply (integrable_map_measure (by fun_prop) (hWm a b h).aemeasurable).mpr
      apply (integrable_const (1:ℝ)).mono' (((hWm a b h).const_mul θ).exp.aestronglyMeasurable)
      exact .of_forall fun ω => by
        have h : W a b ω≤0 := neg_nonpos.mpr ENNReal.toReal_nonneg
        simp [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le h)]
    refine measure_eq_of_pos_mgf_on_ray (fun θ hθ => hx s t θ hst hθ)
      (fun θ hθ => hx 0 (t-s) θ (sub_nonneg.mpr hst) hθ) ?_
    intro θ hθ
    rw [integral_map hs.aemeasurable (by fun_prop),integral_map ht.aemeasurable (by fun_prop)]
    rw [(hWindow s t hst).2.2 θ hθ.le,(hWindow 0 (t-s) (sub_nonneg.mpr hst)).2.2 θ hθ.le,sub_zero]
  have hReg : ∀ᵐ ω ∂P,
      IsCadlag (fun t => X t ω) ∧ Monotone (fun t : ℝ≥0 => -X t ω) := by
    filter_upwards [hInt] with ω hw
    obtain ⟨hc,hm,h0⟩ := Bridges.weightedNonpositiveCumulativeCadlag (N ω) B hB hBn hw
    have hE (t : ℝ≥0) : X t ω=∫ z in Ioc (0:ℝ) t ×ˢ B,z.2 ∂N ω := by
      have hn : ∀ᵐ z ∂(N ω).restrict (Ioc (0:ℝ) t ×ˢ B),0≤-z.2 := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hB) (μ := N ω)] with z hz
        exact neg_nonneg.mpr (hBn hz.2)
      change -(∫⁻ z in Ioc (0:ℝ) t ×ˢ B,ENNReal.ofReal (-z.2) ∂N ω).toReal=_
      have he := (ofReal_integral_eq_lintegral_ofReal (hw t).neg hn).symm
      change (∫⁻ z in Ioc (0:ℝ) t ×ˢ B,ENNReal.ofReal (-z.2) ∂N ω) =
        ENNReal.ofReal (∫ z in Ioc (0:ℝ) t ×ˢ B,-z.2 ∂N ω) at he
      rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),integral_neg,neg_neg]
    simp_rw [hE]
    refine ⟨fun t => ?_,fun a b H => hm (NNReal.coe_le_coe.mpr H)⟩
    refine ⟨(hc.1 t t.2).comp continuous_subtype_val.continuousWithinAt (fun _ H => NNReal.coe_le_coe.mpr H),?_⟩
    by_cases h : 0<t
    · obtain ⟨l,hl⟩ := hc.2 t (NNReal.coe_pos.mpr h)
      refine ⟨l,hl.comp ?_⟩
      exact (continuous_subtype_val.continuousWithinAt (s := Iio t)).tendsto_nhdsWithin
        (fun s hs => NNReal.coe_lt_coe.mpr hs)
    · have h0 : t=0 := le_antisymm (le_of_not_gt h) zero_le
      subst t
      exact ⟨0,by simp⟩
  refine ⟨⟨hX0,?_,?_,hReg.mono fun _ h => h.1⟩,hXm,hReg.mono fun _ h => h.2,?_⟩
  · intro n t ht
    let A (i : Fin n) := Ioc (t i.castSucc:ℝ) (t i.succ:ℝ) ×ˢ B
    have hDj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h|h
      · exact Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
          (ht (show i.succ ≤ j.castSucc from by exact h)))) _ _
      · exact (Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
          (ht (show j.succ ≤ i.castSucc from by exact h)))) _ _).symm
    have hi := iIndep_prmEvalSigma hd (R := A) hDj
    have H : iIndepFun (fun i : Fin n => W (t i.castSucc) (t i.succ)) P := by
      apply iIndep_of_iIndep_of_le hi
      intro i
      rw [← measurable_iff_comap_le]
      exact (Bridges.finiteNegativePRMWindow hd B hB hBn hBf (t i.castSucc) (t i.succ)
        (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i)))).1
    have hEq (i : Fin n) : W (t i.castSucc) (t i.succ) =ᵐ[P] increment X (t i.castSucc) (t i.succ) :=
      (hInc (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))).symm
    exact H.congr hEq
  · intro s t
    have H := hL0 s (s+t:ℝ≥0) (by exact_mod_cast le_add_of_nonneg_right (zero_le : 0 ≤ t))
    have hE : ((s+t:ℝ≥0):ℝ)-(s:ℝ)=(t:ℝ) := by push_cast; ring
    rw [hE] at H
    have hM : IdentDistrib (increment X s (s+t)) (X t) P P := by
      refine ⟨((hXm _).sub (hXm _)).aemeasurable,(hXm t).aemeasurable,?_⟩
      exact (Measure.map_congr (hInc s (s+t) (le_add_of_nonneg_right zero_le))).trans H.map_eq
    have h₀ : increment X 0 t = X t := by funext ω; simp [increment,hX0]
    rwa [h₀]
  · intro t θ hθ
    simpa only [X,sub_zero] using (hWindow 0 t t.2).2.2 θ hθ
