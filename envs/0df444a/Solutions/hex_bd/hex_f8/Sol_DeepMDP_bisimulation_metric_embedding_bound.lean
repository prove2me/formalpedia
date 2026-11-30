-- Prove2me | solution 1 for DeepMDP.bisimulation_metric_embedding_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:32:10.296334+00:00
-- url     : https://prove2.me/submissions/7488120b-23cc-41b4-9ff2-ad4bd640dca4

import Mathlib
import Definitions.hex_f5.hex_88.Def_DeepMDP_Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DeepMDP

theorem _root_.solution {S Sb A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    [MetricSpace Sb] [MeasurableSpace Sb] [BorelSpace Sb] [SecondCountableTopology Sb]
    [CompleteSpace Sb]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (R : S → A → ℝ) (P : A → Kernel S S) (Rb : Sb → A → ℝ) (Pb : A → Kernel Sb Sb) (γ : ℝ)
    (φ : S → Sb) (hM : IsMDP R P γ) (hMb : IsMDP Rb Pb γ)
    (KRb KPb : ℝ≥0) (hLip : IsLipschitzMDP Rb Pb KRb KPb) (hA1 : γ * (KPb : ℝ) < 1) (s : S) :
    bisimMetric (joinReward R Rb) (joinTrans P Pb) γ (.inl s) (.inr (φ s)) ≤
      rewardLossGlobal R Rb φ +
        ENNReal.ofReal γ * transLossGlobal P Pb φ * ENNReal.ofReal (KRb / (1 - γ * KPb)) := by
  classical
  haveI : Nonempty Sb := ⟨φ s⟩
  haveI : Nonempty S := ⟨s⟩
  have liftTriple (μ : Measure (Sb × Sb)) [IsProbabilityMeasure μ] (c : Measure (Sb × Sb))
      (f : (Sb × Sb) → Sb) (hf : Measurable f) (hc : c.map Prod.fst = μ.map f) :
      ∃ p : Measure ((Sb × Sb) × Sb), p.map Prod.fst = μ ∧
        p.map (fun z => (f z.1, z.2)) = c := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.map f))
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    let κ := c.condKernel
    let p := μ.compProd (κ.comap f hf)
    let g := fun z : (Sb × Sb) × Sb => (f z.1, z.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine ⟨p, Measure.fst_compProd _ _, ?_⟩
    change p.map g = c
    calc
      _ = (μ.map f).compProd κ := by
        apply Measure.ext_prod
        intro u v hu hv
        rw [Measure.map_apply hg (hu.prod hv)]
        change p ((f ⁻¹' u) ×ˢ v) = _
        rw [show p = μ.compProd (κ.comap f hf) from rfl, Measure.compProd_apply_prod (hf hu) hv,
          Measure.compProd_apply_prod hu hv, setLIntegral_map hu (κ.measurable_coe hv) hf]
        rfl
      _ = c := by rw [← hc]; exact c.disintegrate _
  let cost := fun c : Measure (Sb × Sb) => ∫⁻ z, edist z.1 z.2 ∂c
  have mcost : Measurable (fun z : Sb × Sb => edist z.1 z.2) := by fun_prop
  have triangle (μ ν η : Measure Sb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      [IsProbabilityMeasure η] : wasserstein μ η ≤ wasserstein μ ν + wasserstein ν η := by
    unfold wasserstein transportCost
    simp only [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun d hd => le_iInf₂ fun c hc => ?_
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.1.symm ▸ inferInstanceAs (IsProbabilityMeasure μ)
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    obtain ⟨p, hfirst, hlast⟩ := liftTriple c d Prod.snd measurable_snd (hd.1.trans hc.2.symm)
    let g := fun z : (Sb × Sb) × Sb => (z.1.1,z.2)
    let k := fun z : (Sb × Sb) × Sb => (z.1.2,z.2)
    have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hk : Measurable k := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have join : IsCoupling μ η (p.map g) := by
      constructor
      · rw [Measure.map_map measurable_fst hg, ← hc.1, ← hfirst, Measure.map_map measurable_fst measurable_fst]
        rfl
      · rw [Measure.map_map measurable_snd hg, ← hd.2, ← hlast,
          Measure.map_map measurable_snd hk]
        rfl
    refine (iInf₂_le (p.map g) join).trans ?_
    rw [lintegral_map mcost hg]
    calc
      _ ≤ ∫⁻ z, edist z.1.1 z.1.2 + edist z.1.2 z.2 ∂p :=
        lintegral_mono fun z => edist_triangle z.1.1 z.1.2 z.2
      _ = cost c + cost d := by
        rw [lintegral_add_left (f := fun z : (Sb × Sb) × Sb => edist z.1.1 z.1.2) (by fun_prop)]
        unfold cost
        rw [← hfirst, ← hlast, lintegral_map mcost measurable_fst, lintegral_map mcost hk]
  have liftOrig (μ : Measure (S)) [IsProbabilityMeasure μ] (c : Measure (Sb × Sb))
      (f : (S) → Sb) (hf : Measurable f) (hc : c.map Prod.fst = μ.map f) :
      ∃ p : Measure ((S) × Sb), p.map Prod.fst = μ ∧
        p.map (fun z => (f z.1, z.2)) = c := by
    haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.symm ▸ inferInstanceAs (IsProbabilityMeasure (μ.map f))
    haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
    let κ := c.condKernel
    let p := μ.compProd (κ.comap f hf)
    let g := fun z : (S) × Sb => (f z.1, z.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine ⟨p, Measure.fst_compProd _ _, ?_⟩
    change p.map g = c
    calc
      _ = (μ.map f).compProd κ := by
        apply Measure.ext_prod
        intro u v hu hv
        rw [Measure.map_apply hg (hu.prod hv)]
        change p ((f ⁻¹' u) ×ˢ v) = _
        rw [show p = μ.compProd (κ.comap f hf) from rfl, Measure.compProd_apply_prod (hf hu) hv,
          Measure.compProd_apply_prod hu hv, setLIntegral_map hu (κ.measurable_coe hv) hf]
        rfl
      _ = c := by rw [← hc]; exact c.disintegrate _
  let U := S ⊕ Sb
  let inj : S × Sb → U × U := fun z => (Sum.inl z.1, Sum.inr z.2)
  have hJ : Measurable inj := (measurable_inl.comp measurable_fst).prodMk
    (measurable_inr.comp measurable_snd)
  have mapCost (t : S) (y : Sb) (b : A) (c : Measure (S × Sb))
      (h₁ : c.map Prod.fst = P b t) (h₂ : c.map Prod.snd = Pb b y)
      (d : U → U → ℝ≥0∞) :
      transportCost d (joinTrans P Pb (.inl t) b) (joinTrans P Pb (.inr y) b) ≤
        ∫⁻ z, d (.inl z.1) (.inr z.2) ∂c := by
    have hc : IsCoupling (joinTrans P Pb (.inl t) b) (joinTrans P Pb (.inr y) b)
        (c.map inj) := by
      constructor
      · change (c.map inj).map Prod.fst = (P b t).map Sum.inl
        rw [Measure.map_map measurable_fst hJ, ← h₁, Measure.map_map measurable_inl measurable_fst]
        rfl
      · change (c.map inj).map Prod.snd = (Pb b y).map Sum.inr
        rw [Measure.map_map measurable_snd hJ, ← h₂, Measure.map_map measurable_inr measurable_snd]
        rfl
    exact (iInf₂_le (c.map inj) hc).trans (lintegral_map_le (fun z => d z.1 z.2) inj)
  haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
  haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
  haveI (t : S) (b : A) : IsProbabilityMeasure (embedTrans P φ t b) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  let F := ENNReal.ofReal (1-γ)
  let G := ENNReal.ofReal γ
  let d := (KRb : ℝ)/(1-γ*KPb)
  let D := ENNReal.ofReal d
  let k := F*D
  let L := rewardLossGlobal R Rb φ
  let T := transLossGlobal P Pb φ
  let E := L + G*T*D
  have f0 := (sub_pos.mpr hMb.1.2).le
  have d0 : 0 ≤ d := div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr hA1).le
  have fg : F+G=1 := by
    rw [show F+G=ENNReal.ofReal (1-γ)+ENNReal.ofReal γ from rfl, ← ENNReal.ofReal_add f0 hMb.1.1]
    simp
  have hDreal : (KRb : ℝ)+γ*d*KPb=d := by
    dsimp [d]
    field_simp [ne_of_gt (sub_pos.mpr hA1)]
    <;> ring
  have hk : F*(KRb : ℝ≥0∞) + G*k*KPb=k := by
    have h := congrArg ENNReal.ofReal hDreal
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg hMb.1.1 d0) (NNReal.coe_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg hMb.1.1 d0), ENNReal.ofReal_mul hMb.1.1,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
    change ↑KRb + G*D*↑KPb = D at h
    calc
      _ = F*((KRb : ℝ≥0∞)+G*D*KPb) := by dsimp [k]; ring
      _ = _ := by rw [h]
  have hE : F*L+G*E+G*k*T=E := by
    calc
      _ = (F+G)*L+(F+G)*(G*T*D) := by dsimp [E,k]; ring
      _ = _ := by rw [fg,one_mul,one_mul]
  have kFin : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let J := joinTrans P Pb
  let r := joinReward R Rb
  have iter (n : ℕ) (t : S) (y : Sb) :
      bisimIter r J γ n (.inl t) (.inr y) ≤ E+k*edist (φ t) y := by
    induction n generalizing t y with
    | zero => exact bot_le
    | succ n ih =>
      apply iSup_le
      intro b
      let μ := embedTrans P φ t b
      let ν := Pb b y
      have transition : wasserstein μ ν ≤ T+(KPb : ℝ≥0∞)*edist (φ t) y :=
        (triangle μ (Pb b (φ t)) ν).trans (add_le_add
          (show wasserstein μ (Pb b (φ t)) ≤ T from le_iSup₂_of_le t b le_rfl)
          ((hLip b).2 _ _))
      have along (c : Measure (Sb × Sb)) (hc : IsCoupling μ ν c) :
          transportCost (bisimIter r J γ n) (J (.inl t) b) (J (.inr y) b) ≤ E+k*cost c := by
        obtain ⟨p,hp,hmap⟩ := liftOrig (P b t) c φ Measurable.of_discrete hc.1
        let g := fun z : S × Sb => (φ z.1,z.2)
        have hg : Measurable g := (Measurable.of_discrete.comp measurable_fst).prodMk measurable_snd
        have ps : p.map Prod.snd = ν := by
          rw [← hc.2, ← hmap, Measure.map_map measurable_snd hg]
          rfl
        haveI : IsProbabilityMeasure (p.map Prod.fst) := hp.symm ▸ inferInstanceAs (IsProbabilityMeasure (P b t))
        haveI : IsProbabilityMeasure p := Measure.isProbabilityMeasure_of_map Prod.fst
        refine (mapCost t y b p hp ps _).trans ?_
        refine (lintegral_mono (μ := p) fun z => ih z.1 z.2).trans_eq ?_
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ kFin, lintegral_const,
          measure_univ, mul_one]
        unfold cost
        rw [← hmap, lintegral_map mcost hg]
      have tc : transportCost (bisimIter r J γ n) (J (.inl t) b) (J (.inr y) b) ≤ E+k*wasserstein μ ν := by
        by_cases h : k=0
        · simpa only [h,zero_mul] using along (μ.prod ν) ⟨Measure.fst_prod,Measure.snd_prod⟩
        · unfold wasserstein transportCost
          simp only [ENNReal.mul_iInf_of_ne h kFin, ENNReal.add_iInf]
          exact le_iInf₂ along
      have rew : edist (R t b) (Rb y b) ≤ L+(KRb : ℝ≥0∞)*edist (φ t) y := by
        refine (edist_triangle _ (Rb (φ t) b) _).trans (add_le_add ?_ ((hLip b).1 _ _))
        rw [edist_dist, Real.dist_eq]
        exact le_iSup₂_of_le t b le_rfl
      change ENNReal.ofReal ((1-γ)*|R t b-Rb y b|)+G*_ ≤ _
      rw [ENNReal.ofReal_mul f0, ← Real.dist_eq, ← edist_dist]
      calc
        _ ≤ F*(L+(KRb : ℝ≥0∞)*edist (φ t) y)+G*(E+k*(T+(KPb : ℝ≥0∞)*edist (φ t) y)) :=
          add_le_add (mul_le_mul_right rew _) (mul_le_mul_right (tc.trans
            (add_le_add_right (mul_le_mul_right transition _) _)) _)
        _ = (F*L+G*E+G*k*T)+(F*(KRb : ℝ≥0∞)+G*k*KPb)*edist (φ t) y := by ring
        _ = _ := by rw [hk,hE]
  apply iSup_le
  intro n
  simpa only [edist_self, mul_zero, add_zero] using iter n s (φ s)

end DeepMDP
