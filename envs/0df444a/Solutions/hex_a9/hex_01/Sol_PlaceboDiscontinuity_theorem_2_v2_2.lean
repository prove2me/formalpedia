-- Prove2me | solution 2 for PlaceboDiscontinuity.theorem_2_v2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:26.965093+00:00
-- url     : https://prove2.me/submissions/039c02fe-2d20-4bf3-aa57-044e8ffefe22

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
universe u v w r p
private abbrev Latent := PUnit.{u+1}
private abbrev Wnoise := PUnit.{w+1}
private abbrev Anoise := PUnit.{r+1}
private abbrev Ynoise := ULift.{v} ℝ
private instance : MeasurableSingletonClass Ynoise.{v} := by
  constructor
  intro y
  have h : {y} = ULift.down ⁻¹' {y.down} := by ext; simp
  rw [h]; exact measurable_down (measurableSet_singleton _)


-- With no proxies, the universal quantifier in Assumption 7d is empty.
-- A spike has probability |d|^6 near zero and height |d|^{-3}.
private def rootMass (d : ℝ) := (min |d| 1)^3
private def mass (d : ℝ) := (rootMass d)^2
private def spike (d : ℝ) := (rootMass d)⁻¹

private theorem rmPos (d : ℝ) : 0 ≤ rootMass d := by unfold rootMass; positivity
private theorem rmLe (d : ℝ) : rootMass d ≤ 1 :=
  pow_le_one₀ (by positivity) (min_le_right _ _)
private theorem pPos (d : ℝ) : 0 ≤ mass d := sq_nonneg _
private theorem pLe (d : ℝ) : mass d ≤ 1 := pow_le_one₀ (rmPos _) (rmLe _)
private theorem pBound (d : ℝ) : mass d ≤ |d| ^ 6 := by
  rw [mass, rootMass, ← pow_mul]
  exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) _
private theorem spikeVar {d : ℝ} (hd : d ≠ 0) : mass d * (spike d)^2 = 1 := by
  have hr : 0 < rootMass d := by unfold rootMass; positivity
  rw [mass,spike,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]

private def atoms {α : Type*} [MeasurableSpace α] (d : ℝ) (f : ℝ → α) : Measure α :=
  ENNReal.ofReal (1-mass d) • Measure.dirac (f 0) +
    (ENNReal.ofReal (mass d / 2) • Measure.dirac (f (spike d)) +
      ENNReal.ofReal (mass d / 2) • Measure.dirac (f (-spike d)))

private instance atomsProb {α : Type*} [MeasurableSpace α] (d : ℝ) (f : ℝ → α) :
    IsProbabilityMeasure (atoms d f) := by
  constructor
  have h := div_nonneg (pPos d) (by norm_num : (0:ℝ) ≤ 2)
  simp only [atoms,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add h h,add_halves,← ENNReal.ofReal_add (sub_nonneg.mpr (pLe d)) (pPos d),
      sub_add_cancel,ENNReal.ofReal_one]

private theorem atomsMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (d : ℝ) (f : ℝ → α) {g : α → β} (hg : Measurable g) :
    (atoms d f).map g = atoms d (fun y => g (f y)) := by
  simp only [atoms,Measure.map_add _ _ hg,Measure.map_smul,Measure.map_dirac' hg]

private theorem atomInt {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (w : ℝ) (F : α → ℝ) : Integrable F (ENNReal.ofReal w • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem atomsInt {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (d : ℝ) (f : ℝ → α) (F : α → ℝ) : Integrable F (atoms d f) := by
  simp only [atoms,integrable_add_measure,atomInt,and_self]

private theorem atomsE {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (d : ℝ) (f : ℝ → α) (F : α → ℝ) : (∫ x, F x ∂atoms d f) =
    (1-mass d) * F (f 0) + (mass d / 2 * F (f (spike d)) + mass d / 2 * F (f (-spike d))) := by
  rw [atoms,integral_add_measure (atomInt _ _ _) ((atomInt _ _ _).add_measure (atomInt _ _ _)),
    integral_add_measure (atomInt _ _ _) (atomInt _ _ _)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pLe d)),ENNReal.toReal_ofReal (div_nonneg (pPos d) (by norm_num : (0:ℝ) ≤ 2))]

private def atomKernel {α : Type*} [MeasurableSpace α] (f : ℝ → ℝ → α)
    (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2)) : Kernel ℝ α where
  toFun d := atoms d (f d)
  measurable' := by
    have hc (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
        Measurable (fun d => ENNReal.ofReal (a d) • Measure.dirac (f d (b d))) := by
      refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
      simp only [Measure.smul_apply,smul_eq_mul]
      exact ha.ennreal_ofReal.mul ((Measure.measurable_coe hS).comp
        (Measure.measurable_dirac.comp (hf.comp (measurable_id.prodMk hb))))
    have hm : Measurable mass := by unfold mass rootMass; fun_prop
    have hs : Measurable spike := by unfold spike rootMass; fun_prop
    exact (hc _ _ (measurable_const.sub hm) measurable_const).add
      ((hc _ _ (hm.div_const 2) hs).add (hc _ _ (hm.div_const 2) hs.neg))

private instance {α : Type*} [MeasurableSpace α] (f : ℝ → ℝ → α)
    (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2)) : IsMarkovKernel (atomKernel f hf) :=
  ⟨fun d => atomsProb d (f d)⟩

private def treatment (d : ℝ) : ℝ := if 0 < d then 1 else 0
private theorem trMeas : Measurable treatment :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private abbrev Z := Vec 0
private abbrev Mark := ℝ × Z × Z × ℝ
private abbrev Noise := Ynoise.{v} × Wnoise.{w} × Anoise.{r}
private def marks (d y : ℝ) : Mark := (y,0,0,treatment d)
private def noises (y : ℝ) : Noise.{v,w,r} := (ULift.up y,PUnit.unit,PUnit.unit)
private def obsK := atomKernel marks (by have := trMeas; unfold marks; fun_prop)
private def noiseK := atomKernel (fun _ => noises.{v,w,r}) (by unfold noises; exact (measurable_up.comp measurable_snd).prodMk measurable_const)
private instance : IsMarkovKernel obsK := by unfold obsK; infer_instance
private instance : IsMarkovKernel noiseK.{v,w,r} := by unfold noiseK; infer_instance

private def model : Model Z Latent.{u} Z Ynoise.{v} Wnoise.{w} Anoise.{r} where
  dstar := 0
  Y _ _ _ _ y := y.down
  W _ _ _ _ _ := 0
  A d _ _ _ := treatment d
  Yr _ _ _ y := y.down
  measurable_Y := fun _ _ => measurable_down.comp measurable_snd.snd
  measurable_W := by intros; fun_prop
  measurable_A := by intros; fun_prop
  measurable_Yr := fun _ _ => measurable_down.comp measurable_snd
  A_binary := by intros; unfold treatment; split <;> simp
  lawU := Kernel.const ℝ (Measure.dirac PUnit.unit)
  zGivenDU := Kernel.const _ (Measure.dirac 0)
  uGivenDZ := Kernel.const _ (Measure.dirac PUnit.unit)
  noise := noiseK.{v,w,r}.comap Prod.fst measurable_fst
  coherent := by
    intro d
    simp only [Kernel.const_apply,Measure.dirac_bind (measurable_of_countable _),Measure.map_dirac]
  bayes_ac := fun _ _ => Measure.AbsolutelyContinuous.rfl

private def density := (Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ => (1:ℝ))
private def design : Design 0 where
  dstar := 0
  fD := density
  obs := obsK
  fD_measurable := measurable_const.indicator measurableSet_Icc
  fD_nonneg _ := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  fD_total := by
    have he : (fun d => ENNReal.ofReal (density d)) = (Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ => (1:ENNReal)) := by
      ext d; by_cases h : d ∈ Icc (-(1/2:ℝ)) (1/2) <;>
        simp only [density,Set.indicator,h,if_true,if_false,ENNReal.ofReal_one,ENNReal.ofReal_zero]
    rw [he,lintegral_indicator measurableSet_Icc]
    norm_num [Real.volume_Icc]

private theorem obsD (d : ℝ) : design.obs d = atoms d (marks d) := rfl
private theorem lawU (d : ℝ) : model.{u,v,w,r}.lawU d = Measure.dirac PUnit.unit := rfl
private theorem lawZ (d : ℝ) (u : Latent.{u}) : model.{u,v,w,r}.zGivenDU (d,u) = Measure.dirac 0 := rfl
private theorem noiseD (d : ℝ) (z : Z) (u : Latent.{u}) : model.{u,v,w,r}.noise (d,z,u) = atoms d noises.{v,w,r} := rfl
private theorem lawDU (d : ℝ) (u : Latent.{u}) :
    model.{u,v,w,r}.lawDU d u = atoms d (fun y => ((0 : Z),noises.{v,w,r} y)) := by
  rw [Model.lawDU,lawZ,Measure.dirac_bind (measurable_of_countable _),noiseD,atomsMap _ _ (by fun_prop)]
private theorem lawD (d : ℝ) : model.{u,v,w,r}.lawD d = atoms d (fun y => (PUnit.unit,(0 : Z),noises.{v,w,r} y)) := by
  rw [Model.lawD,lawU,Measure.dirac_bind (measurable_of_countable _),lawZ,
    Measure.dirac_bind (measurable_of_countable _),noiseD,atomsMap _ _ (by fun_prop)]
private instance (d : ℝ) : IsProbabilityMeasure (model.{u,v,w,r}.lawD d) := by rw [lawD]; infer_instance
private instance (d : ℝ) (u : Latent.{u}) : IsProbabilityMeasure (model.{u,v,w,r}.lawDU d u) := by rw [lawDU]; infer_instance

private theorem push : Generates model.{u,v,w,r} design := by
  refine ⟨rfl,fun t => ?_⟩
  rw [obsD,lawD]
  change _ = Measure.map (fun p : Latent.{u} × Z × Noise.{v,w,r} => (p.2.2.1.down,0,p.2.1,treatment t)) _
  have hm : Measurable (fun p : Latent.{u} × Z × Noise.{v,w,r} =>
      (p.2.2.1.down,(0:Z),p.2.1,treatment t)) :=
    (measurable_down.comp measurable_snd.snd.fst).prodMk
      (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_const))
  rw [atomsMap _ _ hm]
  rfl

private theorem nearSide {s : Side} {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in sideFilter s, t ∈ sideInt s ε := by
  cases s
  · exact Ioo_mem_nhdsGT he
  · exact Ioo_mem_nhdsLT (neg_lt_zero.mpr he)

private def eps : ℝ := 1/2
private def g : Side → ℝ → ℝ := fun _ _ => 0
private def γ : Side → Vec 0 := 0

private theorem ea (d : ℝ) : model.{u,v,w,r}.EA_D d = treatment d := by
  change (∫ _ : Latent.{u} × Z × Noise.{v,w,r}, treatment d ∂model.{u,v,w,r}.lawD d) = _
  simp

private theorem sharp : model.{u,v,w,r}.IsSharp eps := by
  refine ⟨⟨treatment,fun _ _ _ _ => rfl⟩,fun e he => ?_⟩
  rw [ea,ea,show model.{u,v,w,r}.dstar = 0 from rfl]
  simp [treatment,he.1,he.1.le]

private theorem ass1 : model.{u,v,w,r}.Assumption1 := by
  refine ⟨0,1,?_,?_,zero_ne_one⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < eps by unfold eps; norm_num)] with e he using (sharp.2 e he).1.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < eps by unfold eps; norm_num)] with e he using (sharp.2 e he).2.symm

private theorem ass2 : model.{u,v,w,r}.Assumption2 eps univ := by
  refine ⟨?_,⟨fun _ => Measure.dirac PUnit.unit,?_⟩,?_,?_,⟨fun _ _ => 0,measurable_const,?_⟩,
    ⟨fun d _ => treatment d, fun _ => measurable_const,?_⟩⟩
  · intro d _ z _ u
    rw [noiseD,lawDU,atomsMap _ _ (by fun_prop),atomsMap _ _ (by fun_prop)]
  · intro d _ z _ u
    have he : (fun x : Noise.{v,w,r} => x.2.1) = fun _ => PUnit.unit := by ext
    rw [he,Measure.map_const]; simp
  · intro d _; rw [lawU,lawU]; exact ⟨.rfl,.rfl⟩
  · intros; exact Eventually.of_forall fun _ => rfl
  · intros; exact Eventually.of_forall fun _ => rfl
  · intros; exact Eventually.of_forall fun _ => rfl

private theorem ass3 : model.{u,v,w,r}.Assumption3 eps := by
  intro d _ u
  have he : (fun p : Latent.{u} × Z × Noise.{v,w,r} => p.2.2.2.2) = fun _ => PUnit.unit := by ext
  rw [he,Measure.map_const,measure_univ,one_smul,Measure.prod_dirac,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem mom (d : ℝ) (u : Latent.{u}) (a : ℝ) : model.{u,v,w,r}.EYr_DU a d u = 0 := by
  change (∫ p, p.2.1.down ∂model.{u,v,w,r}.lawDU d u) = 0
  rw [lawDU,atomsE]; simp only [noises]; ring

private theorem ass4 : model.{u,v,w,r}.Assumption4 eps := by
  refine ⟨fun a _ u => ?_,fun a _ d _ u => ?_,?_⟩
  · simp only [mom]; exact continuousOn_const
  · rw [lawDU]; exact atomsInt _ _ _
  · rw [lawD]; exact atomsInt _ _ _

private theorem ass5 : ∃ hp hm, model.{u,v,w,r}.IsBridgePlus eps hp ∧ model.{u,v,w,r}.IsBridgeMinus eps hm ∧ Eq1AS model.{u,v,w,r} eps hp hm g γ := by
  have hb (d : ℝ) : ∀ᵐ u ∂model.{u,v,w,r}.lawU d, model.{u,v,w,r}.EY_DU d u = ∫ _ : Z, (0:ℝ) ∂model.{u,v,w,r}.lawW_DU d u := by
    refine Eventually.of_forall fun u => ?_
    rw [integral_zero]; exact mom d u 0
  refine ⟨fun _ _ => 0,fun _ _ => 0,⟨measurable_const,⟨0,by simp⟩,fun d _ => hb d⟩,
    ⟨measurable_const,⟨0,by simp⟩,fun d _ => hb d⟩,?_,?_⟩ <;>
    intro d _ <;> exact Eventually.of_forall fun w => by simp [g,γ]

private theorem cutoff : model.{u,v,w,r}.PlaceboOutcomeAtCutoff eps := by
  intro d _
  refine Eventually.of_forall fun u => ?_
  change Measure.map (fun _ => (0:Z)) (model.{u,v,w,r}.lawDU model.{u,v,w,r}.dstar u) = Measure.map (fun _ => (0:Z)) (model.{u,v,w,r}.lawDU d u)
  simp [Measure.map_const]


private theorem mean (t : ℝ) : design.muY t = 0 := by
  unfold Design.muY Design.condE
  rw [obsD,atomsE]; simp only [marks]; ring

private theorem inSide {s : Side} {t : ℝ} (ht : t ∈ sideInt s eps) : t ≠ 0 := by
  cases s
  · exact (show 0 < t from ht.1).ne'
  · exact (show t < 0 from ht.2).ne

private theorem second {t : ℝ} (ht : t ≠ 0) : design.condE (fun y => y.1^2) (design.dstar+t) = 1 := by
  rw [Design.condE,show design.dstar = 0 from rfl,zero_add,obsD,atomsE]
  simp only [marks]
  linarith only [spikeVar ht,show (1-mass t)*0^2 + (mass t / 2 * spike t ^2 + mass t /2 * (-spike t)^2) =
    mass t * spike t ^2 by ring]

private theorem variance (s : Side) (t : ℝ) (ht : t ∈ sideInt s eps) : design.sigma2Y (g s) (γ s) t = 1 := by
  simpa only [Design.sigma2Y,Design.epsY,g,γ,Pi.zero_apply,dotProduct_zero,sub_zero] using second (inSide ht)

private theorem ass7 : design.Assumption7 eps g γ := by
  refine ⟨?_,?_,?_,⟨1,one_pos,1,fun _ _ _ j => Fin.elim0 j⟩⟩
  · refine ⟨⟨contDiffOn_const,⟨0,by simp [g]⟩⟩,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,?_,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    rw [show design.muY = fun _ => 0 from funext mean]
    exact ⟨contDiffOn_const,⟨0,by simp⟩⟩
  · intro s
    refine ⟨⟨continuousOn_const.congr (variance s),⟨1,one_pos,fun t ht => (variance s t ht).ge⟩⟩,
      fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  · have h (x) (hx : x ∈ Dnbhd design.dstar eps) : design.fD x = 1 := by
      change density x = 1
      have hx' : x ∈ Icc (-(1/2:ℝ)) (1/2) := by
        change x ∈ Ioo (0-1/2:ℝ) 0 ∪ Ioo 0 (0+1/2:ℝ) at hx
        rcases hx with h | h <;> constructor <;> linarith [h.1,h.2]
      exact indicator_of_mem hx' _
    exact ⟨⟨1,fun x hx => by rw [h x hx,abs_one]⟩,continuousOn_const.congr h,fun x hx => by rw [h x hx]; exact one_ne_zero⟩

private theorem coord (s : Side) (i j : Coord 0) {t : ℝ} (ht : t ≠ 0) :
    design.coordMoment (g s) (γ s) i j t = 1 := by
  have hz (x : Option (Fin 0)) : x = none := by cases x with | none => rfl | some j => exact Fin.elim0 j
  simpa only [Design.coordMoment, hz i.zIdx, hz j.zIdx, hz i.wRes, hz j.wRes, mul_one,
    Design.epsY,g,γ,Pi.zero_apply,dotProduct_zero,sub_zero,← sq] using second ht

private theorem coordLim (s : Side) (i j : Coord 0) :
    Tendsto (design.coordMoment (g s) (γ s) i j) (sideFilter s) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nearSide (s := s) (show 0 < eps by unfold eps; norm_num)] with t ht using (coord s i j (inSide ht)).symm

private theorem densityLim (s : Side) : Tendsto (fun t => design.fD (design.dstar+t)) (sideFilter s) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have ht : ∀ᶠ t in sideFilter s, t ∈ Ioo (-(1/2:ℝ)) (1/2) := by
    cases s <;> exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [ht] with t h
  change 1 = density (0+t)
  rw [zero_add]; exact (indicator_of_mem (Ioo_subset_Icc_self h) (fun _ => (1:ℝ))).symm

private theorem designUI : design.DesignUI eps := by
  refine ⟨?_,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  intro η hη
  refine ⟨η⁻¹,fun d hd => ?_⟩
  rw [obsD,← integral_indicator (measurableSet_lt measurable_const (by fun_prop)),atomsE]
  have hr := rmPos d
  have hs : 0 ≤ spike d := inv_nonneg.mpr hr
  have hη' := inv_pos.mpr hη
  by_cases h : η⁻¹ < spike d
  · have hp : 0 < rootMass d := lt_of_le_of_ne hr (Ne.symm (by
      intro h0; simp [spike,h0,hη'.not_gt] at h))
    have hr' : rootMass d < η := (inv_lt_inv₀ hη hp).mp h
    simp only [Set.indicator, mem_ofPred_eq,marks,abs_zero,abs_neg,abs_of_nonneg hs,if_pos h,if_neg hη'.not_gt]
    refine lt_of_eq_of_lt ?_ hr'
    unfold mass spike; field_simp; ring
  · simp [Set.indicator,marks,abs_of_nonneg hs,h,hη,hη'.not_gt]

private def box := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))

private theorem boxZero {x : ℝ} (hx : 1 < |x|) : box x = 0 :=
  indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun h => hx.not_ge (abs_le.mpr h)) _

private theorem ass8 : Assumption8 box := by
  refine ⟨fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,?_,⟨1,?_⟩,?_,
    ⟨1,fun _ h => boxZero h⟩,measurable_const.indicator measurableSet_Icc⟩
  · intro u
    have h : -u ∈ Icc (-1:ℝ) 1 ↔ u ∈ Icc (-1:ℝ) 1 := by
      rw [mem_Icc,mem_Icc,← abs_le,← abs_le,abs_neg]
    simp only [box,Set.indicator,h]
  · intro u; unfold box Set.indicator; split <;> norm_num
  · have hc : box =ᶠ[𝓝 (0:ℝ)] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with x hx
      exact indicator_of_mem (Ioo_subset_Icc_self hx) _
    exact continuousAt_const.congr hc.symm

private instance : IsProbabilityMeasure design.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact design.fD_total
private instance : IsProbabilityMeasure design.law := by unfold Design.law; infer_instance
private abbrev Space := ℕ → ULift.{p} (Obs 0)
private def draw := design.law.map (ULift.up : Obs 0 → ULift.{p} (Obs 0))
private instance : IsProbabilityMeasure draw.{p} := Measure.isProbabilityMeasure_map measurable_up.aemeasurable
private def prob : Measure Space.{p} := Measure.infinitePi (fun _ => draw)
private instance : IsProbabilityMeasure prob.{p} := by unfold prob; infer_instance
private def X (i : ℕ) (ω : Space.{p}) := (ω i).down
private theorem iid : IsIIDSample prob.{p} X design := by
  refine ⟨inferInstance,fun i => measurable_down.comp (measurable_pi_apply i),?_,?_⟩
  · intro i
    change Measure.map (ULift.down ∘ Function.eval i) prob.{p} = _
    rw [← Measure.map_map measurable_down (measurable_pi_apply i),prob,Measure.infinitePi_map_eval,
      draw,Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => draw) (X := fun _ => ULift.down) (fun _ => measurable_down)

private theorem conditions : Thm2Conditions model.{u,v,w,r} design prob.{p} X eps univ box 1 1 g γ where
  eps_pos := by unfold eps; norm_num
  support := ⟨MeasurableSet.univ,by simp⟩
  a1 := ass1
  a2 := ass2
  a3 := ass3
  a4 := ass4
  a5 := ass5
  a7 := ass7
  a8 := ass8
  gen := push
  ch_pos := one_pos
  cb_pos := one_pos
  sample := iid
  meansIntegrable := by
    intro d _
    rw [obsD]
    exact ⟨atomsInt _ _ _,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  meanLimits := by
    intro s
    exact ⟨⟨_,densityLim s⟩,⟨0,by rw [show design.muY = fun _ => 0 from funext mean]; exact tendsto_const_nhds⟩,
      fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  biasLimits := by
    refine ⟨fun s => ⟨?_,fun j => Fin.elim0 j⟩,fun i j => ⟨_,coordLim _ _ _⟩,fun i j => ⟨_,coordLim _ _ _⟩⟩
    intro m _
    have he : iteratedDeriv m (g s) = fun _ => 0 := funext fun _ => iteratedDeriv_fun_const_zero
    rw [he]; exact ⟨0,tendsto_const_nhds⟩

private theorem freq (s : Side) : design.fSide s = 1 := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  exact (densityLim s).limUnder_eq

private theorem kernelInt (s : Side) (k : ℕ) : kgam box s k 1 =
    (match s with | .plus => 1 | .minus => (-1:ℝ)^k) / (k+1:ℝ) := by
  have he : (fun u : ℝ => u^k * box u^1) = (Icc (-1:ℝ) 1).indicator (fun u => u^k) := by
    funext u; by_cases hu : u ∈ Icc (-1:ℝ) 1 <;> simp [box,hu]
  rw [kgam,he,setIntegral_indicator measurableSet_Icc]
  cases s with
  | plus =>
    have hi : halfLine Side.plus ∩ Icc (-1:ℝ) 1 = Ioc 0 1 := by
      ext u; simp only [halfLine,mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]; constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,by linarith [h.1],h.2⟩
    rw [hi,← intervalIntegral.integral_of_le zero_le_one,integral_pow]; simp
  | minus =>
    have hi : halfLine Side.minus ∩ Icc (-1:ℝ) 1 = Ico (-1) 0 := by
      ext u; simp only [halfLine,mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]; constructor
      · exact fun h => ⟨h.2.1,h.1⟩
      · exact fun h => ⟨h.2,h.1,by linarith [h.2]⟩
    rw [hi,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),integral_pow]
    simp [pow_succ]

private theorem gram1 (s : Side) : IsUnit (design.Gamma1 box s).det := by
  rw [isUnit_iff_ne_zero,det_fin_two]
  cases s <;> norm_num [Design.Gamma1,freq,kernelInt]
private theorem gram2 (s : Side) : IsUnit (design.Gamma2 box s).det := by
  rw [isUnit_iff_ne_zero,det_fin_three]
  cases s <;> norm_num [Design.Gamma2,freq,kernelInt]
private theorem ps1 (s : Side) : IsUnit (design.Psi1 box s).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumEmpty (Fin 2) (Fin 0)).symm]
  exact gram1 s
private theorem ps2 (s : Side) : IsUnit (design.Psi2 box s).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumEmpty (Fin 3) (Fin 0)).symm]
  exact gram2 s

private theorem units : (∀ s : Side, IsUnit (design.Gamma1 box s).det ∧ IsUnit (design.Psi1 box s).det ∧
    IsUnit (design.Psi2 box s).det) ∧ IsUnit (design.Gamma2 box Side.plus).det :=
  ⟨fun s => ⟨gram1 s,ps1 s,ps2 s⟩,gram2 _⟩

private def Arow (s : Side) : Fin 2 ⊕ Fin 0 → ℝ :=
  Sum.elim ![4, match s with | .plus => -6 | .minus => 6] Fin.elim0
private def Brow (s : Side) : Fin 3 ⊕ Fin 0 → ℝ :=
  Sum.elim (fun i => if i.val = 0 then 30 else if i.val = 1 then
    (match s with | .plus => -180 | .minus => 180) else 180) Fin.elim0

private theorem inv1 (s : Side) : design.eW ᵥ* (design.Psi1 box s)⁻¹ = Arow s := by
  have hw : Arow s ᵥ* design.Psi1 box s = design.eW := by
    funext i
    rcases i with i|i
    · cases s <;> fin_cases i <;> norm_num [vecMul,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
        Arow,Design.Psi1,freq,kernelInt,Design.eW]
    · exact Fin.elim0 i
  rw [← hw,vecMul_vecMul,mul_nonsing_inv _ (ps1 s),vecMul_one]

private theorem inv2 (s : Side) (i : Fin 3 ⊕ Fin 0) :
    (design.Psi2 box s)⁻¹ (Sum.inl 2) i = Brow s i := by
  have hw : Brow s ᵥ* design.Psi2 box s = Pi.single (Sum.inl 2) 1 := by
    funext j
    rcases j with j|j
    · cases s <;> fin_cases j <;> norm_num [vecMul,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_three,
        Brow,Design.Psi2,freq,kernelInt,Pi.single_apply] <;> simp +decide <;> norm_num
    · exact Fin.elim0 j
  have he := congrArg (fun r => r ᵥ* (design.Psi2 box s)⁻¹) hw
  simp only [vecMul_vecMul,mul_nonsing_inv _ (ps2 s),vecMul_one,single_vecMul] at he
  simpa using (congrFun he i).symm

private theorem coeff (s : Side) :
    design.eW ⬝ᵥ ((design.Psi1 box s)⁻¹ *ᵥ design.Omega box s) = -1/6 := by
  rw [dotProduct_mulVec,inv1]
  cases s <;> norm_num [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Arow,Design.Omega,freq,kernelInt]

private theorem covEntry {ι : Type} (c : ι → Coord 0) (s : Side) (i j : ι) :
    design.SigmaX c box 1 s (g s) (γ s) i j = kgam box s ((c i).pow + (c j).pow) 1 := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  rw [Design.SigmaX, freq,one_mul,sideLim,(coordLim s _ _).limUnder_eq,mul_one,kgam]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  by_cases hu : u ∈ Icc (-1:ℝ) 1 <;> simp [coordKernel,box,hu,pow_add]

set_option maxHeartbeats 2500000 in
private theorem limitingVariance : design.Vvar box 1 1 g γ = 18 := by
  rw [Design.Vvar,div_one]
  unfold Design.SigmaXP Design.SigmaXM
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,
    Fintype.sum_empty,add_zero]
  norm_num [Design.sP,Design.sM,inv1,inv2,coeff,covEntry,coordP,coordM,kernelInt,Arow,Brow]
  simp +decide
  norm_num

private theorem bandwidth {c : ℝ} (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private def window (h : ℝ) : Set (Obs 0) := {o | |o.D| ≤ h ∧ o.Y ≠ 0}
private theorem windowMeas (h : ℝ) : MeasurableSet (window h) :=
  (measurableSet_le measurable_fst.abs measurable_const).inter
    (measurableSet_eq_fun measurable_snd.fst measurable_const).compl

private theorem windowLaw (h : ℝ) : design.law (window h) ≤ ENNReal.ofReal (h^6) := by
  rw [Design.law, Measure.compProd_apply (windowMeas _)]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (h^6)) ?_) (by simp)
  intro d
  change design.obs d (Prod.mk d ⁻¹' window h) ≤ ENNReal.ofReal (h^6)
  by_cases hd : |d| ≤ h
  · have hp : mass d ≤ h^6 := (pBound d).trans (pow_le_pow_left₀ (abs_nonneg _) hd 6)
    apply le_trans _ (ENNReal.ofReal_le_ofReal hp)
    let S := Prod.mk d ⁻¹' window h
    have h0 : marks d 0 ∉ S := by simp [S,window,Obs.Y,marks]
    have hle (y : ℝ) : Measure.dirac (marks d y) S ≤ 1 := prob_le_one
    rw [obsD,atoms,Measure.add_apply,Measure.smul_apply,Measure.add_apply,Measure.smul_apply,
      Measure.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    change ENNReal.ofReal _ * Measure.dirac (marks d 0) S + _ ≤ _
    rw [Measure.dirac_apply _ S,indicator_of_notMem h0,mul_zero,zero_add]
    have hhalf := div_nonneg (pPos d) (by norm_num : (0:ℝ) ≤ 2)
    exact (add_le_add (mul_le_of_le_one_right' (hle _)) (mul_le_of_le_one_right' (hle _))).trans_eq
      (by rw [← ENNReal.ofReal_add hhalf hhalf,add_halves])
  · have he : Prod.mk d ⁻¹' window h = (∅ : Set Mark) := by ext y; simp [window,Obs.D,hd]
    rw [he,measure_empty]; exact bot_le

private def bad (n : ℕ) : Set Space.{p} := ⋃ i ∈ Finset.range n, X i ⁻¹' window (bwSeq 1 n)
private theorem rare : Tendsto (fun n => prob.{p} (bad n)) atTop (𝓝 0) := by
  have hb (n : ℕ) : prob.{p} (bad n) ≤ ENNReal.ofReal (bwSeq 1 n) := by
    by_cases hn : n = 0
    · simp [hn,bad]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let h := bwSeq 1 n
    have hp : 0 < h := by unfold h bwSeq; positivity
    have hpow : h ^ 5 = 1 / (n:ℝ) := by
      rw [show h = 1 * (n : ℝ) ^ (-(1/5 : ℝ)) from rfl,mul_pow,← Real.rpow_mul_natCast hn'.le]
      norm_num [div_eq_mul_inv,Real.rpow_neg hn'.le]
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (h^6) := by
        apply Finset.sum_le_sum; intro i _
        rw [← Measure.map_apply (iid.{p}.2.1 i) (windowMeas _),iid.{p}.2.2.1 i]
        exact windowLaw h
      _ = ENNReal.ofReal h := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hn'.le,pow_succ,hpow]
        field_simp
  have h0 := ENNReal.tendsto_ofReal (tendsto_nhdsWithin_iff.mp (bandwidth one_pos)).1
  rw [ENNReal.ofReal_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) hb

private def tune := tuningAt box design.dstar 1 1
private theorem outside {n : ℕ} (hn : 0 < n) {ω : Space.{p}} (hω : ω ∉ bad n) (i : ℕ) (hi : i ∈ Finset.range n) :
    (X i ω).Y = 0 ∨ (1 < |(X i ω).D| / bwSeq 1 n ∧ 1 < |(X i ω).D / bwSeq 1 n|) := by
  by_cases h : (X i ω).Y = 0
  · exact Or.inl h
  have hp : 0 < bwSeq 1 n := by unfold bwSeq; positivity
  have ht : bwSeq 1 n < |(X i ω).D| := by
    by_contra! he
    exact hω (mem_biUnion hi (show X i ω ∈ window (bwSeq 1 n) from ⟨he,h⟩))
  right; rw [abs_div,abs_of_pos hp]; exact ⟨(one_lt_div hp).mpr ht,(one_lt_div hp).mpr ht⟩

private theorem vanish {n : ℕ} (hn : 0 < n) {ω : Space.{p}} (hω : ω ∉ bad n) (s : Side) (c : Coord 0)
    (r : Obs 0 → ℝ) (hr : ∀ o, r o = o.Y) (rw : Fin 0 → Obs 0 → ℝ) (i : ℕ) (hi : i ∈ Finset.range n) :
    (tune n).scoreCoord s c r rw (X i ω) = 0 := by
  have hw : c.wRes = none := by cases c.wRes with | none => rfl | some j => exact Fin.elim0 j
  have hd : design.dstar = 0 := rfl
  rcases outside hn hω i hi with h | h
  · simp [Tuning.scoreCoord,hw,hr,h]
  · simp [Tuning.scoreCoord,tune,tuningAt,hd,boxZero h.2]

private theorem noVariance : ¬ ConvInProb prob.{p} (fun n ω => (tune n).VHat γ (path X ω) n) (design.Vvar box 1 1 g γ) := by
  have hV {n : ℕ} (hn : 0 < n) {ω : Space.{p}} (hω : ω ∉ bad n) : (tune n).VHat γ (path X ω) n = 0 := by
    let T := tune n
    let x := path X ω
    have hd : design.dstar = 0 := rfl
    have hpi (s : Side) : T.piHatFull s x n = 0 := by
      unfold Tuning.piHatFull Tuning.avg
      rw [Finset.sum_eq_zero,smul_zero,mulVec_zero]
      intro i hi
      rcases outside hn hω i hi with h | h
      · simp [x,path,h]
      · have hz := boxZero (h.1.trans_le (le_abs_self _))
        simp [T,tune,tuningAt,Tuning.wt,x,path,hd,hz]
    have hr (s : Side) (o : Obs 0) : T.residYHat s x n o = o.Y := by
      have hpi' : T.piHat s x n = 0 := by ext i; simp [Tuning.piHat,hpi]
      simp [Tuning.residYHat,hpi',dotProduct]
    have hsig {ι : Type} (c : ι → Coord 0) (s : Side) : T.SigmaHat c s x n = 0 := by
      ext i j
      rw [Tuning.SigmaHat,Matrix.zero_apply,Finset.sum_eq_zero,mul_zero]
      intro k hk
      exact mul_eq_zero_of_left (vanish hn hω s (c i) _ (hr s) (T.residWHat x n) k hk) _
    change T.VHat γ x n = 0
    simp [Tuning.VHat,hsig]
  rw [limitingVariance]
  intro h
  have hbad := h 1 one_pos
  have hne : Tendsto (fun n => prob.{p} {ω | 1 ≤ |(tune n).VHat γ (path X ω) n - 18|} + prob.{p} (bad n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hbad.add rare
  obtain ⟨n,hn,hlt⟩ := ((eventually_gt_atTop 0).and (hne.eventually (gt_mem_nhds (show (0:ENNReal) < 1 from one_pos)))).exists
  apply not_le_of_gt hlt
  refine le_trans ?_ (measure_union_le _ _)
  rw [← show prob.{p} univ = 1 from measure_univ]
  apply measure_mono
  intro ω _
  by_cases hω : ω ∈ bad n
  · exact Or.inr hω
  · left; simp [hV hn hω]

private theorem uniformCounterexample : ¬ (∀ {Ω : Type p} [MeasurableSpace Ω] {q : ℕ} {𝒰 : Type u} {Hy : Type v} {Hw : Type w} {Ha : Type r}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hsharp : M.IsSharp ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det),
    ConvInDistNormal P (fun n ω => Real.sqrt (n * (bwSeq ch n)) * ((tuningAt K O.dstar ch cb n).tauHatRbc (path X ω) n - M.tau0))
        (O.Vvar K ch cb g γ) ∧
      ConvInProb P (fun n ω => (tuningAt K O.dstar ch cb n).VHat γ (path X ω) n) (O.Vvar K ch cb g γ)) := by
  intro H
  exact noVariance (H model.{u,v,w,r} design prob.{p} X eps univ box 1 1 g γ conditions designUI (fun j => Fin.elim0 j) sharp cutoff units).2

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hsharp : M.IsSharp ε) (hW : M.PlaceboOutcomeAtCutoff ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det),
    ConvInDistNormal P (fun n ω => Real.sqrt (n * (bwSeq ch n)) * ((tuningAt K O.dstar ch cb n).tauHatRbc (path X ω) n - M.tau0))
        (O.Vvar K ch cb g γ) ∧
      ConvInProb P (fun n ω => (tuningAt K O.dstar ch cb n).VHat γ (path X ω) n) (O.Vvar K ch cb g γ)) :=
  uniformCounterexample.{0,0,0,0,0}
