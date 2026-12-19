-- Prove2me | solution 1 for DatasetValuationPMI.blackwell_dataset_loss_monotonicity
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:41:05.362204+00:00
-- url     : https://prove2.me/submissions/f24385b7-0dbd-4464-a869-2b7a962f29d1

import Mathlib
import Definitions.hex_7d.hex_4b.Def_DatasetValuationPMI_Blackwell

open MeasureTheory ProbabilityTheory Set Filter DatasetValuationPMI
open scoped ENNReal ProbabilityTheory Classical
namespace SignalExample
noncomputable section

private def μ : Measure ℝ := volume.restrict (Icc 0 1)
private instance : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
private instance : NullSingletonClass μ := by unfold μ; infer_instance

/-- A subset of the unit interval all of whose subsets are Borel is null.
Choose one representative per rational-difference class, translate it by
infinitely many bounded rationals, then use all rational translates. -/
private theorem thin (E : Set ℝ) (hb : E ⊆ Icc 0 1)
    (hall : ∀ U ⊆ E, MeasurableSet U) : volume E = 0 := by
  let C (x : ℝ) (y : ℝ) := y ∈ E ∧ ∃ q : ℚ, y = x+q
  let f (x : ℝ) := Classical.epsilon (C x)
  have spec (x : ℝ) (hx : x ∈ E) : C x (f x) :=
    Classical.epsilon_spec (show ∃ y, C x y from ⟨x,hx,0,by simp⟩)
  have stable (x : ℝ) (q : ℚ) : f (x+q) = f x := by
    have e : C (x+q) = C x := by
      funext y
      apply propext
      constructor
      · rintro ⟨hy,r,hr⟩
        exact ⟨hy,q+r,by push_cast; linarith⟩
      · rintro ⟨hy,r,hr⟩
        exact ⟨hy,r-q,by push_cast; linarith⟩
    unfold f; rw [e]
  let T := {x | x ∈ E ∧ f x = x}
  have tm := hall T (fun _ h => h.1)
  let W (q : ℚ) := (fun x : ℝ => x + q) ⁻¹' T
  have same (q : ℚ) : volume (W q) = volume T := measure_preimage_add_right _ _ _
  let r (n : ℕ) : ℚ := 1/((n:ℚ)+1)
  have ri : Function.Injective r := by
    intro m n he
    simpa [r] using he
  have disj : Pairwise (Function.onFun Disjoint (fun i => W (r i))) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x h1 h2
    have h : f (x + (r i:ℝ)) = x+r i := h1.2
    have h' : f (x + (r j:ℝ)) = x+r j := h2.2
    rw [stable] at h h'
    exact hij (ri (by exact_mod_cast add_left_cancel (h.symm.trans h')))
  have small : (⋃ i, W (r i)) ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have he : x+(r i:ℝ) ∈ Icc (0:ℝ) 1 := hb hi.1
    have hp : 0 ≤ (r i : ℝ) := by unfold r; positivity
    have h1 : (r i:ℝ) ≤ 1 := by
      unfold r; push_cast
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) i)])
    exact ⟨by linarith [he.1], by linarith [he.2]⟩
  have ht : volume T = 0 := by
    by_contra h
    have hf := measure_mono (μ := volume) small
    rw [measure_iUnion disj (fun i => tm.preimage (measurable_id.add measurable_const))] at hf
    simp_rw [same] at hf
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h,Real.volume_Icc] at hf
    exact ENNReal.ofReal_ne_top (top_unique hf)
  apply measure_mono_null (t := ⋃ q, W q)
  · intro x hx
    obtain ⟨hy,q,he⟩ := spec x hx
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    change x+(q:ℝ) ∈ T
    exact ⟨he ▸ hy,(stable x q).trans he⟩
  · exact measure_iUnion_null (fun q => (same q).trans ht)

private structure Out where
  state : ℝ
  label : ℝ

/-- Every section is measurable. Up to sectionwise null sets, membership
is determined by a Borel set of states. -/
private instance : MeasurableSpace Out where
  MeasurableSet' S := (∀ x, MeasurableSet {y : ℝ | (⟨x,y⟩ : Out) ∈ S}) ∧
    ∃ B : Set ℝ, MeasurableSet B ∧ ∀ x, ∀ᵐ y ∂μ, ((⟨x,y⟩ : Out) ∈ S ↔ x ∈ B)
  measurableSet_empty := ⟨fun _ => MeasurableSet.empty,∅,MeasurableSet.empty,
    fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro S ⟨hm,B,hB,ha⟩
    refine ⟨fun x => (hm x).compl, Bᶜ,hB.compl,?_⟩
    intro x
    filter_upwards [ha x] with y hy using not_congr hy
  measurableSet_iUnion := by
    intro s hs
    choose B hm ha using fun i => (hs i).2
    refine ⟨?_,⋃ i, B i, MeasurableSet.iUnion hm,?_⟩
    · intro x
      change MeasurableSet ((fun y : ℝ => (⟨x,y⟩ : Out)) ⁻¹' ⋃ i, s i)
      rw [preimage_iUnion]
      exact MeasurableSet.iUnion fun i => (hs i).1 x
    · intro x
      filter_upwards [ae_all_iff.mpr (ha · x)] with y hy
      simp only [mem_iUnion,hy]

private theorem state_meas : Measurable Out.state := by
  intro s hs
  refine ⟨?_,s,hs,fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  intro x
  exact measurable_const (α:=ℝ) (a:=x) hs

private theorem insert_meas (x : ℝ) : Measurable (fun y : ℝ => (⟨x,y⟩ : Out)) :=
  fun _ hs => hs.1 x

private def noise : Kernel ℝ Out where
  toFun x := μ.map (fun y => ⟨x,y⟩)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    obtain ⟨B,hm,ha⟩ := hs.2
    have he : (fun x => μ.map (fun y => (⟨x,y⟩ : Out)) s) =
        (fun x => if x ∈ B then (1:ℝ≥0∞) else 0) := by
      funext x
      rw [Measure.map_apply (insert_meas x) hs]
      split
      · rename_i hx
        rw [← IsProbabilityMeasure.measure_univ (μ:=μ)]
        apply measure_congr
        filter_upwards [ha x] with y hy
        exact propext (iff_of_true (hy.mpr hx) (mem_univ y))
      · rename_i hx
        rw [← measure_empty (μ := μ)]
        apply measure_congr
        filter_upwards [ha x] with y hy
        exact propext (iff_of_false (fun h => hx (hy.mp h)) (notMem_empty y))
    rw [he]
    exact Measurable.ite hm measurable_const measurable_const

private instance : IsMarkovKernel noise :=
  ⟨fun x => Measure.isProbabilityMeasure_map (insert_meas x).aemeasurable⟩

private theorem cannot_select (δ : DecisionRule ℝ Out) :
    ∀ᵐ x ∂μ, (δ x).state ≠ x := by
  let E := {x | (δ x).state = x} ∩ Icc (0:ℝ) 1
  have eqm : MeasurableSet {x | (δ x).state = x} :=
    measurableSet_eq_fun (state_meas.comp δ.measurable_toFun) measurable_id
  change ∀ᵐ x ∂μ, x ∉ {x | (δ x).state = x}
  rw [← measure_eq_zero_iff_ae_notMem, μ, Measure.restrict_apply eqm]
  apply thin E inter_subset_right
  intro U hU
  let S := {z : Out | z.state ∈ U ∧ z.label = (δ z.state).label}
  have hs : MeasurableSet S := by
    refine ⟨?_,∅,MeasurableSet.empty,?_⟩
    · intro x
      by_cases hx : x ∈ U
      · simp [S,hx]
      · simp [S,hx]
    · intro x
      have hn : ∀ᵐ y ∂μ, y ∉ ({(δ x).label} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
      filter_upwards [hn] with y hy
      simp only [Set.mem_singleton_iff] at hy
      simp [S,hy]
  have e : U = {x | (δ x).state = x} ∩ (δ ⁻¹' S) := by
    ext x
    change x ∈ U ↔ (δ x).state = x ∧ (δ x).state ∈ U ∧ (δ x).label = (δ (δ x).state).label
    constructor
    · intro hx
      have h : (δ x).state = x := (hU hx).1
      rw [h]; exact ⟨rfl,hx,rfl⟩
    · rintro ⟨h,hx,_⟩
      rwa [h] at hx
  rw [e]; exact eqm.inter (δ.measurable_toFun hs)

private def loss (z : Out) (x : ℝ) : ℝ := if z.state = x then 0 else 1

private theorem mloss : Measurable (fun z : Out × ℝ => loss z.1 z.2) :=
  Measurable.ite (measurableSet_eq_fun (state_meas.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

private def P : DecisionProblem ℝ Out := ⟨μ,inferInstance,loss,mloss⟩
private def D : InformationStructure ℝ ℝ := ⟨⟨Kernel.id,inferInstance⟩⟩
private def F : InformationStructure ℝ Out := ⟨⟨noise,inferInstance⟩⟩

private theorem high : (1:EReal) ≤ bayesRisk P D := by
  apply le_iInf
  rintro ⟨δ,_⟩
  have he : (fun z : ℝ × ℝ => loss (δ z.2) z.1) =ᵐ[μ ⊗ₘ Kernel.id] fun _ => 1 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun
        (mloss.comp ((δ.measurable_toFun.comp measurable_snd).prodMk measurable_fst)) measurable_const
    filter_upwards [cannot_select δ] with x hx
    rw [Kernel.id_apply]
    rw [ae_dirac_eq, eventually_pure]
    simp [loss,hx]
  change (1:EReal) ≤ ((∫ z : ℝ × ℝ, loss (δ z.2) z.1 ∂(μ ⊗ₘ Kernel.id) : ℝ) : EReal)
  rw [integral_congr_ae he]
  simp

private theorem low : bayesRisk P F ≤ (0:EReal) := by
  let δ : DecisionRule Out Out := ⟨id,measurable_id⟩
  have he : (fun z : ℝ × Out => loss z.2 z.1) =ᵐ[μ ⊗ₘ noise] fun _ => 0 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun (mloss.comp (measurable_snd.prodMk measurable_fst)) measurable_const
    apply Eventually.of_forall
    intro x
    change ∀ᵐ z ∂μ.map (fun y => (⟨x,y⟩ : Out)), loss z x = 0
    have hm : MeasurableSet {z : Out | loss z x = 0} :=
      measurableSet_eq_fun (mloss.comp (measurable_id.prodMk measurable_const)) measurable_const
    rw [ae_map_iff (μ:=μ) (p:=fun z : Out => loss z x = 0) (insert_meas x).aemeasurable hm]
    exact Eventually.of_forall fun _ => by simp [loss]
  have hint : RiskIntegrable P F δ := (integrable_zero _ _ _).congr he.symm
  refine iInf_le_of_le (⟨δ,hint⟩ : {d : DecisionRule Out Out // RiskIntegrable P F d}) ?_
  change ((∫ z : ℝ × Out, loss z.2 z.1 ∂(μ ⊗ₘ noise) : ℝ) : EReal) ≤ 0
  rw [integral_congr_ae he]
  simp

end
end SignalExample
open SignalExample

theorem solution : ¬ (∀ {Ω Y₁ Y₂ A : Type} [MeasurableSpace Ω] [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] [MeasurableSpace A]
    (P : DecisionProblem Ω A)
    (D₁ : InformationStructure Ω Y₁) (D₂ : InformationStructure Ω Y₂)
    (_ : BlackwellMoreInformative D₁ D₂), bayesRisk P D₁ ≤ bayesRisk P D₂) := by
  intro h
  have garble : BlackwellMoreInformative D F :=
    ⟨⟨noise,inferInstance⟩,(Kernel.comp_id _).symm⟩
  exact not_le_of_gt (show (0:EReal) < 1 from zero_lt_one)
    (high.trans ((h P D F garble).trans low))
