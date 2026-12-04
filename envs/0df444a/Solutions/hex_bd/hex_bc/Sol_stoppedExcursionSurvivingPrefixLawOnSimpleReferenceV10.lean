-- Prove2me | solution 1 for stoppedExcursionSurvivingPrefixLawOnSimpleReferenceV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:53:26.610368+00:00
-- url     : https://prove2.me/submissions/04848953-7f54-4881-bec7-a1f29cb04b9c

import Theorems.hex_ea.hex_68.Thm_stoppedExcursionReferenceFiniteBandPrefixCountLawsV10
import Theorems.hex_ee.hex_2a.Thm_finiteTimeBandRestrictionLawFromJointPrefixCountsV10
import Theorems.hex_38.hex_11.Thm_jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.Projective
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem localTimeLebesgueMassOfShiftedWindowV9 (s d : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Ioc s (s+d)) = (d : ENNReal) := by
  have hh : Real.toNNReal ⁻¹' Ioc s (s+d) ∩ Ici (0 : ℝ) = Ioc (s : ℝ) ((s:ℝ)+d) := by
    ext x
    change (s < x.toNNReal ∧ x.toNNReal ≤ s+d) ∧ 0 ≤ x ↔
      (s : ℝ) < x ∧ x ≤ (s:ℝ)+d
    rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe,NNReal.coe_add]
    exact ⟨fun h => h.1,fun h => ⟨h, (NNReal.coe_nonneg s).trans h.1.le⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),hh,Real.volume_Ioc]
  rw [add_sub_cancel_left,ENNReal.ofReal_coe_nnreal]

open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false


private theorem randomMeasureRestrictionLawFromIncreasingBandsV10
    {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → Measure E) (Y : Ω' → Measure E) (hX : Measurable X) (hY : Measurable Y)
    (W : Nat → Set E) (hW : ∀ n, MeasurableSet (W n)) (hmono : Monotone W)
    (hLaw : ∀ n, Measure.map (fun w => (X w).restrict (W n)) P =
      Measure.map (fun w => (Y w).restrict (W n)) Q) :
    Measure.map (fun w => (X w).restrict (⋃ n, W n)) P =
      Measure.map (fun w => (Y w).restrict (⋃ n, W n)) Q := by
  let T := ⋃ n, W n
  have hT : MeasurableSet T := MeasurableSet.iUnion hW
  have hR (S : Set E) (hS : MeasurableSet S) : Measurable (fun μ : Measure E => μ.restrict S) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hS)
  have mono (μ : Measure E) (A : Set E) (hA : MeasurableSet A) :
      Monotone (fun n => μ.restrict (W n) A) := by
    intro i j hij
    simp only [Measure.restrict_apply hA]
    exact measure_mono (Set.inter_subset_inter_right _ (hmono hij))
  have sup (μ : Measure E) (A : Set E) (hA : MeasurableSet A) :
      μ.restrict T A = ⨆ n, μ.restrict (W n) A := by
    simp only [Measure.restrict_apply hA,T,Set.inter_iUnion]
    exact (show Monotone (fun n => A ∩ W n) from fun i j hij => Set.inter_subset_inter_right A (hmono hij)).measure_iUnion
  let embed (μ : Measure E) : Unit × Measure E := ((),μ)
  have hEmbed : Measurable embed := measurable_const.prodMk measurable_id
  have h := jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9 P Q (fun _ => ()) (fun _ => ())
    measurable_const measurable_const (fun w => (X w).restrict T) (fun w => (Y w).restrict T)
    ((hR T hT).comp hX) ((hR T hT).comp hY)
    (fun n w => (X w).restrict (W n)) (fun n w => (Y w).restrict (W n))
    (fun n => (hR _ (hW n)).comp hX) (fun n => (hR _ (hW n)).comp hY)
    (fun n => by
      have hh := congrArg (Measure.map embed) (hLaw n)
      rwa [Measure.map_map (f := fun w => (X w).restrict (W n)) hEmbed ((hR _ (hW n)).comp hX),Measure.map_map (f := fun w => (Y w).restrict (W n)) hEmbed ((hR _ (hW n)).comp hY)] at hh)
    (fun w => mono (X w)) (fun w => mono (Y w))
    (Eventually.of_forall (fun w => sup (X w))) (Eventually.of_forall (fun w => sup (Y w)))
  have hh := congrArg (Measure.map Prod.snd) h
  rwa [Measure.map_map (f := fun w => ((),(X w).restrict T)) measurable_snd (measurable_const.prodMk ((hR T hT).comp hX)),
    Measure.map_map (f := fun w => ((),(Y w).restrict T)) measurable_snd (measurable_const.prodMk ((hR T hT).comp hY))] at hh

private theorem pointSumCountEqualsFiniteIntersectionCardV9
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    (hFin : (A ∩ S).Finite) :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = (hFin.toFinset.card : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = ∑' (_ : ↥hFin.toFinset), (1 : ENNReal) := by
      have he : (↑(hFin.toFinset) : Set E) = A ∩ S := hFin.coe_toFinset
      exact congrArg (fun T : Set E => ∑' (_ : T), (1 : ENNReal)) he.symm
    _ = _ := by
      have h := Finset.tsum_subtype hFin.toFinset (fun _ : E => (1 : ENNReal))
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
        ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (hRep : ∀ᵐ w ∂P', ∃ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1) ∧ Set.InjOn Prod.fst A ∧ config' w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ (U : Set ExcursionMarkV2), MeasurableSet U → ∀ δ : NNReal, 0 < δ →
      (∀ b ∈ U, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
      ν U ≠ ⊤ ∧ ∀ s : NNReal, Q s {w | config w {a : E | a.1 ≤ s ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(s:ℝ)))) →
    ∀ H : NNReal, Measure.map (fun w => (config w).restrict {a : E | a.1 ≤ H}) (Q H) =
      Measure.map (fun w => (config' w).restrict {a : E | a.1 ≤ H}) P' := by
  classical
  dsimp only
  intro hv H
  let E := NNReal × ExcursionMarkV2
  let ζ := excursionLifetimeV2
  let δ (n : Nat) := 1 / ((n:NNReal)+1)
  let D (n : Nat) : Set ExcursionMarkV2 := {b | (δ n : WithTop NNReal) ≤ ζ b}
  let W (n : Nat) : Set E := Ioc 0 H ×ˢ D n
  let S : Set E := {a | a.1 ≤ H}
  let T : Set E := Ioc 0 H ×ˢ univ
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  have halive : MeasurableSet (alive H) := measurableSet_lt measurable_const hLife
  letI : IsProbabilityMeasure (Q H) := by
    constructor
    change (((P (alive H))⁻¹ • P.restrict (alive H)) : Measure Ω) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv H).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  have aeQ {Z : Ω → Prop} (h : ∀ᵐ w ∂P, w ∈ alive H → Z w) : ∀ᵐ w ∂Q H, Z w := by
    have hh := (ae_restrict_iff' halive).mpr h
    apply ae_iff.mpr
    rw [show Q H = (P (alive H))⁻¹ • P.restrict (alive H) from rfl,
      Measure.smul_apply,smul_eq_mul,ae_iff.mp hh,mul_zero]
  have hz : Measurable ζ := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  have hδ (n : Nat) : 0 < δ n := by dsimp [δ]; positivity
  have hD (n : Nat) : MeasurableSet (D n) := measurableSet_le measurable_const hz
  have hW (n : Nat) : MeasurableSet (W n) := measurableSet_Ioc.prod (hD n)
  have hmono : Monotone W := by
    intro i j hij a ha
    have hδij : δ j ≤ δ i := one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) _)
    have hzi : (δ i : WithTop NNReal) ≤ ζ a.2 := ha.2
    exact ⟨ha.1,(WithTop.coe_le_coe.mpr hδij).trans hzi⟩
  have hcover : (⋃ n, W n) = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      exact ⟨hn.1,Set.mem_univ _⟩
    · intro ha
      by_cases hinf : ζ a.2 = ⊤
      · exact Set.mem_iUnion.mpr ⟨0,ha.1,by change (δ 0 : WithTop NNReal) ≤ ζ a.2; rw [hinf]; exact le_top⟩
      obtain ⟨v,hv'⟩ := WithTop.ne_top_iff_exists.mp hinf
      have hvp : 0 < v := by
        have h : (0 : WithTop NNReal) < ζ a.2 := a.2.property.1
        rw [← hv'] at h
        exact_mod_cast h
      obtain ⟨n,hn⟩ := exists_nat_gt (1/v : NNReal)
      have hh : (1/v : NNReal) ≤ (n:NNReal)+1 := hn.le.trans le_self_add
      have hc := (div_le_iff₀ hvp).mp hh
      have hk : δ n ≤ v := (div_le_iff₀ (show 0 < (n:NNReal)+1 by positivity)).2 (by simpa only [mul_comm] using hc)
      exact Set.mem_iUnion.mpr ⟨n,ha.1,(WithTop.coe_le_coe.mpr hk).trans_eq hv'⟩
  have hConf' := Measure.measurable_of_measurable_coe config' hPRM.1.1
  have hrep' : ∀ᵐ w ∂P', ∃ A : Set E, Set.InjOn Prod.fst A ∧
      config' w = Measure.sum (fun a : A => Measure.dirac a.val) := by
    filter_upwards [hRep] with w ⟨A,_,hd,hc⟩
    exact ⟨A,hd,hc⟩
  have hBand (n : Nat) : Measure.map (fun w => (config w).restrict (W n)) (Q H) =
      Measure.map (fun w => (config' w).restrict (W n)) P' := by
    have hx : ∀ᵐ w ∂Q H, config w (W n) ≠ ⊤ := by
      apply aeQ
      filter_upwards [hPoints] with w ⟨A,_,_,_,hc,hf⟩ hw
      have hk : (A ∩ W n).Finite := (hf H (δ n) hw (hδ n)).subset
        (fun a ha => ⟨ha.1,ha.2.1.2,ha.2.2⟩)
      rw [hc,pointSumCountEqualsFiniteIntersectionCardV9 A (W n) (hW n) hk]
      simp
    have hy : ∀ᵐ w ∂P', config' w (W n) ≠ ⊤ := by
      let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
      have hT : τ (Ioc 0 H) = (H : ENNReal) := by
        simpa only [zero_add] using localTimeLebesgueMassOfShiftedWindowV9 0 H
      have hfin : (τ.prod ν) (W n) ≠ ⊤ := by
        rw [show W n = Ioc 0 H ×ˢ D n from rfl,Measure.prod_prod,hT]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hv (D n) (hD n) (δ n) (hδ n) (fun b hb => hb)).1
      filter_upwards [hPRM.1.2.1 (W n) (hW n) (lt_top_iff_ne_top.mpr hfin)] with w ⟨k,hk⟩
      simp [hk]
    apply finiteTimeBandRestrictionLawFromJointPrefixCountsV10 (Q H) P' config config' hConfig hConf' H
      (D n) (hD n) hx hy
    intro J inst t ht B hm hsub
    letI : Finite J := inst
    exact stoppedExcursionReferenceFiniteBandPrefixCountLawsV10 P P' life term config hLife hConfig q hSurv
      hReg hPoints ν config' hPRM H t ht B hm (δ n) (hδ n) hsub hrep'
      (fun U hU hd => hv U hU (δ n) (hδ n) hd)
  have hWlaw := randomMeasureRestrictionLawFromIncreasingBandsV10 (Q H) P' config config' hConfig hConf'
    W hW hmono hBand
  rw [hcover] at hWlaw
  have hEq {M : Measure E} (A : Set E) (hp : ∀ a ∈ A, 0 < a.1)
      (hc : M = Measure.sum (fun a : A => Measure.dirac a.val)) : M.restrict S = M.restrict T := by
    have hz : M {a : E | a.1 = 0} = 0 := by
      rw [hc,Measure.sum_apply _ (measurableSet_eq_fun measurable_fst measurable_const)]
      have h0 (a : A) : Measure.dirac a.val {b : E | b.1 = 0} = 0 :=
        (Measure.dirac_apply' _ (measurableSet_eq_fun measurable_fst measurable_const)).trans
          (Set.indicator_of_notMem (show a.val ∉ {b : E | b.1 = 0} from (hp a.val a.property).ne') _)
      exact ENNReal.tsum_eq_zero.mpr h0
    apply Measure.restrict_congr_set
    have hgood : ∀ᵐ a ∂M, a.1 ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hz)
    rw [Filter.eventuallyEq_set]
    filter_upwards [hgood] with a ha
    exact ⟨fun h => ⟨⟨pos_of_ne_zero ha,h⟩,mem_univ _⟩,fun h => h.1.2⟩
  have hPQ : (fun w => (config w).restrict S) =ᵐ[Q H] fun w => (config w).restrict T := by
    apply aeQ
    filter_upwards [hPoints] with w ⟨A,_,hp,_,hc,_⟩ _
    exact hEq A (fun a ha => (hp a ha).1) hc
  have hQQ : (fun w => (config' w).restrict S) =ᵐ[P'] fun w => (config' w).restrict T := by
    filter_upwards [hRep] with w ⟨A,hp,_,hc⟩
    exact hEq A hp hc
  exact (Measure.map_congr hPQ).trans (hWlaw.trans (Measure.map_congr hQQ).symm)
