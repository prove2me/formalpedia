-- Prove2me | solution 1 for TargetingNoTransfers.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:36:34.935572+00:00
-- url     : https://prove2.me/submissions/7fd04f94-8705-4bca-836a-4575d09b4b45

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
import Definitions.hex_28.hex_05.Def_TargetingNoTransfers_Transport
import Theorems.hex_85.hex_82.Thm_StochIneqPO_Comparison_theorem1_tfae

open TargetingNoTransfers MeasureTheory Set
private lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have he : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ
    exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact he ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

private lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

private lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

private lemma pure_K {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) : InK (Upure q) := by
  refine ⟨(cont_pure q).continuousOn, fun _ ht => (positive_pure hq ht).le, simplex_conv, ?_⟩
  intro θ _ τ _ a b ha hb _
  obtain ⟨i,hi⟩ := realize q (a • θ+b • τ)
  rw [hi]
  change (a*θ i+b*τ i)*q i ≤ a*Upure q θ+b*Upure q τ
  linarith only [mul_le_mul_of_nonneg_left (best q θ i) ha,mul_le_mul_of_nonneg_left (best q τ i) hb]

private lemma mem_region {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    θ ∈ region q i ↔ θ ∈ simplex N ∧ Upure q θ = θ i*q i := by
  let m := ∑ j, 1/q j
  have hm : 0 < m := Finset.sum_pos (fun j _ => one_div_pos.mpr (hq j)) Finset.univ_nonempty
  have hratio (k) : theta0 q k / theta0 q i = q i/q k := by
    change (1/q k/m)/(1/q i/m)=_; field_simp [hm.ne',(hq k).ne',(hq i).ne']
  constructor
  · rintro ⟨ht,hi,_,hc⟩
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q θ i)⟩
    rcases eq_or_ne k i with rfl|hk
    · rfl
    have h := hc k hk
    rw [hratio] at h
    linarith only [(div_le_div_iff₀ hi (hq k)).mp h]
  · rintro ⟨ht,he⟩
    have hi : 0 < θ i := pos_of_mul_pos_left (he ▸ positive_pure hq ht) (hq i).le
    refine ⟨ht,hi,div_pos (one_div_pos.mpr (hq i)) hm,?_⟩
    intro k _
    rw [hratio,div_le_div_iff₀ hi (hq k)]
    linarith only [(best q θ k).trans_eq he]

private lemma compact_region {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (region q i) := by
  have he : region q i = simplex N ∩ {θ | Upure q θ = θ i*q i} := Set.ext fun _ => mem_region hq i
  rw [he]; exact (compact_simplex N).inter_right (isClosed_eq (cont_pure _) (by fun_prop))

private lemma compact_R {N} (i : Fin N) : IsCompact (Rset i) := by
  let D (k : Fin N) := {p : Pt N × Pt N | p.2 k * p.1 i ≤ p.1 k * p.2 i}
  have he : Rset i = (simplex N ×ˢ simplex N) ∩ ⋂ k : {k : Fin N // k ≠ i}, D k := by
    ext p; simp [Rset,D,and_assoc]
  rw [he]
  exact ((compact_simplex N).prod (compact_simplex N)).inter_right
    (isClosed_iInter (fun k => isClosed_le (by fun_prop) (by fun_prop)))

private lemma cont_B {N} {U : Pt N → ℝ} (hU : InK U) (i : Fin N) : ContinuousOn (Bop i U) (Rset i) := by
  exact (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_snd.continuousOn fun _ hp => hp.2.1)).sub
    (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_fst.continuousOn fun _ hp => hp.1))


private lemma balance {X : Type*} [MeasurableSpace X] (F G : Measure X)
    [IsFiniteMeasure F] [IsFiniteMeasure G] :
    (F-G)+G = (G-F)+F := by
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
  have h := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := F) (ν := G)
  simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp h).symm

private lemma finite_strassen {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] [PartialOrder E] [OrderClosedTopology E] (F G : Measure E)
    [IsFiniteMeasure F] [IsFiniteMeasure G] (hm : F univ = G univ)
    (ho : ∀ B : Set E, IsClosed B → IsUpperSet B → F B ≤ G B) :
    ∃ π : Measure (E × E), IsFiniteMeasure π ∧ (∀ᵐ p ∂π, p.1 ≤ p.2) ∧ π.fst = F ∧ π.snd = G := by
  classical
  let m := F univ
  by_cases hz : m = 0
  · have hF := Measure.measure_univ_eq_zero.mp (show F univ = 0 from hz)
    have hG := Measure.measure_univ_eq_zero.mp (hm.symm.trans hz)
    subst F; subst G; exact ⟨0, inferInstance, by simp, by simp, by simp⟩
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  letI : IsProbabilityMeasure (m⁻¹ • F) := ⟨by simp [Measure.smul_apply, smul_eq_mul,← show m = F univ from rfl,ENNReal.inv_mul_cancel hz hmt]⟩
  letI : IsProbabilityMeasure (m⁻¹ • G) := ⟨by simp [Measure.smul_apply, smul_eq_mul,← hm,← show m = F univ from rfl,ENNReal.inv_mul_cancel hz hmt]⟩
  obtain ⟨π,hπ,hs,h1,h2⟩ := ((StochIneqPO.Comparison.theorem1_tfae (m⁻¹ • F) (m⁻¹ • G)).out 5 1).mp
    (fun B hc hu => mul_le_mul_right (ho B hc hu) m⁻¹)
  have hs' : ∀ᵐ p ∂π, p.1 ≤ p.2 := ae_iff.mpr hs
  haveI := hπ
  haveI : IsFiniteMeasure (m • π) := ⟨by simp [Measure.smul_apply,smul_eq_mul,hmt.lt_top]⟩
  refine ⟨m • π,inferInstance,Measure.ae_smul_measure hs' _,?_,?_⟩
  · change (m • π).map Prod.fst = F
    rw [Measure.map_smul,h1,smul_smul,ENNReal.mul_inv_cancel hz hmt,one_smul]
  · change (m • π).map Prod.snd = G
    rw [Measure.map_smul,h2,smul_smul,ENNReal.mul_inv_cancel hz hmt,one_smul]

private abbrev Rgn {N : ℕ} (q : Pt N) (i : Fin N) := ↥(region q i)

private noncomputable def chart {N} {q : Pt N} {i : Fin N} (x : Rgn q i) : Fin N → ℝ :=
  fun k => - (x.val k / x.val i)

private lemma chart_inj {N} {q : Pt N} {i : Fin N} : Function.Injective (@chart N q i) := by
  intro x y h
  have hr (k) : x.val k / x.val i = y.val k / y.val i :=
    neg_injective (congrFun h k)
  have sx := x.property.1.2
  have sy := y.property.1.2
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => hr k)
  rw [← Finset.sum_div,← Finset.sum_div,sx,sy,one_div,one_div,inv_inj] at hs
  apply Subtype.ext; ext k
  have hk := hr k; rw [hs] at hk
  exact (div_left_inj' y.property.2.1.ne').mp hk

private noncomputable def liftR {N} {q : Pt N} {i : Fin N} (z : Rgn q i) (θ : Pt N) : Rgn q i := by
  classical exact if h : θ ∈ region q i then ⟨θ,h⟩ else z

private lemma lift_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i)
    {i : Fin N} (z : Rgn q i) : Measurable (liftR z) := by
  classical
  apply Measurable.subtype_mk
  change Measurable (Subtype.val ∘ liftR z)
  have h : Subtype.val ∘ liftR z = (region q i).piecewise id (fun _ => z.val) := by
    funext x; by_cases hx : x ∈ region q i <;> simp [liftR,hx,Set.piecewise]
  rw [h]; exact Measurable.piecewise (compact_region hq i).measurableSet measurable_id measurable_const

private lemma lift_val {N} {q : Pt N} {i : Fin N} (z : Rgn q i) {θ : Pt N} (h : θ ∈ region q i) :
    (liftR z θ).val = θ := by simp [liftR,h]

private lemma cancel_plan {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N)
    (π : Measure (Pt N × Pt N)) [IsFiniteMeasure π]
    (hp : ∀ᵐ p ∂π, p.1 ∈ region q i ∧ p.2 ∈ region q i ∧ closerTo i p.2 p.1) :
    ∃ π' : Measure (Pt N × Pt N), IsFiniteMeasure π' ∧
      (∀ᵐ p ∂π', p.1 ∈ region q i ∧ p.2 ∈ region q i ∧ closerTo i p.2 p.1) ∧
      π'.fst = π.fst-π.snd ∧ π'.snd = π.snd-π.fst := by
  classical
  let E := Rgn q i
  letI : PartialOrder E := PartialOrder.lift (@chart N q i) chart_inj
  letI : PolishSpace E := (compact_region hq i).isClosed.polishSpace
  have cont (k) : Continuous (fun x : E => chart x k) := by
    apply Continuous.neg
    exact ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).div
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) fun x => x.property.2.1.ne'
  letI : OrderClosedTopology E := ⟨by
    change IsClosed {p : E × E | ∀ k, chart p.1 k ≤ chart p.2 k}
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le ((cont k).comp continuous_fst) ((cont k).comp continuous_snd)⟩
  have horder (a b : E) : a ≤ b ↔ closerTo i b.val a.val := by
    change (∀ k, -(_/_) ≤ -(_/_)) ↔ _
    constructor
    · intro h; exact ⟨b.property.2.1,a.property.2.1,fun k _ => neg_le_neg_iff.mp (h k)⟩
    · intro h k; rcases eq_or_ne k i with rfl|hn
      · simp [h.1.ne',h.2.1.ne']
      exact neg_le_neg (h.2.2 k hn)
  have hb : basisVec i ∈ region q i := by
    have ht : basisVec i ∈ simplex N := by
      constructor
      · intro j; simp [basisVec,mk]; split <;> norm_num
      · simp [basisVec,mk]
    apply (mem_region hq i).2
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q _ i)⟩
    by_cases he : k = i <;> simp [basisVec,mk,he,(hq i).le]
  let z : E := ⟨basisVec i,hb⟩
  let t := liftR z
  have mt : Measurable t := lift_meas hq z
  let F := π.fst; let G := π.snd
  let A := F-G; let B := G-F
  have bal := balance F G
  have eqm (s : Set (Pt N)) : A.real s + G.real s = B.real s + F.real s := by
    simpa [A,B,measureReal_add_apply] using congrArg (fun μ : Measure (Pt N) => μ.real s) bal
  have ef : F univ = G univ := π.fst_univ.trans π.snd_univ.symm
  have em : (A.map t) univ = (B.map t) univ := by
    simp only [Measure.map_apply mt MeasurableSet.univ,preimage_univ]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have h := eqm univ
    have e : F.real univ = G.real univ := congrArg ENNReal.toReal ef
    change A.real univ = B.real univ; linarith
  have marg (C : Set E) (hC : MeasurableSet C) (hu : IsUpperSet C) : (A.map t) C ≤ (B.map t) C := by
    rw [Measure.map_apply mt hC,Measure.map_apply mt hC]
    have hfg : F (t ⁻¹' C) ≤ G (t ⁻¹' C) := by
      rw [show F = π.fst from rfl,show G = π.snd from rfl,Measure.fst_apply (mt hC),Measure.snd_apply (mt hC)]
      apply measure_mono_ae
      filter_upwards [hp] with p h htt
      apply hu _ htt
      apply (horder _ _).2
      simpa only [t,lift_val z h.1,lift_val z h.2.1] using h.2.2
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) hfg
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (by
      change A.real _ ≤ B.real _; change F.real _ ≤ G.real _ at hh; linarith only [eqm (t ⁻¹' C),hh])
  obtain ⟨ρ,hρ,ho,hf,hg⟩ := finite_strassen _ _ em (fun C hc => marg C hc.measurableSet)
  haveI := hρ
  let v : E → Pt N := Subtype.val
  have mv : Measurable v := measurable_subtype_coe
  let w (p : E × E) := (v p.1,v p.2)
  have mw : Measurable w := (mv.comp measurable_fst).prodMk (mv.comp measurable_snd)
  have hs := (compact_region hq i).measurableSet
  have hF : ∀ᵐ θ ∂F, θ ∈ region q i := (ae_map_iff measurable_fst.aemeasurable hs).2 (hp.mono (fun _ h => h.1))
  have hG : ∀ᵐ θ ∂G, θ ∈ region q i := (ae_map_iff measurable_snd.aemeasurable hs).2 (hp.mono (fun _ h => h.2.1))
  have round (μ : Measure (Pt N)) (h : ∀ᵐ θ ∂μ, θ ∈ region q i) : (μ.map t).map v = μ := by
    rw [Measure.map_map mv mt]
    exact (Measure.map_congr (g := id) (h.mono fun _ hh => lift_val z hh)).trans Measure.map_id
  refine ⟨ρ.map w,inferInstance,?_,?_,?_⟩
  · apply (ae_map_iff mw.aemeasurable ?_).2
    · exact ho.mono fun p h => ⟨p.1.property,p.2.property,(horder _ _).1 h⟩
    · change MeasurableSet {p : Pt N × Pt N | _ ∧ _ ∧ _}
      refine (measurable_fst hs).inter ((measurable_snd hs).inter ?_)
      change MeasurableSet {p : Pt N × Pt N | 0 < p.2 i ∧ 0 < p.1 i ∧ ∀ k, k ≠ i → p.2 k/p.2 i ≤ p.1 k/p.1 i}
      simp only [Set.ofPred_and,Set.ofPred_forall]
      apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
      apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
      apply MeasurableSet.iInter; intro k; apply MeasurableSet.iInter; intro _
      exact measurableSet_le (by fun_prop) (by fun_prop)
  · change (ρ.map w).map Prod.fst = A
    rw [Measure.map_map measurable_fst mw]
    change ρ.map (v ∘ Prod.fst) = A
    rw [← Measure.map_map mv measurable_fst,← Measure.fst,hf]
    exact round A (hF.filter_mono (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le)
  · change (ρ.map w).map Prod.snd = B
    rw [Measure.map_map measurable_snd mw]
    change ρ.map (v ∘ Prod.snd) = B
    rw [← Measure.map_map mv measurable_snd,← Measure.snd,hg]
    exact round B (hG.filter_mono (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le)

private def both {N} (q : Pt N) (i : Fin N) := Rset i ∩ (region q i ×ˢ region q i)
private def orderPair {N} (q : Pt N) (i : Fin N) (p : Pt N × Pt N) :=
  p.1 ∈ region q i ∧ p.2 ∈ region q i ∧ closerTo i p.2 p.1

private lemma order_iff {N} {q : Pt N} {i : Fin N} {p : Pt N × Pt N} :
    orderPair q i p ↔ p ∈ both q i := by
  constructor
  · rintro ⟨h1,h2,h⟩
    exact ⟨⟨h1.1,h2.1,fun k hk => (div_le_div_iff₀ h.1 h.2.1).mp (h.2.2 k hk)⟩,h1,h2⟩
  · rintro ⟨hR,h1,h2⟩
    exact ⟨h1,h2,h2.2.1,h1.2.1,fun k hk => (div_le_div_iff₀ h2.2.1 h1.2.1).mpr (hR.2.2 k hk)⟩

private lemma comp_both {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (both q i) := (compact_R i).inter_right ((compact_region hq i).prod (compact_region hq i)).isClosed

private lemma marg_ae {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {π : Measure (Pt N × Pt N)} (hp : ∀ᵐ p ∂π, p ∈ both q i) :
    (∀ᵐ θ ∂π.fst, θ ∈ region q i) ∧ (∀ᵐ θ ∂π.snd, θ ∈ region q i) :=
  ⟨(ae_map_iff measurable_fst.aemeasurable (compact_region hq i).measurableSet).2
    (hp.mono fun _ h => h.2.1),
   (ae_map_iff measurable_snd.aemeasurable (compact_region hq i).measurableSet).2
    (hp.mono fun _ h => h.2.2)⟩

private lemma marg_sets {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {π : Measure (Pt N × Pt N)} (hp : ∀ᵐ p ∂π, p ∈ both q i) {A : Set (Pt N)} (hm : MeasurableSet A) :
    π (A ×ˢ region q i) = π.fst A ∧ π (region q i ×ˢ A) = π.snd A := by
  rw [Measure.fst_apply hm,Measure.snd_apply hm]
  constructor
  · exact measure_congr (hp.mono fun p h => propext (and_iff_left h.2.2))
  · exact measure_congr (hp.mono fun p h => propext (and_iff_right h.2.1))

private lemma signed_support {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    {μ : SignedMeasure X} (hμ : μ.restrict sᶜ = 0) :
    (∀ᵐ x ∂μ.toJordanDecomposition.posPart, x ∈ s) ∧ (∀ᵐ x ∂μ.toJordanDecomposition.negPart, x ∈ s) := by
  let p := μ.toJordanDecomposition.posPart
  let n := μ.toJordanDecomposition.negPart
  have eqs : p.toSignedMeasure - n.toSignedMeasure = μ := μ.toSignedMeasure_toJordanDecomposition
  have h := hμ
  rw [← eqs,VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure hs.compl,
    VectorMeasure.restrict_toSignedMeasure hs.compl,sub_eq_zero,Measure.toSignedMeasure_eq_toSignedMeasure_iff] at h
  have ms := ((μ.toJordanDecomposition.mutuallySingular.restrict sᶜ).symm.restrict sᶜ).symm
  change p.restrict sᶜ ⟂ₘ n.restrict sᶜ at ms
  rw [← h,Measure.MutuallySingular.self_iff] at ms
  exact ⟨ae_iff.mpr (Measure.restrict_eq_zero.mp ms),ae_iff.mpr (Measure.restrict_eq_zero.mp (h ▸ ms))⟩

private lemma eq_marg {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {μ : SignedMeasure (Pt N)} (hc : μ.restrict (region q i)ᶜ = 0) {π : Measure (Pt N × Pt N)}
    (ht : IsMonotoneTransport (region q i) (fun x y => closerTo i y x)
      μ.toJordanDecomposition.negPart μ.toJordanDecomposition.posPart π) :
    π.fst = μ.toJordanDecomposition.negPart ∧ π.snd = μ.toJordanDecomposition.posPart := by
  have hs := (compact_region hq i).measurableSet
  have hp : ∀ᵐ p ∂π, p ∈ both q i := ((ae_iff.mpr ht.2.1) : ∀ᵐ p ∂π, orderPair q i p).mono fun _ => order_iff.mp
  have ⟨hf,hg⟩ := marg_ae hq hp
  have ⟨hpos,hneg⟩ := signed_support hs hc
  have hh {S : Set (Pt N)} (hS : MeasurableSet S) := (marg_sets hq hp (hS.inter hs))
  have eqr (m : Measure (Pt N)) (hm : ∀ᵐ θ ∂m, θ ∈ region q i) (S : Set (Pt N)) :
      m (S ∩ region q i) = m S := measure_congr (hm.mono fun _ h => propext (and_iff_left h))
  constructor
  · ext S hS
    rw [← eqr _ hf S,← eqr _ hneg S,← (hh hS).1]
    exact (ht.2.2 _ (hS.inter hs) inter_subset_right).1
  · ext S hS
    rw [← eqr _ hg S,← eqr _ hpos S,← (hh hS).2]
    exact (ht.2.2 _ (hS.inter hs) inter_subset_right).2

private def coordProd {N} (i : Fin N) (p : Pt N × Pt N) := p.1 i*p.2 i
private noncomputable def tilt {N} (μ : Measure (Pt N × Pt N)) (w : Pt N × Pt N → ℝ) :=
  μ.withDensity fun p => ENNReal.ofReal (w p)

private lemma tilt_finite {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {μ : Measure (Pt N × Pt N)} [IsFiniteMeasure μ] (hm : ∀ᵐ p ∂μ, p ∈ both q i)
    {w : Pt N × Pt N → ℝ} (hw : ContinuousOn w (both q i)) : IsFiniteMeasure (tilt μ w) := by
  apply isFiniteMeasure_withDensity_ofReal
  have hh := hw.integrableOn_compact (μ := μ) (comp_both hq i)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hh
  exact hh.2
  -- the finite integral of the density gives the finite tilted measure

private noncomputable def ratio {N} (U : Pt N → ℝ) (i : Fin N) (x : Pt N) := U x/x i

private lemma marg_int {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {π : Measure (Pt N × Pt N)} [IsFiniteMeasure π] (hp : ∀ᵐ p ∂π, p ∈ both q i)
    {U : Pt N → ℝ} (hu : InK U) :
    (∫ θ, ratio U i θ ∂π.snd) - (∫ θ, ratio U i θ ∂π.fst) =
      ∫ p, (ratio U i p.2 - ratio U i p.1) ∂π := by
  let r := ratio U i
  have hc : ContinuousOn r (region q i) := (hu.1.mono (fun _ h => h.1)).div
    (PiLp.continuous_apply 2 _ i).continuousOn fun _ h => h.2.1.ne'
  have hi (μ : Measure (Pt N)) [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ region q i) : Integrable r μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem h]
    exact hc.integrableOn_compact (compact_region hq i)
  obtain ⟨hf,hg⟩ := marg_ae hq hp
  have h1 := hi π.fst hf; have h2 := hi π.snd hg
  rw [Measure.snd,Measure.fst,integral_map measurable_snd.aemeasurable h2.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable h1.aestronglyMeasurable]
  exact (integral_sub (h2.comp_measurable measurable_snd) (h1.comp_measurable measurable_fst)).symm

private lemma sint_diff {X : Type*} [MeasurableSpace X] (f : X → ℝ) {F G : Measure X}
    [IsFiniteMeasure F] [IsFiniteMeasure G] (hF : Integrable f F) (hG : Integrable f G) :
    (∫ x, f x ∂(G-F)) - (∫ x, f x ∂(F-G)) = (∫ x, f x ∂G)-(∫ x, f x ∂F) := by
  have h := congrArg (fun μ : Measure X => ∫ x, f x ∂μ) (balance F G)
  simp only [integral_add_measure (hF.mono_measure Measure.sub_le) hG,
    integral_add_measure (hG.mono_measure Measure.sub_le) hF] at h
  linarith

private lemma tilt_int {N} {μ : Measure (Pt N × Pt N)} {w : Pt N × Pt N → ℝ} (hw : Measurable w)
    (hn : ∀ᵐ p ∂μ, 0 ≤ w p) (f : Pt N × Pt N → ℝ) :
    ∫ p, f p ∂tilt μ w = ∫ p, w p*f p ∂μ := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hn.mono fun p hh => by simp [ENNReal.toReal_ofReal hh])

private lemma from_cert {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N)
    (γ : Measure (Pt N × Pt N)) [IsFiniteMeasure γ] (hγ : ∀ᵐ p ∂γ, p ∈ both q i) :
    ∃ μ : SignedMeasure (Pt N), μ.restrict (region q i)ᶜ = 0 ∧
      (∃ π : Measure (Pt N × Pt N), IsMonotoneTransport (region q i) (fun x y => closerTo i y x)
        μ.toJordanDecomposition.negPart μ.toJordanDecomposition.posPart π) ∧
      ∀ U : Pt N → ℝ, InK U → sint μ (ratio U i) = ∫ p in Rset i, Bop i U p ∂γ := by
  let π := tilt γ (coordProd i)
  have cc : Continuous (coordProd i) := by unfold coordProd; fun_prop
  haveI : IsFiniteMeasure π := tilt_finite hq hγ cc.continuousOn
  have hπ : ∀ᵐ p ∂π, p ∈ both q i := hγ.filter_mono (withDensity_absolutelyContinuous γ _).ae_le
  have ho := hπ.mono fun _ => order_iff.mpr
  obtain ⟨ρ,hρ,hord,hf,hg⟩ := cancel_plan hq i π ho
  let J := π.snd.toSignedMeasure-π.fst.toSignedMeasure
  have hpos : J.toJordanDecomposition.posPart = π.snd-π.fst := by
    dsimp only [J]; rw [Measure.toJordanDecomposition_toSignedMeasure_sub]; rfl
  have hneg : J.toJordanDecomposition.negPart = π.fst-π.snd := by
    dsimp only [J]; rw [Measure.toJordanDecomposition_toSignedMeasure_sub]; rfl
  obtain ⟨hF,hG⟩ := marg_ae hq hπ
  have hm := (compact_region hq i).measurableSet.compl
  refine ⟨J,?_,⟨ρ,hρ,ae_iff.mp hord,?_⟩,?_⟩
  · dsimp only [J]; rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_toSignedMeasure hm,
      VectorMeasure.restrict_toSignedMeasure hm,sub_eq_zero,Measure.toSignedMeasure_eq_toSignedMeasure_iff,Measure.restrict_eq_zero.mpr (show π.fst (region q i)ᶜ = 0 from ae_iff.mp hF),
      Measure.restrict_eq_zero.mpr (show π.snd (region q i)ᶜ = 0 from ae_iff.mp hG)]
  · intro A hA _
    obtain ⟨h1,h2⟩ := marg_sets hq (hord.mono fun _ => order_iff.mp) hA
    rw [h1,h2,hf,hg,hpos,hneg]; exact ⟨rfl,rfl⟩
  · intro U hu
    have hi (μ : Measure (Pt N)) [IsFiniteMeasure μ] (hs : ∀ᵐ θ ∂μ, θ ∈ region q i) :
        Integrable (ratio U i) μ := by
      have hc : ContinuousOn (ratio U i) (region q i) := (hu.1.mono (fun _ h => h.1)).div
        (PiLp.continuous_apply 2 _ i).continuousOn fun _ h => h.2.1.ne'
      rw [← Measure.restrict_eq_self_of_ae_mem hs]; exact hc.integrableOn_compact (compact_region hq i)
    rw [sint,hpos,hneg,sint_diff _ (hi _ hF) (hi _ hG),marg_int hq hπ hu,
      Measure.restrict_eq_self_of_ae_mem (hγ.mono fun _ hp => hp.1)]
    rw [show π = tilt γ (coordProd i) from rfl,tilt_int cc.measurable
      (hγ.mono fun _ hp => mul_nonneg hp.2.1.2.1.le hp.2.2.2.1.le)]
    apply integral_congr_ae
    filter_upwards [hγ] with p hp
    change (p.1 i*p.2 i)*(U p.2/p.2 i-U p.1/p.1 i) = p.1 i*U p.2-p.2 i*U p.1
    field_simp [hp.2.1.2.1.ne',hp.2.2.2.1.ne']

private lemma to_cert {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N)
    (μ : SignedMeasure (Pt N)) (hs : μ.restrict (region q i)ᶜ = 0)
    (π : Measure (Pt N × Pt N)) (ht : IsMonotoneTransport (region q i) (fun x y => closerTo i y x)
        μ.toJordanDecomposition.negPart μ.toJordanDecomposition.posPart π) :
    ∃ γ : Measure (Pt N × Pt N), IsFiniteMeasure γ ∧ (∀ᵐ p ∂γ, p ∈ both q i) ∧
      ∀ U : Pt N → ℝ, InK U → sint μ (ratio U i) = ∫ p in Rset i, Bop i U p ∂γ := by
  have hp := ((ae_iff.mpr ht.2.1) : ∀ᵐ p ∂π, orderPair q i p).mono fun _ => order_iff.mp
  letI := ht.1
  let w (p : Pt N × Pt N) := (coordProd i p)⁻¹
  let γ := tilt π w
  have cc : Continuous (coordProd i) := by unfold coordProd; fun_prop
  have hw : ContinuousOn w (both q i) := cc.continuousOn.inv₀ fun p hh => mul_ne_zero hh.2.1.2.1.ne' hh.2.2.2.1.ne'
  haveI : IsFiniteMeasure γ := tilt_finite hq hp hw
  have hγ : ∀ᵐ p ∂γ, p ∈ both q i := hp.filter_mono (withDensity_absolutelyContinuous π _).ae_le
  refine ⟨γ,inferInstance,hγ,?_⟩
  intro U hu
  obtain ⟨hf,hg⟩ := eq_marg hq hs ht
  rw [sint,← hf,← hg,marg_int hq hp hu,Measure.restrict_eq_self_of_ae_mem (hγ.mono fun _ h => h.1)]
  rw [show γ = tilt π w from rfl,tilt_int (w := w) cc.measurable.inv
    (hp.mono fun _ h => inv_nonneg.mpr (mul_nonneg h.2.1.2.1.le h.2.2.2.1.le))]
  apply integral_congr_ae
  filter_upwards [hp] with p hh
  change U p.2/p.2 i - U p.1/p.1 i = (p.1 i*p.2 i)⁻¹*(p.1 i*U p.2-p.2 i*U p.1)
  field_simp [hh.2.1.2.1.ne',hh.2.2.2.1.ne']

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∃ γ : Fin N → Measure (Pt N × Pt N), IsRegionwiseCertificate P q γ) ↔ PreprocTransport P q := by
  classical
  letI : NeZero N := ⟨Nat.ne_zero_of_lt (lt_of_lt_of_le (by decide : 0 < 2) hP.1)⟩
  constructor
  · rintro ⟨γ,hc,hs⟩
    letI (i : Fin N) : IsFiniteMeasure (γ i) := (hc.1 i).1
    choose μ hμ ht he using fun i => from_cert hx.1 i (γ i) (ae_iff.mpr (hs i))
    refine ⟨μ,hμ,?_,ht⟩
    intro U hcont hconv hnn
    have hK : InK U := ⟨hcont,hnn,hconv⟩
    exact (hc.2 U hK).trans_eq (Finset.sum_congr rfl (fun i _ => (he i U hK).symm))
  · rintro ⟨μ,hs,hp,ht⟩
    choose π hπ using ht
    choose γ hγ hreg he using fun i => to_cert hx.1 i (μ i) (hs i) (π i) (hπ i)
    refine ⟨γ,⟨⟨fun i => ⟨hγ i,ae_iff.mp ((hreg i).mono fun _ h => h.1)⟩,?_⟩,
      fun i => ae_iff.mp (hreg i)⟩⟩
    intro U hU
    exact (hp U hU.1 hU.2.2 hU.2.1).trans_eq (Finset.sum_congr rfl (fun i _ => he i U hU))
