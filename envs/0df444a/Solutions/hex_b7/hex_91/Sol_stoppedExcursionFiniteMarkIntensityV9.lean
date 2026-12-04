-- Prove2me | solution 1 for stoppedExcursionFiniteMarkIntensityV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:46:53.034155+00:00
-- url     : https://prove2.me/submissions/7809bc2b-4645-4bcc-b339-e68bffbd24e8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Theorems.hex_0d.hex_1e.Thm_consistentSimpleWindowVoidProbabilityV9
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stoppedExcursionTruncatedMarkVoidLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
    (B : Set ExcursionMarkV2) (hB : MeasurableSet B)
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) :
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : NNReal,
      Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
        ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  have halive (t : NNReal) : MeasurableSet (alive t) := measurableSet_lt measurable_const hLife
  have hnt (t : NNReal) : P (alive t) ≠ ⊤ := measure_ne_top _ _
  have hnz (t : NNReal) : P (alive t) ≠ 0 :=
    (hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel (hnz t) (hnt t)]
  have hFinite : ∀ᵐ w ∂Q 1, ∃ A : Set E, (∀ a ∈ A, 0 < a.1) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite := by
    have hh : ∀ᵐ w ∂(P.restrict (alive 1)), ∃ A : Set E, (∀ a ∈ A, 0 < a.1) ∧
        config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
        {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite := by
      apply (ae_restrict_iff' (halive 1)).mpr
      filter_upwards [hPoints] with w ⟨A,_,hPos,_,hM,hF⟩ hw
      refine ⟨A,fun a ha => (hPos a ha).1,hM,(hF 1 δ hw hδ).subset ?_⟩
      rintro a ⟨ha,h1,hb⟩
      exact ⟨ha,h1,hBd _ hb⟩
    apply ae_iff.mpr
    rw [show Q 1 = (P (alive 1))⁻¹ • P.restrict (alive 1) from rfl,Measure.smul_apply,smul_eq_mul,
      ae_iff.mp hh,mul_zero]
  obtain ⟨r,hr,hV⟩ := consistentSimpleWindowVoidProbabilityV9 Q hQ config hConfig B hB hFinite
    (fun s u => by
      simpa only [Q,Measure.map_smul] using
        stoppedExcursionNormalizedWindowConsistencyV8 P life term config hLife hConfig q hSurv hReg s u)
    (fun s u => stoppedExcursionNormalizedAdjacentProductLawV9 P life term config hLife hConfig
      q hSurv hReg s u)
  refine ⟨r,hr,fun t => ?_⟩
  have hh := hV t
  let R : Set E := {a | a.2 ∈ B}
  have hR : MeasurableSet R := measurable_snd hB
  change Q t {w | ((config w).restrict {a : E | a.1 ≤ t}) R = 0} = _ at hh
  have hE : {w | ((config w).restrict {a : E | a.1 ≤ t}) R = 0} =
      {w | config w {a : E | a.1 ≤ t ∧ a.2 ∈ B} = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq,Measure.restrict_apply hR]
    have h : R ∩ {a : E | a.1 ≤ t} = {a : E | a.1 ≤ t ∧ a.2 ∈ B} := by
      ext a
      exact and_comm
    rw [h]
  rwa [hE] at hh
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stoppedExcursionShiftedSubwindowLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config) (s u H : NNReal) (hH : s+u ≤ H) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    Measure.map next (Q H) = Measure.map (pre u) (Q u) := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
  let g (a : E) := (a.1-s,a.2)
  let R : Set E := {a | a.1 ≤ u}
  let L : Set E := {a | s < a.1}
  let K : Set E := {a | a.1 ≤ s+u}
  let shift (μ : Measure E) := ((μ.restrict L).map g).restrict R
  let next (w : Ω) := shift (config w)
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hL : MeasurableSet L := measurableSet_lt measurable_const measurable_fst
  have hK : MeasurableSet K := measurableSet_le measurable_fst measurable_const
  have hg : Measurable g := (measurable_fst.sub_const s).prodMk measurable_snd
  have hShift : Measurable shift := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [shift,Function.comp_def,Measure.restrict_apply hD,
      Measure.map_apply hg (hD.inter hR),Measure.restrict_apply (hg (hD.inter hR))] using
      Measure.measurable_coe ((hg (hD.inter hR)).inter hL)
  have hPre (t : NNReal) : Measurable (pre t) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [pre,Function.comp_def,Measure.restrict_apply hD] using
      (Measure.measurable_coe (hD.inter (measurableSet_le measurable_fst measurable_const))).comp hConfig
  have hEq : next = shift ∘ pre (s+u) := by
    funext w
    ext D hD
    have he (μ : Measure E) : shift μ D = μ (g ⁻¹' (D ∩ R) ∩ L) := by
      rw [show shift μ D = (((μ.restrict L).map g).restrict R) D from rfl,
        Measure.restrict_apply hD,Measure.map_apply hg (hD.inter hR),
        Measure.restrict_apply (hg (hD.inter hR))]
    change shift (config w) D = shift ((config w).restrict K) D
    rw [he,he,Measure.restrict_apply ((hg (hD.inter hR)).inter hL)]
    have hSub : g ⁻¹' (D ∩ R) ∩ L ⊆ K := by
      rintro a ⟨⟨_,hu⟩,_⟩
      change a.1-s ≤ u at hu
      change a.1 ≤ s+u
      exact (tsub_le_iff_right.mp hu).trans_eq (add_comm _ _)
    rw [Set.inter_eq_left.mpr hSub]
  have hc : Measure.map (pre (s+u)) (Q H) = Measure.map (pre (s+u)) (Q (s+u)) := by
    have hr := stoppedExcursionNormalizedWindowConsistencyV8 P life term config hLife hConfig q hSurv hReg
      (s+u) (H-(s+u))
    simpa only [Q,Measure.map_smul,add_tsub_cancel_of_le hH] using hr
  have hs : Measure.map next (Q H) = Measure.map next (Q (s+u)) := by
    rw [hEq,← Measure.map_map hShift (hPre _),← Measure.map_map hShift (hPre _),hc]
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  letI := hQ s
  letI := hQ u
  letI : IsProbabilityMeasure (Measure.map (pre s) (Q s)) :=
    Measure.isProbabilityMeasure_map (hPre s).aemeasurable
  letI : IsProbabilityMeasure (Measure.map (pre u) (Q u)) :=
    Measure.isProbabilityMeasure_map (hPre u).aemeasurable
  have hAdj : Measure.map (fun w => (pre s w,next w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u)) :=
    stoppedExcursionNormalizedAdjacentProductLawV9 P life term config hLife hConfig q hSurv hReg s u
  have hh := congrArg (Measure.map Prod.snd) hAdj
  have hNext : Measurable next := hShift.comp hConfig
  rw [Measure.map_map measurable_snd ((hPre s).prodMk hNext),
    Measure.map_snd_prod] at hh
  change Measure.map next (Q (s+u)) = _ at hh
  rw [measure_univ,one_smul] at hh
  exact hs.trans hh
open Set
open scoped NNReal
set_option autoImplicit false

private theorem equalLocalTimeMeshPartitionV9 (H : NNReal) (n : Nat) :
    let d := H/((n:NNReal)+1)
    let cell (i : Fin (n+1)) := Ioc ((i.val:NNReal)*d) (((i.val+1:Nat):NNReal)*d)
    (⋃ i, cell i) = Ioc 0 H ∧
    Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
    (∀ i x y, x ∈ cell i → y ∈ cell i → dist x y ≤ (d : ℝ)) := by
  dsimp only
  let d := H/((n:NNReal)+1)
  let C (i : Nat) := Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d)
  have hMono (i j : Nat) (hij : i ≤ j) :
      (i:NNReal)*d ≤ (j:NNReal)*d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have hUnion (k : Nat) : (⋃ i : Fin k, C i.val) = Ioc 0 ((k:NNReal)*d) := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      have he : (⋃ i : Fin (k+1), C i.val) = (⋃ i : Fin k, C i.val) ∪ C k := by
        ext x
        simp only [Set.mem_iUnion,Set.mem_union]
        constructor
        · rintro ⟨i,hi⟩
          by_cases hik : i.val < k
          · exact Or.inl ⟨⟨i.val,hik⟩,hi⟩
          · exact Or.inr ((show i.val = k by omega) ▸ hi)
        · rintro (⟨i,hi⟩|hi)
          · exact ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩,hi⟩
          · exact ⟨⟨k,Nat.lt_succ_self _⟩,hi⟩
      rw [he,ih]
      exact Ioc_union_Ioc_eq_Ioc (by positivity) (hMono k (k+1) (Nat.le_succ _))
  have hEnd : (((n+1:Nat):NNReal)*d) = H := by
    rw [show d = H/((n:NNReal)+1) from rfl,Nat.cast_add,Nat.cast_one,mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have hd (i j : Nat) (hij : i < j) : Disjoint (C i) (C j) := by
    rw [Set.disjoint_left]
    rintro x ⟨_,hxi⟩ ⟨hxj,_⟩
    exact (not_lt_of_ge (hxi.trans (hMono _ _ (Nat.succ_le_of_lt hij)))) hxj
  refine ⟨(hUnion _).trans (by rw [hEnd]),?_,?_⟩
  · intro i j hij
    have hi : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hi with h|h
    · exact hd _ _ h
    · exact (hd _ _ h).symm
  · intro i x y hx hy
    change x ∈ C i.val at hx
    change y ∈ C i.val at hy
    have bound (a b : NNReal) (ha : a ∈ C i.val) (hb : b ∈ C i.val) : (a:ℝ) - b ≤ (d:ℝ) := by
      have h1 : (a:ℝ) ≤ ((i.val:ℝ)+1)*(d:ℝ) := by exact_mod_cast ha.2
      have h2 : (i.val:ℝ)*(d:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb.1.le
      linarith
    rw [NNReal.dist_eq,abs_le]
    exact ⟨by linarith [bound y x hy hx],bound x y hx hy⟩
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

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

private theorem meshOccupiedCellCountsAreBelowAndEventuallyEqualPointCardV9
    {E T : Type} [MetricSpace T] (A : Finset E) (label : E → T)
    (hInj : Set.InjOn label (A : Set E))
    (cell : (n : Nat) → T → Fin (n+1)) (δ : Nat → ℝ)
    (hδ : Tendsto δ atTop (nhds 0))
    (hDiam : ∀ n (a : E), a ∈ A → ∀ (b : E), b ∈ A → cell n (label a) = cell n (label b) → dist (label a) (label b) ≤ δ n) :
    let occupied (n : Nat) (j : Fin (n+1)) := ∃ a ∈ A, cell n (label a) = j
    let S (n : Nat) : ENNReal := ∑ j : Fin (n+1), if occupied n j then 1 else 0
    (∀ n, S n ≤ (A.card : ENNReal)) ∧
    (∀ᶠ n in atTop, S n = (A.card : ENNReal)) := by
  classical
  let J (n : Nat) := A.image (fun a => cell n (label a))
  have ht (n : Nat) : (∑ j : Fin (n+1),
      if ∃ a ∈ A, cell n (label a) = j then (1 : ENNReal) else 0) = (J n).card := by
    rw [show (↑((J n).card) : ENNReal) = ∑ j ∈ J n, (1 : ENNReal) by
      simp [nsmul_eq_mul]]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun j : Fin (n+1) => ∃ a ∈ A, cell n (label a) = j) = J n := by
      ext j
      simp [J]
    rw [he]
  have pair (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) :
      ∀ᶠ n in atTop, cell n (label a) = cell n (label b) → a = b := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ _ => hab)
    · have hne : label a ≠ label b := fun h => hab (hInj ha hb h)
      have hpos : 0 < dist (label a) (label b) := dist_pos.mpr hne
      have hn : ∀ᶠ n in atTop, δ n < dist (label a) (label b) :=
        hδ.eventually (Iio_mem_nhds hpos)
      filter_upwards [hn] with n hsmall he
      exact False.elim (hsmall.not_ge (hDiam n a ha b hb he))
  have hInner (a : E) (ha : a ∈ A) : ∀ᶠ n in atTop, ∀ b ∈ A,
      cell n (label a) = cell n (label b) → a = b := (Filter.eventually_all_finset A).mpr (pair a ha)
  have hEventually : ∀ᶠ n in atTop, ∀ a ∈ A, ∀ b ∈ A,
      cell n (label a) = cell n (label b) → a = b :=
    (Filter.eventually_all_finset A).mpr hInner
  dsimp only
  refine ⟨fun n => ?_,?_⟩
  · rw [ht]
    exact Nat.cast_le.mpr Finset.card_image_le
  · filter_upwards [hEventually] with n hn
    rw [ht]
    have hIn : Set.InjOn (fun a => cell n (label a)) (A : Set E) :=
      fun a ha b hb hh => hn a ha b hb hh
    exact congrArg (Nat.cast : Nat → ENNReal) (Finset.card_image_iff.mpr hIn)
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem finiteSimpleWindowCountFromOccupiedEqualCellsV9
    {E : Type} [MeasurableSpace E]
    (A : Set (NNReal × E)) (hDistinct : Set.InjOn Prod.fst A)
    (B : Set E) (hB : MeasurableSet B) (H : NNReal)
    (hFin : (A ∩ (Ioc 0 H ×ˢ B)).Finite) :
    let μ := Measure.sum (fun a : A => Measure.dirac a.val)
    let d (n : Nat) := H/((n:NNReal)+1)
    let cell (n : Nat) (i : Fin (n+1)) :=
      Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
    let count (n : Nat) : ENNReal :=
      ∑ i : Fin (n+1), if μ (cell n i ×ˢ B) ≠ 0 then 1 else 0
    (∀ n, count n ≤ μ (Ioc 0 H ×ˢ B)) ∧
    ∀ᶠ n in atTop, count n = μ (Ioc 0 H ×ˢ B) := by
  classical
  let F := hFin.toFinset
  let μ := Measure.sum (fun a : A => Measure.dirac a.val)
  let d (n : Nat) := H/((n:NNReal)+1)
  let cell (n : Nat) (i : Fin (n+1)) :=
    Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
  have hMesh (n : Nat) := equalLocalTimeMeshPartitionV9 H n
  have hIn (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) : ∃ i, a ∈ cell n i := by
    have h : a ∈ ⋃ i, cell n i := by rw [(hMesh n).1]; exact ha
    exact Set.mem_iUnion.mp h
  let idx (n : Nat) (a : NNReal) : Fin (n+1) :=
    if ha : a ∈ Ioc 0 H then Classical.choose (hIn n a ha) else ⟨0,Nat.succ_pos _⟩
  have hf (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) : a ∈ cell n (idx n a) := by
    simp only [idx,dif_pos ha]
    exact Classical.choose_spec (hIn n a ha)
  have hCellSub (n : Nat) (i : Fin (n+1)) : cell n i ⊆ Ioc 0 H := by
    intro a ha
    have h : a ∈ ⋃ i, cell n i := Set.mem_iUnion.mpr ⟨i,ha⟩
    rwa [(hMesh n).1] at h
  have he (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) (i : Fin (n+1)) :
      a ∈ cell n i ↔ idx n a = i := by
    constructor
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp ((hMesh n).2.1 hn) (hf n a ha) hi
    · intro hi
      exact hi ▸ hf n a ha
  have hMeas (n : Nat) (i : Fin (n+1)) : MeasurableSet (cell n i ×ˢ B) :=
    measurableSet_Ioc.prod hB
  have hSub (n : Nat) (i : Fin (n+1)) :
      A ∩ (cell n i ×ˢ B) ⊆ A ∩ (Ioc 0 H ×ˢ B) :=
    fun a ha => ⟨ha.1,hCellSub n i ha.2.1,ha.2.2⟩
  have hOcc (n : Nat) (i : Fin (n+1)) : μ (cell n i ×ˢ B) ≠ 0 ↔
      ∃ a ∈ F, idx n a.1 = i := by
    let G := hFin.subset (hSub n i)
    rw [show μ (cell n i ×ˢ B) = (G.toFinset.card : ENNReal) from
      pointSumCountEqualsFiniteIntersectionCardV9 A _ (hMeas n i) G]
    constructor
    · intro h
      have hn : G.toFinset.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (by simpa using h))
      obtain ⟨a,ha⟩ := hn
      have hga := G.mem_toFinset.mp ha
      have hfa := hSub n i hga
      exact ⟨a,hFin.mem_toFinset.mpr hfa,(he n a.1 hfa.2.1 i).mp hga.2.1⟩
    · rintro ⟨a,ha,hi⟩
      have hfa := hFin.mem_toFinset.mp ha
      have hg : a ∈ G.toFinset := G.mem_toFinset.mpr ⟨hfa.1,(he n a.1 hfa.2.1 i).mpr hi,hfa.2.2⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨a,hg⟩).ne'
  have hInjective : Set.InjOn Prod.fst (F : Set (NNReal × E)) :=
    fun a ha b hb h => hDistinct (hFin.mem_toFinset.mp ha).1 (hFin.mem_toFinset.mp hb).1 h
  have hDiam (n : Nat) (a : NNReal × E) (ha : a ∈ F) (b : NNReal × E) (hb : b ∈ F)
      (h : idx n a.1 = idx n b.1) : dist a.1 b.1 ≤ (d n : ℝ) := by
    apply (hMesh n).2.2 (idx n a.1)
    · exact hf n a.1 (hFin.mem_toFinset.mp ha).2.1
    · rw [h]
      exact hf n b.1 (hFin.mem_toFinset.mp hb).2.1
  have hDelta : Tendsto (fun n => (d n : ℝ)) atTop (nhds 0) := by
    have ht : Tendsto (fun n : Nat => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun n : Nat => ((n:ℝ)+1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht
    simpa only [d,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,div_eq_mul_inv,mul_zero]
      using (tendsto_const_nhds (x := (H:ℝ))).mul hi
  have h := meshOccupiedCellCountsAreBelowAndEventuallyEqualPointCardV9 F Prod.fst hInjective idx
    (fun n => (d n : ℝ)) hDelta hDiam
  have hFull : μ (Ioc 0 H ×ˢ B) = (F.card : ENNReal) :=
    pointSumCountEqualsFiniteIntersectionCardV9 A _ (measurableSet_Ioc.prod hB) hFin
  change (∀ n, (∑ i : Fin (n+1), if μ (cell n i ×ˢ B) ≠ 0 then (1 : ENNReal) else 0)
      ≤ μ (Ioc 0 H ×ˢ B)) ∧
    ∀ᶠ n in atTop, (∑ i : Fin (n+1), if μ (cell n i ×ˢ B) ≠ 0 then (1 : ENNReal) else 0)
      = μ (Ioc 0 H ×ˢ B)
  simp only [hOcc,hFull]
  exact h
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem exponentialMeshOccupancyExpectationLimitV9 (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : Nat => ((n+1 : Nat) : ENNReal) *
      (1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1)))))
      atTop (nhds (ENNReal.ofReal r)) := by
  let a (n : Nat) : ℝ := (n:ℝ)+1
  have ha : ∀ n, 0 < a n := by intro n; dsimp [a]; positivity
  have htop : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n => (a n)⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero.comp htop
  have hlim : Tendsto (fun n => a n * (1-Real.exp (-r/a n))) atTop (nhds r) := by
    by_cases hr0 : r = 0
    · simp [hr0,tendsto_const_nhds]
    let b (n : Nat) := -r/a n
    have hbn : ∀ n, b n ≠ 0 := fun n => div_ne_zero (neg_ne_zero.mpr hr0) (ha n).ne'
    have hbzero : Tendsto b atTop (nhds (0 : ℝ)) := by
      simpa only [b,div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := -r)).mul hzero
    have hb : Tendsto b atTop (nhdsWithin (0 : ℝ) ({0}ᶜ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbzero,Eventually.of_forall hbn⟩
    have hs := (Real.hasDerivAt_exp (0:ℝ)).tendsto_slope_zero.comp hb
    have H := (tendsto_const_nhds (x := -r)).mul hs
    have hc : Tendsto (fun n => a n * (Real.exp (-r/a n)-1)) atTop (nhds (-r)) := by
      convert H using 1
      · funext n
        simp only [Function.comp_def,zero_add,Real.exp_zero,smul_eq_mul,b]
        field_simp
      · simp
    convert hc.neg using 1
    · funext n; ring
    · simp
  have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  convert hreal using 1
  funext n
  have hle : Real.exp (-r/a n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (ha n).le)
  simp only [Function.comp_def,ENNReal.ofReal_mul (ha n).le,
    ENNReal.ofReal_sub 1 (Real.exp_nonneg _),ENNReal.ofReal_one]
  have hx : ENNReal.ofReal (a n) = ((n+1 : Nat) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    simp [a]
  rw [hx]
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem simpleCountMeanFromEqualWindowVoidProbabilitiesV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ENNReal)
    (C : (n : Nat) → Fin (n+1) → Set Ω)
    (hC : ∀ n i, MeasurableSet (C n i))
    (r : ℝ) (hr : 0 ≤ r)
    (hVoid : ∀ n i, P (C n i)ᶜ = ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))))
    (hLe : ∀ n, ∀ᵐ w ∂P, (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) ≤ N w)
    (hEventually : ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) = N w) :
    (∫⁻ w, N w ∂P) = ENNReal.ofReal r := by
  classical
  let F (n : Nat) (w : Ω) := ∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w
  have hf (n : Nat) : Measurable (F n) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hC n i))
  have hIntegral (n : Nat) : (∫⁻ w, F n w ∂P) = ((n+1 : Nat) : ENNReal) *
      (1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1)))) := by
    unfold F
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hC n i))]
    have hm (i : Fin (n+1)) : P (C n i) = 1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))) := by
      have h := measure_compl (μ := P) (hC n i).compl (measure_ne_top _ ((C n i)ᶜ))
      rw [compl_compl,measure_univ,hVoid n i] at h
      exact h
    simp only [lintegral_indicator_const (hC _ _),one_mul,hm,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hlim : Tendsto (fun n => ∫⁻ w, F n w ∂P) atTop (nhds (ENNReal.ofReal r)) := by
    simpa only [hIntegral] using exponentialMeshOccupancyExpectationLimitV9 r hr
  have hNlim : ∀ᵐ w ∂P, liminf (fun n => F n w) atTop = N w := by
    filter_upwards [hEventually] with w hw
    have hpoint : (fun n => F n w) =ᶠ[atTop] (fun _ => N w) := hw
    exact (tendsto_const_nhds.congr' hpoint.symm).liminf_eq
  apply le_antisymm
  · rw [← lintegral_congr_ae hNlim,← hlim.liminf_eq]
    exact lintegral_liminf_le hf
  · apply le_of_tendsto hlim
    exact Eventually.of_forall (fun n => lintegral_mono_ae (hLe n))
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
    (B : Set ExcursionMarkV2) (hB : MeasurableSet B)
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) :
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∃ r : ℝ, 0 ≤ r ∧
      (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q 1) = ENNReal.ofReal r ∧
      ∀ t : NNReal,
        Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
          ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by
  classical
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let d (n : Nat) : NNReal := 1/((n:NNReal)+1)
  let C (n : Nat) (i : Fin (n+1)) : Set Ω :=
    {w | config w (Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n) ×ˢ B) ≠ 0}
  let N (w : Ω) := config w (Ioc 0 1 ×ˢ B)
  have halive (t : NNReal) : MeasurableSet (alive t) := measurableSet_lt measurable_const hLife
  letI : IsProbabilityMeasure (Q 1) := by
    constructor
    change (((P (alive 1))⁻¹ • P.restrict (alive 1)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv 1).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  obtain ⟨r,hr,hVoid⟩ := stoppedExcursionTruncatedMarkVoidLawV9 P life term config
    hLife hConfig q hSurv hReg hPoints B hB δ hδ hBd
  have hCv (n : Nat) (i : Fin (n+1)) : MeasurableSet (C n i) :=
    (measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hConfig)
      measurable_const).compl
  have hGood : ∀ᵐ w ∂Q 1, ∃ A : Set E, Set.InjOn Prod.fst A ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (A ∩ (Ioc 0 1 ×ˢ B)).Finite := by
    have h : ∀ᵐ w ∂(P.restrict (alive 1)), ∃ A : Set E, Set.InjOn Prod.fst A ∧
        config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
        (A ∩ (Ioc 0 1 ×ˢ B)).Finite := by
      apply (ae_restrict_iff' (halive 1)).mpr
      filter_upwards [hPoints] with w ⟨A,_,_,hDist,hCfg,hF⟩ hw
      refine ⟨A,hDist,hCfg,(hF 1 δ hw hδ).subset ?_⟩
      rintro a ⟨ha,ht,hb⟩
      exact ⟨ha,ht.2,hBd _ hb⟩
    apply ae_iff.mpr
    rw [show Q 1 = (P (alive 1))⁻¹ • P.restrict (alive 1) from rfl,Measure.smul_apply,smul_eq_mul,
      ae_iff.mp h,mul_zero]
  have hm (n : Nat) (i : Fin (n+1)) : Q 1 (C n i)ᶜ =
      ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))) := by
    let s : NNReal := (i.val:NNReal)*d n
    let u : NNReal := d n
    have hEnd : s+u = ((i.val+1:Nat):NNReal)*d n := by
      simp only [s,u,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hH : s+u ≤ 1 := by
      rw [hEnd]
      have hi : ((i.val+1:Nat):NNReal) ≤ ((n:NNReal)+1) := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by
        rw [show d n = 1/((n:NNReal)+1) from rfl,mul_comm]
        exact div_mul_cancel₀ _ (by positivity))
    let R : Set E := {a | a.2 ∈ B}
    have hR : MeasurableSet R := measurable_snd hB
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    let pre (w : Ω) := (config w).restrict {a : E | a.1 ≤ u}
    have hr' (S : Set E) (hS : MeasurableSet S) : Measurable (fun μ : Measure E => μ.restrict S) := by
      apply Measure.measurable_of_measurable_coe
      intro D hD
      simpa only [Measure.restrict_apply hD,Function.comp_def] using Measure.measurable_coe (hD.inter hS)
    have hpre : Measurable pre := (hr' _ (measurableSet_le measurable_fst measurable_const)).comp hConfig
    have hg : Measurable (fun a : E => (a.1-s,a.2)) := (measurable_fst.sub_const _).prodMk measurable_snd
    have hMap : Measurable (fun μ : Measure E => μ.map (fun a : E => (a.1-s,a.2))) := by
      apply Measure.measurable_of_measurable_coe
      intro D hD
      simpa only [Measure.map_apply hg hD,Function.comp_def] using Measure.measurable_coe (hg hD)
    have hn : Measurable next := (hr' _ (measurableSet_le measurable_fst measurable_const)).comp
      (hMap.comp ((hr' _ (measurableSet_lt measurable_const measurable_fst)).comp hConfig))
    have hlaw : Measure.map next (Q 1) = Measure.map pre (Q u) :=
      stoppedExcursionShiftedSubwindowLawV9 P life term config hLife hConfig q hSurv hReg s u 1 hH
    let V : Set (Measure E) := {μ | μ R = 0}
    have hV : MeasurableSet V := measurableSet_eq_fun (Measure.measurable_coe hR) measurable_const
    have h := congrArg (fun μ : Measure (Measure E) => μ V) hlaw
    change (Measure.map next _) V = (Measure.map pre _) V at h
    rw [Measure.map_apply hn hV,Measure.map_apply hpre hV] at h
    have hp : pre ⁻¹' V = {w | config w {a : E | a.1 ≤ u ∧ a.2 ∈ B} = 0} := by
      ext w
      change (config w).restrict {a : E | a.1 ≤ u} R = 0 ↔ _
      rw [Measure.restrict_apply hR]
      have he : R ∩ {a : E | a.1 ≤ u} = {a : E | a.1 ≤ u ∧ a.2 ∈ B} := by
        ext a; exact and_comm
      rw [he]
      rfl
    have he : next ⁻¹' V = (C n i)ᶜ := by
      ext w
      change next w R = 0 ↔ ¬ config w (Ioc s (((i.val+1:Nat):NNReal)*d n) ×ˢ B) ≠ 0
      rw [not_ne_iff,← hEnd]
      have hRm : MeasurableSet {a : E | a.1 ≤ u} := measurableSet_le measurable_fst measurable_const
      change ((((config w).restrict {a : E | s < a.1}).map (fun a : E => (a.1-s,a.2))).restrict
        {a : E | a.1 ≤ u}) R = 0 ↔ _
      rw [Measure.restrict_apply hR,Measure.map_apply hg (hR.inter hRm),
        Measure.restrict_apply (hg (hR.inter hRm))]
      have heq : (fun a : E => (a.1-s,a.2)) ⁻¹'
          (R ∩ {a : E | a.1 ≤ u}) ∩ {a : E | s < a.1} = Ioc s (s+u) ×ˢ B := by
        ext a
        change (a.2 ∈ B ∧ a.1-s ≤ u) ∧ s < a.1 ↔ (s < a.1 ∧ a.1 ≤ s+u) ∧ a.2 ∈ B
        rw [tsub_le_iff_right,add_comm u s]
        tauto
      rw [heq]
    rw [hp,he,hVoid u] at h
    rw [h,show (-r*(u:ℝ)) = -r/((n:ℝ)+1) by
      simp only [u,d,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,div_eq_mul_inv,mul_one,one_mul]]
  have hOcc : ∀ᵐ w ∂Q 1,
      (∀ n, (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) ≤ N w) ∧
      ∀ᶠ n in atTop, (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) = N w := by
    filter_upwards [hGood] with w ⟨A,hIn,hCf,hFin⟩
    have hh := finiteSimpleWindowCountFromOccupiedEqualCellsV9 A hIn B hB 1 hFin
    have hEq (n : Nat) (i : Fin (n+1)) : (C n i).indicator (fun _ => (1 : ENNReal)) w =
      if config w (Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n) ×ˢ B) ≠ 0 then 1 else 0 := by
      rw [Set.indicator_apply]
      rfl
    simp only [hEq,N,hCf]
    exact hh
  refine ⟨r,hr,?_,hVoid⟩
  exact simpleCountMeanFromEqualWindowVoidProbabilitiesV9 (Q 1) N C hCv r hr hm
    (fun n => by filter_upwards [hOcc] with w hw; exact hw.1 n)
    (by filter_upwards [hOcc] with w hw; exact hw.2)
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem finiteExcursionIntensityFromUnitWindowMeanV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (Q : Measure Ω) (config : Ω → Measure (NNReal × E)) (hConfig : Measurable config)
    (ζ : E → WithTop NNReal) (hζ : Measurable ζ)
    (hBad : ∀ᵐ w ∂Q, config w (Ioc 0 1 ×ˢ {a | ζ a = ⊤ ∨ ζ a = 0}) = 0)
    (hMean : ∀ n : Nat, (∫⁻ w, config w
      (Ioc 0 1 ×ˢ {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}) ∂Q) ≠ ⊤) :
    ∃ ν : Measure E, SigmaFinite ν ∧ ν {a | ζ a = ⊤ ∨ ζ a = 0} = 0 ∧
      ∀ B : Set E, MeasurableSet B →
        ν B = (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q) := by
  let U : Set (NNReal × E) := Ioc 0 1 ×ˢ (Set.univ : Set E)
  let kernel (w : Ω) := ((config w).restrict U).map Prod.snd
  let ν := Q.bind kernel
  have hEval (w : Ω) (B : Set E) (hB : MeasurableSet B) :
      kernel w B = config w (Ioc 0 1 ×ˢ B) := by
    rw [show kernel w B = (((config w).restrict U).map Prod.snd) B from rfl,
      Measure.map_apply measurable_snd hB,Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext a
    simp [U,and_comm]
  have hK : Measurable kernel := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [Function.comp_def,hEval _ _ hB] using
      (Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hConfig
  have hν (B : Set E) (hB : MeasurableSet B) : ν B = (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q) := by
    rw [show ν = Q.bind kernel from rfl,Measure.bind_apply hB hK.aemeasurable]
    simp_rw [hEval _ _ hB]
  let Bad : Set E := {a | ζ a = ⊤ ∨ ζ a = 0}
  have hBadm : MeasurableSet Bad :=
    (measurableSet_eq_fun hζ measurable_const).union (measurableSet_eq_fun hζ measurable_const)
  have hZero : ν Bad = 0 := by
    rw [hν Bad hBadm, lintegral_congr_ae hBad,lintegral_zero]
  let D (n : Nat) : Set E :=
    {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}
  have hD (n : Nat) : MeasurableSet (D n) :=
    (measurableSet_le measurable_const hζ).inter (measurableSet_eq_fun hζ measurable_const).compl
  let S : Set (Set E) := Set.range D ∪ {Bad}
  have hCover : ⋃₀ S = Set.univ := by
    ext b
    simp only [Set.mem_univ,iff_true]
    by_cases hb : b ∈ Bad
    · exact Set.mem_sUnion.mpr ⟨Bad,Or.inr rfl,hb⟩
    · have hT : ζ b ≠ ⊤ := fun h => hb (Or.inl h)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hT
      have hvp : 0 < v := by
        apply pos_of_ne_zero
        intro h
        apply hb
        exact Or.inr (by simpa only [h,WithTop.coe_zero] using hv.symm)
      obtain ⟨n,hn⟩ := exists_nat_gt (1/v : NNReal)
      have ht : 1/((n:NNReal)+1) ≤ v := by
        have hb' : (1/v : NNReal) ≤ (n:NNReal)+1 := hn.le.trans le_self_add
        have hc := (div_le_iff₀ hvp).mp hb'
        exact (div_le_iff₀ (show 0 < (n:NNReal)+1 by positivity)).2 (by simpa only [mul_comm] using hc)
      exact Set.mem_sUnion.mpr ⟨D n,Or.inl ⟨n,rfl⟩,
        ⟨(WithTop.coe_le_coe.mpr ht).trans_eq hv,hT⟩⟩
  have hSF : SigmaFinite ν := by
    apply Measure.sigmaFinite_of_countable ((Set.countable_range D).union (Set.countable_singleton Bad)) _ hCover
    rintro T (⟨n,rfl⟩|h)
    · exact lt_top_iff_ne_top.mpr ((hν (D n) (hD n)).trans_ne (hMean n))
    · change T = Bad at h
      rw [h,hZero]
      exact ENNReal.zero_lt_top
  exact ⟨ν,hSF,hZero,hν⟩
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
    :
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∃ ν : Measure ExcursionMarkV2, SigmaFinite ν ∧ ν {a | excursionLifetimeV2 a = ⊤} = 0 ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B →
        ν B = ∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q 1) ∧
      ∀ (B : Set ExcursionMarkV2), MeasurableSet B →
        ∀ δ : NNReal, 0 < δ →
        (∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
        ν B ≠ ⊤ ∧ ∀ t : NNReal,
          Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
            ENNReal.ofReal (Real.exp (-(ν B).toReal * (t:ℝ))) := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let ζ := excursionLifetimeV2
  have hζ : Measurable ζ := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  let Bad : Set ExcursionMarkV2 := {a | ζ a = ⊤ ∨ ζ a = 0}
  have hBm : MeasurableSet Bad :=
    (measurableSet_eq_fun hζ measurable_const).union (measurableSet_eq_fun hζ measurable_const)
  have hB : ∀ᵐ w ∂P, config w (Ioc 0 1 ×ˢ Bad) = 0 := by
    filter_upwards [hPoints] with w ⟨A,_,hPos,_,hC,_⟩
    rw [hC,Measure.sum_apply _ (measurableSet_Ioc.prod hBm)]
    have hh (a : A) : Measure.dirac a.val (Ioc 0 1 ×ˢ Bad) = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod hBm),Set.indicator_of_notMem]
      intro ha
      rcases ha.2 with hb|hb
      · exact (hPos a.val a.property).2.2 hb
      · have hv : 0 < ζ a.val.2 := a.val.2.property.1
        exact hv.ne' hb
    simp_rw [hh,tsum_zero]
  have hB' : ∀ᵐ w ∂Q 1, config w (Ioc 0 1 ×ˢ Bad) = 0 := by
    have hh : ∀ᵐ w ∂(P.restrict (alive 1)), config w (Ioc 0 1 ×ˢ Bad) = 0 :=
      ae_restrict_of_ae hB
    apply ae_iff.mpr
    rw [show Q 1 = (P (alive 1))⁻¹ • P.restrict (alive 1) from rfl,Measure.smul_apply,smul_eq_mul,
      ae_iff.mp hh,mul_zero]
  let D (n : Nat) : Set ExcursionMarkV2 :=
    {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}
  have hD (n : Nat) : MeasurableSet (D n) :=
    (measurableSet_le measurable_const hζ).inter (measurableSet_eq_fun hζ measurable_const).compl
  have hInt (n : Nat) : (∫⁻ w, config w (Ioc 0 1 ×ˢ D n) ∂Q 1) ≠ ⊤ := by
    obtain ⟨r,hr,hm,_⟩ := stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9 P life term config hLife hConfig
      q hSurv hReg hPoints (D n) (hD n) (1/((n:NNReal)+1)) (by positivity) (fun _ h => h.1)
    exact hm.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨ν,hνSF,hνBad,hν⟩ := finiteExcursionIntensityFromUnitWindowMeanV9 (Q 1) config hConfig ζ hζ hB' hInt
  have hz : ν {a | excursionLifetimeV2 a = ⊤} = 0 := measure_mono_null (fun _ h => Or.inl h) hνBad
  refine ⟨ν,hνSF,hz,hν,?_⟩
  intro B hBm δ hδ hBd
  obtain ⟨r,hr,hm,hV⟩ := stoppedExcursionTruncatedVoidRateEqualsUnitMeanV9 P life term config hLife hConfig
    q hSurv hReg hPoints B hBm δ hδ hBd
  have he : ν B = ENNReal.ofReal r := (hν B hBm).trans hm
  refine ⟨he.trans_ne ENNReal.ofReal_ne_top,fun t => ?_⟩
  rw [he,ENNReal.toReal_ofReal hr]
  exact hV t
