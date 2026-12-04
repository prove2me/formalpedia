-- Prove2me | solution 1 for simpleLocallyFinitePointGeometryTransfersByLawV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:54.488743+00:00
-- url     : https://prove2.me/submissions/9e050aff-52ed-439b-9bf8-4783bde56518

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
open MeasureTheory Set
open scoped ENNReal NNReal Function
set_option autoImplicit false
private theorem allSeparatingCountsZeroOneDiracV10
    {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (A : ℕ → Set E) (hAm : ∀ n, MeasurableSet (A n))
    (hAsep : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E),
      (∀ n, x ∈ A n ↔ y ∈ A n) → x = y)
    (h01 : ∀ n, μ (A n) = 0 ∨ μ (A n) = 1) : ∃ x, μ = Measure.dirac x := by
  classical
  let B := fun n => if h : μ (A n) = 1 then A n else (A n)ᶜ
  have mBn : MeasurableSet (⋂ n, B n) := by
    refine MeasurableSet.iInter fun n ↦ ?_
    simp only [dite_eq_ite, B]
    split_ifs
    · exact hAm n
    · exact (hAm n).compl
  have hBn : μ (⋂ n, B n) = 1 := by
    refine (prob_compl_eq_zero_iff mBn).mp ?_
    simp only [dite_eq_ite, compl_iInter, measure_iUnion_null_iff, B]
    intro n
    split_ifs with h
    · simp_all
    · rw [compl_compl]
      rcases h01 n with (h₀ | h₁)
      · exact h₀
      · simp_all
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ⋂ n, B n = {x₀} := by
    simp_rw [eq_singleton_iff_unique_mem]
    have neBn : (⋂ n, B n).Nonempty := by
      by_contra! h
      rw [h] at hBn
      simp_all
    refine ⟨neBn.some, neBn.some_mem, fun y hy ↦ ?_⟩
    refine hAsep y (by trivial) neBn.some (by trivial) fun n ↦ ?_
    have hsome := neBn.some_mem
    simp only [dite_eq_ite, mem_iInter, B] at hsome hy
    specialize hsome n
    specialize hy n
    constructor
    · intro h
      split_ifs at hy with hμAn
      · simpa [hμAn] using! hsome
      · contradiction
    · intro h
      split_ifs at hsome with hμAn
      · simpa [hμAn] using! hy
      · contradiction
  use x₀
  ext s hs
  by_cases h : x₀ ∈ s
  · simp [h]
    have : μ {x₀} ≤ μ s := measure_mono (μ := μ) (by grind)
    rw [← hx₀, hBn] at this
    simp_all
  · simp [h]
    have : μ s ≤ μ {x₀}ᶜ := measure_mono (μ := μ) (by grind)
    rw [← hx₀, measure_compl mBn (by simp), MeasureTheory.measure_univ, hBn] at this
    simp_all

private theorem measurableZeroOrSingleAtomRestrictionV10
    {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (U : Set E) (hU : MeasurableSet U) :
    MeasurableSet {μ : Measure E | μ.restrict U = 0 ∨ ∃ a : E, μ.restrict U = Measure.dirac a} := by
  classical
  letI : MeasurableSingletonClass E := MeasurableSpace.measurableSingletonClass_of_countablySeparated
  obtain ⟨A,hAm,hAsep⟩ := exists_seq_separating (α := E) MeasurableSet.univ univ
  let ev (S : Set E) (μ : Measure E) := (μ.restrict U) S
  have mev (S : Set E) (hS : MeasurableSet S) : Measurable (ev S) := by
    simpa [ev,Measure.restrict_apply hS] using Measure.measurable_coe (hS.inter hU)
  have he : {μ : Measure E | μ.restrict U = 0 ∨ ∃ a : E, μ.restrict U = Measure.dirac a} =
      {μ | ev univ μ = 0} ∪ ({μ | ev univ μ = 1} ∩ ⋂ n, {μ | ev (A n) μ = 0 ∨ ev (A n) μ = 1}) := by
    ext μ
    simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_iInter]
    constructor
    · rintro (h | ⟨a,h⟩)
      · exact Or.inl (by change (μ.restrict U) univ = 0; rw [h]; rfl)
      · refine Or.inr ⟨by change (μ.restrict U) univ = 1; rw [h]; simp,fun n => ?_⟩
        dsimp [ev]; rw [h,Measure.dirac_apply' _ (hAm n)]
        by_cases ha : a ∈ A n <;> simp [ha]
    · rintro (h | ⟨h,q⟩)
      · exact Or.inl (Measure.measure_univ_eq_zero.mp h)
      · letI : IsProbabilityMeasure (μ.restrict U) := ⟨h⟩
        exact Or.inr (allSeparatingCountsZeroOneDiracV10 (μ.restrict U) A hAm hAsep q)
  rw [he]
  exact (measurableSet_eq_fun (mev _ MeasurableSet.univ) measurable_const).union
    ((measurableSet_eq_fun (mev _ MeasurableSet.univ) measurable_const).inter (MeasurableSet.iInter fun n =>
      (measurableSet_eq_fun (mev _ (hAm n)) measurable_const).union (measurableSet_eq_fun (mev _ (hAm n)) measurable_const)))

private theorem measurableSimplePointSlabCertificateV10
    {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (t : E → NNReal) (ht : Measurable t)
    (C : ℕ → ℕ → ℕ → Set E) (hm : ∀ k n i, MeasurableSet (C k n i)) :
    MeasurableSet {μ : Measure E | μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
      μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} := by
  have he : {μ : Measure E | μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
      μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} =
      {μ : Measure E | μ (t ⁻¹' {0}) = 0} ∩ ⋂ k, ⋃ n, ⋂ i,
        {μ : Measure E | μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
  rw [he]
  exact (measurableSet_eq_fun (Measure.measurable_coe (ht (measurableSet_singleton 0))) measurable_const).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      measurableZeroOrSingleAtomRestrictionV10 (C k n i) (hm k n i))

private theorem countableZeroDiracRestrictionsAssembleV10
    {E I : Type} [MeasurableSpace E] [Countable I]
    (μ : Measure E) (U : I → Set E)
    (hU : ∀ i, MeasurableSet (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hu : ⋃ i, U i = univ)
    (h01 : ∀ i, μ.restrict (U i) = 0 ∨ ∃ x : E, μ.restrict (U i) = Measure.dirac x) :
    ∃ A : Set E, A.Countable ∧
      (∀ a ∈ A, ∃ i, a ∈ U i ∧ μ.restrict (U i) = Measure.dirac a) ∧
      μ = Measure.sum (fun a : A => Measure.dirac a.val) := by
  classical
  let J : Set I := {i | μ.restrict (U i) ≠ 0}
  have hx (j : J) : ∃ x : E, μ.restrict (U j.val) = Measure.dirac x :=
    (h01 j.val).resolve_left j.property
  choose f hf using hx
  have hmem (j : J) : f j ∈ U j.val := by
    by_contra hn
    have he := congrArg (fun ν : Measure E => ν (U j.val)ᶜ) (hf j)
    simpa [Measure.restrict_apply (hU j.val).compl, Measure.dirac_apply' _ (hU j.val).compl, hn] using he
  have hi : Function.Injective f := by
    intro a b hab
    by_contra h
    have hn : a.val ≠ b.val := fun he => h (Subtype.ext he)
    exact Set.disjoint_left.mp (hd hn) (hmem a) (hab ▸ hmem b)
  refine ⟨Set.range f, Set.countable_range f, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩; exact ⟨j.val,hmem j,hf j⟩
  · have hall : μ = Measure.sum fun i => μ.restrict (U i) := by
      simpa [hu] using (Measure.restrict_iUnion (μ := μ) hd hU)
    rw [hall]
    ext S hS
    rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS, ← (Equiv.ofInjective f hi).tsum_eq
      (fun a : Set.range f => Measure.dirac a.val S)]
    change _ = ∑' j : J, Measure.dirac (f j) S
    calc
      ∑' i, μ.restrict (U i) S = ∑' j : J, μ.restrict (U j.val) S := by
        rw [tsum_subtype J (fun i => μ.restrict (U i) S)]
        apply tsum_congr
        intro i
        by_cases hj : i ∈ J
        · simp [hj]
        · have hz : μ.restrict (U i) = 0 := by simpa [J] using hj
          simp [hj,hz]
      _ = _ := tsum_congr (fun j => congrArg (fun ν : Measure E => ν S) (hf j))

private theorem simplePointGeometryFromMeasurableSlabCertificateV10
    {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (t : E → NNReal) (W : ℕ → Set E) (hW : ∀ k, MeasurableSet (W k))
    (hmono : Monotone W) (hcover : ⋃ k, W k = univ)
    (C : ℕ → ℕ → ℕ → Set E) (hm : ∀ k n i, MeasurableSet (C k n i))
    (hpart : ∀ k n, ⋃ i, C k n i = W k)
    (hdis : ∀ k n, Pairwise (fun i j => Disjoint (C k n i) (C k n j)))
    (hlabel : ∀ k n i x, x ∈ C k n i → ∀ y ∈ W k, t x = t y → y ∈ C k n i)
    (μ : Measure E) (hzero : μ (t ⁻¹' {0}) = 0)
    (hcert : ∀ k, ∃ n, ∀ i, μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a) :
    ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ μ = Measure.sum (fun a : A => Measure.dirac a.val) := by
  classical
  choose n hn using hcert
  let V (p : ℕ × ℕ) := disjointed W p.1 ∩ C p.1 (n p.1) p.2
  have hV (p) : MeasurableSet (V p) := (MeasurableSet.disjointed hW _).inter (hm _ _ _)
  have hdV : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    by_cases he : k = l
    · subst l
      have hij : i ≠ j := by simpa using h
      exact (hdis k (n k) hij).mono inter_subset_right inter_subset_right
    · exact (disjoint_disjointed W he).mono inter_subset_left inter_subset_left
  have huV : ⋃ p, V p = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ k, disjointed W k := by rw [iUnion_disjointed,hcover]; trivial
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have hx' := disjointed_subset W k hk
    rw [← hpart k (n k)] at hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨(k,i),hk,hi⟩
  have h01V (p : ℕ × ℕ) : μ.restrict (V p) = 0 ∨ ∃ a, μ.restrict (V p) = Measure.dirac a := by
    have he := Measure.restrict_restrict_of_subset (μ := μ) (s := V p)
      (t := C p.1 (n p.1) p.2) inter_subset_right
    rw [← he]
    rcases hn p.1 p.2 with hz | ⟨a,ha⟩
    · exact Or.inl (by rw [hz]; simp)
    · rw [ha,restrict_dirac' (hV p)]
      split_ifs with h
      · exact Or.inr ⟨a,rfl⟩
      · exact Or.inl rfl
  obtain ⟨A,hA,hloc,he⟩ := countableZeroDiracRestrictionsAssembleV10 μ V hV hdV huV h01V
  have hatom (a : E) (ha : a ∈ A) : μ {a} = 1 := by
    obtain ⟨i,hi,hμ⟩ := hloc a ha
    have hh := congrArg (fun ν : Measure E => ν {a}) hμ
    simpa [Measure.restrict_apply (measurableSet_singleton a),hi] using hh
  refine ⟨A,hA,?_,?_,he⟩
  · intro a ha
    apply pos_iff_ne_zero.mpr
    intro hh
    have hz : μ {a} = 0 := measure_mono_null (singleton_subset_iff.mpr hh) hzero
    simpa [hatom a ha] using hz
  · intro a ha b hb hab
    obtain ⟨k,hk⟩ : ∃ k, a ∈ W k := mem_iUnion.mp (by rw [hcover]; trivial)
    obtain ⟨l,hl⟩ : ∃ l, b ∈ W l := mem_iUnion.mp (by rw [hcover]; trivial)
    let K := max k l
    have haK : a ∈ W K := hmono (le_max_left k l) hk
    have hbK : b ∈ W K := hmono (le_max_right k l) hl
    rw [← hpart K (n K)] at haK
    obtain ⟨i,hai⟩ := mem_iUnion.mp haK
    have hbi := hlabel K (n K) i a hai b hbK hab
    have ha' : (μ.restrict (C K (n K) i)) {a} = 1 := by
      simp [Measure.restrict_apply (measurableSet_singleton a),hai,hatom a ha]
    have hb' : (μ.restrict (C K (n K) i)) {b} = 1 := by
      simp [Measure.restrict_apply (measurableSet_singleton b),hbi,hatom b hb]
    rcases hn K i with hz | ⟨z,hz⟩
    · simp [hz] at ha'
    · rw [hz,dirac_eq_one_iff_mem (measurableSet_singleton a)] at ha'
      rw [hz,dirac_eq_one_iff_mem (measurableSet_singleton b)] at hb'
      exact (show z = a from ha').symm.trans (show z = b from hb')

private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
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
    _ = _ := ENNReal.tsum_set_one _


private theorem subsingletonAtomCellRestrictionV10
    {E : Type} [MeasurableSpace E] (A U : Set E) (hU : MeasurableSet U)
    (hs : (A ∩ U).Subsingleton) :
    let μ := Measure.sum (fun a : A => Measure.dirac a.val)
    μ.restrict U = 0 ∨ ∃ a : E, a ∈ A ∩ U ∧ μ.restrict U = Measure.dirac a := by
  classical
  dsimp only
  by_cases hn : (A ∩ U).Nonempty
  · obtain ⟨x,hx⟩ := hn
    refine Or.inr ⟨x,hx,?_⟩
    let x' : A := ⟨x,hx.1⟩
    ext S hS
    rw [Measure.restrict_apply hS,Measure.sum_apply _ (hS.inter hU)]
    rw [tsum_eq_single x']
    · by_cases hxS : x ∈ S <;> simp [x',Measure.dirac_apply' _ (hS.inter hU),Measure.dirac_apply' _ hS,hx.2,hxS]
    · intro b hb
      have hout : b.val ∉ U := fun h => hb (Subtype.ext (hs ⟨b.property,h⟩ hx))
      simp [Measure.dirac_apply' _ (hS.inter hU),hout]
  · left
    ext S hS
    rw [Measure.restrict_apply hS,Measure.sum_apply _ (hS.inter hU)]
    have hzero (a : A) : Measure.dirac a.val (S ∩ U) = 0 := by
      have hout : a.val ∉ U := fun h => hn ⟨a.val,a.property,h⟩
      simp [Measure.dirac_apply' _ (hS.inter hU),hout]
    simp [hzero]

private theorem locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (N : Ω → Measure E)
    (t : E → NNReal) (ht : Measurable t)
    (hA : ∀ᵐ w ∂P, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (W : ℕ → Set E) (hmW : ∀ k, MeasurableSet (W k)) (hfW : ∀ k, ∀ᵐ w ∂P, N w (W k) ≠ ⊤) :
    let C (k n i : ℕ) := W k ∩ {a | ⌊((n:ℝ)+1)*(t a:ℝ)⌋₊ = i}
    ∀ᵐ w ∂P, (N w) (t ⁻¹' {0}) = 0 ∧ (∀ k, N w (W k) ≠ ⊤) ∧
      ∀ k, ∃ n, ∀ i, (N w).restrict (C k n i) = 0 ∨ ∃ a, (N w).restrict (C k n i) = Measure.dirac a := by
  classical
  dsimp only
  let cell (n : ℕ) (s : NNReal) := ⌊((n:ℝ)+1)*(s:ℝ)⌋₊
  let C (k n i : ℕ) := W k ∩ {a | cell n (t a) = i}
  have hC (k n i : ℕ) : MeasurableSet (C k n i) :=
    (hmW k).inter (measurableSet_eq_fun ((measurable_const.mul (measurable_subtype_coe.comp ht)).nat_floor) measurable_const)
  have hdiam (n : ℕ) (x y : NNReal) (h : cell n x = cell n y) :
      dist x y ≤ 1/((n:ℝ)+1) := by
    let r := (n:ℝ)+1
    have hr : 0 < r := by dsimp [r]; positivity
    have hx0 := Nat.floor_le (mul_nonneg hr.le x.coe_nonneg)
    have hy0 := Nat.floor_le (mul_nonneg hr.le y.coe_nonneg)
    have hx1 := Nat.lt_floor_add_one (r*(x:ℝ))
    have hy1 := Nat.lt_floor_add_one (r*(y:ℝ))
    change ⌊r*(x:ℝ)⌋₊ = ⌊r*(y:ℝ)⌋₊ at h
    rw [h] at hx0 hx1
    change |(x:ℝ)-(y:ℝ)| ≤ 1/r
    rw [abs_le]
    constructor
    · rw [neg_le,neg_sub,le_div_iff₀ hr]
      nlinarith
    · rw [le_div_iff₀ hr]
      nlinarith
  have hlocal : ∀ᵐ w ∂P, ∀ k, ∀ A : Set E, N w = Measure.sum (fun a : A => Measure.dirac a.val) → (A ∩ W k).Finite :=
    ae_all_iff.mpr fun k => by
      filter_upwards [hfW k] with w hw A hrep
      by_contra hinf
      have he := atomicMeasureMeasurableCountEncardV10 A (W k) (hmW k)
      rw [← hrep,Set.encard_eq_top hinf,ENat.toENNReal_top] at he
      exact hw he
  have hmass : ∀ᵐ w ∂P, ∀ k, N w (W k) ≠ ⊤ := ae_all_iff.mpr hfW
  filter_upwards [hA,hlocal,hmass] with w hw hl hmassw
  obtain ⟨A,_,hpos,hsimple,hrep⟩ := hw
  have hzero : N w (t ⁻¹' {0}) = 0 := by
    rw [hrep,Measure.sum_apply _ (ht (measurableSet_singleton 0))]
    have hz (a : A) : Measure.dirac a.val (t ⁻¹' {0}) = 0 := by
      rw [Measure.dirac_apply' _ (ht (measurableSet_singleton 0))]
      simp [(hpos a a.prop).ne']
    simp [hz]
  refine ⟨hzero,hmassw,?_⟩
  intro k
  let F := hl k A hrep
  have hi : Set.InjOn t (F.toFinset : Set E) := by
    rw [F.coe_toFinset]
    exact fun _ hx _ hy => hsimple _ hx.1 _ hy.1
  have sep := simplePointSetEventuallySeparatedByMeshV9 F.toFinset t hi cell
    (fun n : ℕ => 1/((n:ℝ)+1)) tendsto_one_div_add_atTop_nhds_zero_nat hdiam
  obtain ⟨n,hn⟩ := sep.exists
  rw [F.coe_toFinset] at hn
  refine ⟨n,fun i => ?_⟩
  have hsub : (A ∩ C k n i).Subsingleton := by
    rintro x ⟨hx,hW,hc⟩ y ⟨hy,hW',hc'⟩
    exact hn ⟨hx,hW⟩ ⟨hy,hW'⟩ (hc.trans hc'.symm)
  rcases subsingletonAtomCellRestrictionV10 A (C k n i) (hC k n i) hsub with hz | ⟨a,_,ha⟩
  · exact Or.inl (hrep ▸ hz)
  · exact Or.inr ⟨a,hrep ▸ ha⟩

theorem solution
    {Ω Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (P : Measure Ω) (Q : Measure Z)
    (N : Ω → Measure E) (F : Z → Measure E) (hNmeas : Measurable N) (hF : Measurable F)
    (W : ℕ → Set E) (hmW : ∀ k, MeasurableSet (W k)) (hmono : Monotone W) (hcover : ⋃ k, W k = univ)
    (hfW : ∀ k, ∀ᵐ w ∂P, N w (W k) ≠ ⊤)
    (t : E → NNReal) (ht : Measurable t)
    (hA : ∀ᵐ w ∂P, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (hlaw : Measure.map F Q = Measure.map N P) :
    ∀ᵐ z ∂Q, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ F z = Measure.sum (fun a : A => Measure.dirac a.val) := by
  classical
  letI : MeasurableSingletonClass E := MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let C (k n i : ℕ) := W k ∩ {a | ⌊((n:ℝ)+1)*(t a:ℝ)⌋₊ = i}
  have hm (k n i : ℕ) : MeasurableSet (C k n i) :=
    (hmW k).inter (measurableSet_eq_fun
      ((measurable_const.mul (measurable_subtype_coe.comp ht)).nat_floor) measurable_const)
  let G (μ : Measure E) := μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
    μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a
  have hG : MeasurableSet {μ | G μ} := measurableSimplePointSlabCertificateV10 t ht C hm
  have hPgood : ∀ᵐ w ∂P, G (N w) := by
    filter_upwards [locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10 P N t ht hA W hmW hfW] with w hw
    exact ⟨hw.1,hw.2.2⟩
  have hQgood : ∀ᵐ z ∂Q, G (F z) := by
    rw [← ae_map_iff hF.aemeasurable hG,hlaw,ae_map_iff hNmeas.aemeasurable hG]
    exact hPgood
  have hp (k n : ℕ) : ⋃ i, C k n i = W k := by
    ext a
    simp [C]
  have hd (k n : ℕ) : Pairwise (fun i j => Disjoint (C k n i) (C k n j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun a hi hj => hij (hi.2.symm.trans hj.2))
  have hl (k n i : ℕ) (a : E) (ha : a ∈ C k n i) (b : E) (hb : b ∈ W k) (he : t a = t b) :
      b ∈ C k n i := ⟨hb, by simpa only [Set.mem_setOf_eq, ← he] using ha.2⟩
  filter_upwards [hQgood] with z hz
  exact simplePointGeometryFromMeasurableSlabCertificateV10 t W hmW
    hmono hcover C hm hp hd hl (F z) hz.1 hz.2
