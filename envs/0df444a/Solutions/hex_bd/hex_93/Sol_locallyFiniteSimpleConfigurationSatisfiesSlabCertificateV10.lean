-- Prove2me | solution 1 for locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:51.720918+00:00
-- url     : https://prove2.me/submissions/3cd2bef7-0714-42b7-b148-80798c521fc9

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
import Mathlib.MeasureTheory.Measure.Count
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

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

theorem solution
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
