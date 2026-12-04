-- Prove2me | solution 1 for simplePointGeometryFromMeasurableSlabCertificateV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:45:50.191498+00:00
-- url     : https://prove2.me/submissions/0feb6997-4ff2-4e0a-9021-cae76ae4bbeb

import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Logic.Equiv.Set
open MeasureTheory Set
open scoped NNReal ENNReal Function
set_option autoImplicit false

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

theorem solution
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
