-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedPathProductLevelKV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T03:04:50.374388+00:00
-- url     : https://prove2.me/submissions/3062a848-9301-4531-9c08-38cd222c03f0

import Mathlib
import Theorems.hex_4d.hex_3d.Thm_Kyprianou_Ch04_exercise49StoppedPathProductDetRectV7
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'cnt : ∀ k, (Set.range (τ' k)).Countable)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w)))
    (k : ℕ) (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A} ∩
        {w | (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w) ∈ C})
      = P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})
        * (Measure.map (fun w u => X u w) P) C := by
  -- The countable set of finite values taken by `τ' k`.
  set S : Set NNReal := {t | ∃ w, τ' k w = (t : WithTop NNReal)} with hSdef
  have hScount : S.Countable := by
    apply Set.Countable.mono _ ((hτ'cnt k).image (fun x : WithTop NNReal => x.untopA))
    intro t ht
    obtain ⟨w, hw⟩ := ht
    refine ⟨τ' k w, ⟨w, rfl⟩, ?_⟩
    show (τ' k w).untopA = t
    rw [hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  haveI : Countable S := hScount
  -- Level sets and their measurability.
  set E : S → Set Ω := fun t => {w | τ' k w = (t.1 : WithTop NNReal)} with hEdef
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    show Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro w hwi hwj
    apply hij
    apply Subtype.ext
    have : (i.1 : WithTop NNReal) = (j.1 : WithTop NNReal) := by rw [← hwi, hwj]
    exact_mod_cast this
  have hEmeas : ∀ t : S, MeasurableSet (E t) :=
    fun t => (hτ' k).measurable' (measurableSet_singleton _)
  have hEF : ∀ t : S, MeasurableSet[F t.1] (E t) :=
    fun t => (hτ' k).measurableSet_eq t.1
  have hinc : ∀ t : NNReal, Measurable (fun w u => X (t + u) w - X t w) :=
    fun t => measurable_pi_lambda _ (fun u => (hm (t + u)).sub (hm t))
  -- The untopA of `τ' k w` on a level set.
  have hut : ∀ (t : S) (w : Ω), τ' k w = (t.1 : WithTop NNReal) → (τ' k w).untopA = t.1 := by
    intro t w hw
    rw [hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  -- Decompositions over the level sets.
  have hdec1 : {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A} ∩
        {w | (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w) ∈ C}
      = ⋃ t : S, (E t ∩ {w | -X t.1 w ∈ A} ∩
          {w | (fun u => X (t.1 + u) w - X t.1 w) ∈ C}) := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨⟨hne, hIA⟩, hZC⟩
      obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : WithTop NNReal) = τ' k w :=
        WithTop.ne_top_iff_exists.mp hne
      refine ⟨⟨t, w, ht.symm⟩, ⟨ht.symm, ?_⟩, ?_⟩
      · have h1 : (τ' k w).untopA = t := hut ⟨t, w, ht.symm⟩ w ht.symm
        rwa [h1] at hIA
      · have h1 : (τ' k w).untopA = t := hut ⟨t, w, ht.symm⟩ w ht.symm
        have h2 : (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w)
            = (fun u => X (t + u) w - X t w) := funext (fun u => by rw [h1])
        rwa [h2] at hZC
    · rintro ⟨t, ⟨hEt, hIA⟩, hZC⟩
      have h1 : (τ' k w).untopA = t.1 := hut t w hEt
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hEt]; exact WithTop.coe_ne_top
      · rwa [h1]
      · have h2 : (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w)
            = (fun u => X (t.1 + u) w - X t.1 w) := funext (fun u => by rw [h1])
        rwa [h2]
  have hdec2 : {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A}
      = ⋃ t : S, (E t ∩ {w | -X t.1 w ∈ A}) := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨hne, hIA⟩
      obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : WithTop NNReal) = τ' k w :=
        WithTop.ne_top_iff_exists.mp hne
      refine ⟨⟨t, w, ht.symm⟩, ht.symm, ?_⟩
      have h1 : (τ' k w).untopA = t := hut ⟨t, w, ht.symm⟩ w ht.symm
      rwa [h1] at hIA
    · rintro ⟨t, hEt, hIA⟩
      have h1 : (τ' k w).untopA = t.1 := hut t w hEt
      refine ⟨?_, ?_⟩
      · rw [hEt]; exact WithTop.coe_ne_top
      · rwa [h1]
  have hdisj1 : Pairwise (Function.onFun Disjoint
        (fun t : S => E t ∩ {w | -X t.1 w ∈ A} ∩
          {w | (fun u => X (t.1 + u) w - X t.1 w) ∈ C})) := by
    intro i j hij
    exact Disjoint.mono (Set.inter_subset_left.trans Set.inter_subset_left)
      (Set.inter_subset_left.trans Set.inter_subset_left) (hEdisj hij)
  have hdisj2 : Pairwise (Function.onFun Disjoint
        (fun t : S => E t ∩ {w | -X t.1 w ∈ A})) := by
    intro i j hij
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hEdisj hij)
  -- Sum the deterministic rectangle identity over the level sets.
  calc P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A} ∩
          {w | (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w) ∈ C})
      = ∑' t : S, P (E t ∩ {w | -X t.1 w ∈ A} ∩
          {w | (fun u => X (t.1 + u) w - X t.1 w) ∈ C}) := by
        rw [hdec1, measure_iUnion hdisj1
          (fun t => ((hEmeas t).inter ((hm t.1).neg hA)).inter ((hinc t.1) hC))]
    _ = ∑' t : S, (P (E t ∩ {w | -X t.1 w ∈ A}) * (Measure.map (fun w u => X u w) P) C) :=
        tsum_congr (fun t => Kyprianou.Ch04.exercise49StoppedPathProductDetRectV7
          F X P hProg hDet t.1 (E t) (hEF t) A hA C hC)
    _ = (∑' t : S, P (E t ∩ {w | -X t.1 w ∈ A})) * (Measure.map (fun w u => X u w) P) C :=
        ENNReal.tsum_mul_right
    _ = P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})
          * (Measure.map (fun w u => X u w) P) C := by
        rw [← measure_iUnion hdisj2 (fun t => (hEmeas t).inter ((hm t.1).neg hA)), ← hdec2]
