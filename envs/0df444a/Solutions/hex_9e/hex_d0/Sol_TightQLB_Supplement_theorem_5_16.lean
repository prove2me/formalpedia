-- Prove2me | solution 1 for TightQLB.Supplement.theorem_5_16
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:19:01.171989+00:00
-- url     : https://prove2.me/submissions/ad603886-d5ca-4320-96fc-c844f993eee6

import Definitions.hex_f7.hex_7d.Def_TightQLB_Supplement_Dirichlet

open MeasureTheory MvPolynomial Set
open scoped MeasureTheory NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace TightQLB.Supplement

/-! ### Affine charts for the simplex measure -/

private abbrev E (ι : Type) := EuclideanSpace ℝ ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def sumCoordinates : E ι →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' c x := by simp [Finset.mul_sum]

private lemma simplex_eq (x : E ι) :
    x ∈ simplex ι ↔ (∀ k, 0 ≤ x k) ∧ sumCoordinates x = 1 := Iff.rfl

private lemma simplex_compact : IsCompact (simplex ι) := by
  have closed : IsClosed (simplex ι) := by
    rw [show simplex ι = (⋂ i : ι, {x | 0 ≤ (x : E ι) i}) ∩
        {x | sumCoordinates x = 1} by ext x; simp [simplex_eq]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq sumCoordinates.continuous_of_finiteDimensional continuous_const)
  have hc := (isCompact_Icc : IsCompact (Icc (0 : ι → ℝ) 1)).image
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))
  apply hc.of_isClosed_subset closed
  intro x hx
  refine ⟨WithLp.ofLp x, ⟨hx.1, fun i => ?_⟩, rfl⟩
  change x i ≤ 1
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

private def anchor (j : ι) : E ι := WithLp.toLp 2 (Pi.single j 1)

private lemma sum_anchor (j : ι) : sumCoordinates (anchor j) = 1 := by
  change ∑ k, Pi.single (M := fun _ : ι => ℝ) j (1 : ℝ) k = 1
  simp

private lemma dim_plane (j : ι) :
    (Module.finrank ℝ (LinearMap.ker (sumCoordinates (ι := ι))) : ℝ) =
      (Fintype.card ι : ℝ) - 1 := by
  have hn : (sumCoordinates (ι := ι)) ≠ 0 := by
    intro h
    have := sum_anchor j
    rw [h] at this
    norm_num at this
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace] at h
  exact eq_sub_of_add_eq (by exact_mod_cast h)

private def planeEmbedding (j : ι) (z : LinearMap.ker (sumCoordinates (ι := ι))) : E ι :=
  (z : E ι) + anchor j

private lemma planeEmbedding_isometry (j : ι) : Isometry (planeEmbedding j) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [planeEmbedding, dist_eq_norm, add_sub_add_right_eq_sub]

private lemma simplex_subset_plane (j : ι) : simplex ι ⊆ range (planeEmbedding j) := by
  intro x hx
  have hz : x - anchor j ∈ LinearMap.ker sumCoordinates := by
    rw [LinearMap.mem_ker, map_sub, sum_anchor, (simplex_eq x).mp hx |>.2, sub_self]
  exact ⟨⟨x - anchor j, hz⟩, sub_add_cancel _ _⟩

private lemma simplexMeasure_plane (j : ι) :
    simplexMeasure ι =
      Measure.map (planeEmbedding j)
        ((Measure.hausdorffMeasure (Module.finrank ℝ (LinearMap.ker (sumCoordinates (ι := ι))))).restrict
          (planeEmbedding j ⁻¹' simplex ι)) := by
  have hf : Isometry (planeEmbedding j) := planeEmbedding_isometry j
  rw [← Measure.restrict_map hf.continuous.measurable simplex_compact.isClosed.measurableSet,
    hf.map_hausdorffMeasure (Or.inl (by positivity)), dim_plane j,
    Measure.restrict_restrict_of_subset (simplex_subset_plane j)]
  rfl

private instance simplexMeasure_finite : IsFiniteMeasure (simplexMeasure ι) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : simplex ι = ∅ := by ext x; simp [simplex_eq, sumCoordinates]
    rw [simplexMeasure, this, Measure.restrict_empty]
    infer_instance
  | inr h =>
    let j := Classical.choice h
    rw [simplexMeasure_plane j]
    have he := (planeEmbedding_isometry j).isClosedEmbedding
    have hc : IsCompact (planeEmbedding j ⁻¹' simplex ι) := he.isCompact_preimage simplex_compact
    let : IsFiniteMeasure ((Measure.hausdorffMeasure
      (Module.finrank ℝ (LinearMap.ker (sumCoordinates (ι := ι))))).restrict
          (planeEmbedding j ⁻¹' simplex ι)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hc.measure_lt_top⟩
    infer_instance

private abbrev Rest (i j : ι) := {k : ι // k ≠ i ∧ k ≠ j}

private def dropTwo (i j : ι) : LinearMap.ker (sumCoordinates (ι := ι)) →ₗ[ℝ]
    ℝ × (Rest i j → ℝ) where
  toFun z := ((z : E ι) i, fun k => (z : E ι) k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dropTwo_bijective (i j : ι) (hij : i ≠ j) : Function.Bijective (dropTwo i j) := by
  constructor
  · apply (dropTwo i j).ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    change ((z : E ι) i, fun k : Rest i j => (z : E ι) k) = (0, 0) at hz
    have hi : (z : E ι) i = 0 := congrArg Prod.fst hz
    have hrest (k : Rest i j) : (z : E ι) k = 0 := congrFun (congrArg Prod.snd hz) k
    have hothers (k : ι) (hk : k ≠ j) : (z : E ι) k = 0 := by
      rcases eq_or_ne k i with rfl | hn
      · exact hi
      · exact hrest ⟨k, hn, hk⟩
    have hsum : ∑ k, (z : E ι) k = 0 := z.property
    rw [Fintype.sum_eq_add_sum_compl j] at hsum
    have sumZero : ∑ k ∈ ({j}ᶜ : Finset ι), (z : E ι) k = 0 :=
      Finset.sum_eq_zero fun k hk => hothers k (by simpa using hk)
    rw [sumZero, add_zero] at hsum
    apply Subtype.ext
    ext k
    rcases eq_or_ne k j with rfl | hn
    · exact hsum
    · exact hothers k hn
  · rintro ⟨t, y⟩
    let x : E ι := WithLp.toLp 2 (fun k => if hi : k = i then t else
      if hj : k = j then 0 else y ⟨k, hi, hj⟩)
    let z : E ι := x - sumCoordinates x • anchor j
    have hz : z ∈ LinearMap.ker sumCoordinates := by
      simp [z, sum_anchor]
    refine ⟨⟨z, hz⟩, Prod.ext ?_ ?_⟩
    · change (x i - sumCoordinates x * Pi.single (M := fun _ : ι => ℝ) j (1 : ℝ) i) = t
      simp [x, Pi.single_eq_of_ne hij]
    · funext k
      change x k - sumCoordinates x * Pi.single (M := fun _ : ι => ℝ) j (1 : ℝ) k = y k
      simp [x, k.property.1, k.property.2, Pi.single_eq_of_ne]

private noncomputable def chartEquiv (i j : ι) (hij : i ≠ j) :
    LinearMap.ker (sumCoordinates (ι := ι)) ≃L[ℝ] ℝ × (Rest i j → ℝ) :=
  (LinearEquiv.ofBijective (dropTwo i j) (dropTwo_bijective i j hij)).toContinuousLinearEquiv

private noncomputable def fromChart (i j : ι) (hij : i ≠ j)
    (p : ℝ × (Rest i j → ℝ)) : E ι := planeEmbedding j ((chartEquiv i j hij).symm p)

private lemma fromChart_continuous (i j : ι) (hij : i ≠ j) : Continuous (fromChart i j hij) :=
  (planeEmbedding_isometry j).continuous.comp (chartEquiv i j hij).symm.continuous

private lemma fromChart_sum (i j : ι) (hij : i ≠ j) (p : ℝ × (Rest i j → ℝ)) :
    sumCoordinates (fromChart i j hij p) = 1 := by
  rw [fromChart, planeEmbedding, map_add, LinearMap.mem_ker.mp (Subtype.property _), sum_anchor,
    zero_add]

private lemma fromChart_coords (i j : ι) (hij : i ≠ j) (p : ℝ × (Rest i j → ℝ)) :
    fromChart i j hij p i = p.1 ∧
      ∀ k : Rest i j, fromChart i j hij p k = p.2 k := by
  have e := (chartEquiv i j hij).apply_symm_apply p
  change ((_: E ι) i, fun k : Rest i j => (_ : E ι) k) = p at e
  constructor
  · simp only [fromChart, planeEmbedding]
    change _ + Pi.single (M := fun _ : ι => ℝ) j (1 : ℝ) i = _
    rw [Pi.single_eq_of_ne hij, add_zero]
    exact congrArg Prod.fst e
  · intro k
    change _ + Pi.single (M := fun _ : ι => ℝ) j (1 : ℝ) k = _
    rw [Pi.single_eq_of_ne k.property.2, add_zero]
    exact congrFun (congrArg Prod.snd e) k

private lemma sum_two_rest (i j : ι) (hij : i ≠ j) (f : ι → ℝ) :
    ∑ k, f k = f i + f j + ∑ k : Rest i j, f k := by
  rw [Fintype.sum_eq_add_sum_compl i]
  rw [← Finset.sum_erase_add _ f (show j ∈ ({i}ᶜ : Finset ι) by simpa using hij.symm)]
  rw [Finset.sum_subtype _ (p := fun k => k ≠ i ∧ k ≠ j) (by intro k; simp [and_comm])]
  ring

private lemma fromChart_last (i j : ι) (hij : i ≠ j) (t : ℝ) (y : Rest i j → ℝ) :
    fromChart i j hij (t, y) j = 1 - (∑ k, y k) - t := by
  have h := fromChart_sum i j hij (t, y)
  change ∑ k, fromChart i j hij (t, y) k = 1 at h
  rw [sum_two_rest i j hij (fun k => fromChart i j hij (t, y) k),
    (fromChart_coords i j hij (t,y)).1] at h
  simp_rw [(fromChart_coords i j hij (t,y)).2] at h
  linarith

private lemma fromChart_mem (i j : ι) (hij : i ≠ j) (t : ℝ) (y : Rest i j → ℝ) :
    fromChart i j hij (t, y) ∈ simplex ι ↔
      (∀ k, 0 ≤ y k) ∧ t ∈ Icc 0 (1 - ∑ k, y k) := by
  simp only [simplex_eq, fromChart_sum, and_true]
  have h := fromChart_coords i j hij (t, y)
  constructor
  · intro hn
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [← show fromChart i j hij (t, y) k = y k from h.2 k]
      exact hn k
    · rw [← show fromChart i j hij (t, y) i = t from h.1]
      exact hn i
    · have hj := hn j
      rw [fromChart_last] at hj
      linarith
  · rintro ⟨hy, ht, hb⟩ k
    rcases eq_or_ne k i with rfl | hi
    · simpa only [h.1] using ht
    rcases eq_or_ne k j with rfl | hj
    · rw [fromChart_last]
      linarith
    · rw [h.2 ⟨k, hi, hj⟩]
      exact hy ⟨k, hi, hj⟩

private lemma prod_two_rest (i j : ι) (hij : i ≠ j) (f : ι → ℝ) :
    ∏ k, f k = f i * f j * ∏ k : Rest i j, f k := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  rw [← Finset.prod_erase_mul _ f (show j ∈ ({i}ᶜ : Finset ι) by simpa using hij.symm)]
  rw [Finset.prod_subtype _ (p := fun k => k ≠ i ∧ k ≠ j) (by intro k; simp [and_comm])]
  ring

private lemma simplexMeasure_chart (i j : ι) (hij : i ≠ j) :
    ∃ c : ℝ≥0, 0 < c ∧
      simplexMeasure ι = c • Measure.map (fromChart i j hij)
        (volume.restrict (fromChart i j hij ⁻¹' simplex ι)) := by
  let e := chartEquiv i j hij
  let μ : Measure (LinearMap.ker (sumCoordinates (ι := ι))) := Measure.hausdorffMeasure (Module.finrank ℝ (LinearMap.ker (sumCoordinates (ι := ι))))
  let ν : Measure (ℝ × (Rest i j → ℝ)) := volume
  let : ν.IsAddHaarMeasure := by
    change (volume : Measure (ℝ × (Rest i j → ℝ))).IsAddHaarMeasure
    rw [Measure.volume_eq_prod]
    infer_instance
  let : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c := Measure.addHaarScalarFactor (μ.map e) ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : μ.map e = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have hm : μ = c • ν.map e.symm := by
    rw [← Measure.map_smul, ← he, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp [Function.comp_def]
  have hs : MeasurableSet (planeEmbedding j ⁻¹' simplex ι) :=
    (planeEmbedding_isometry j).continuous.measurable simplex_compact.isClosed.measurableSet
  refine ⟨c, hc, ?_⟩
  rw [simplexMeasure_plane j]
  change Measure.map (planeEmbedding j) (μ.restrict _) = _
  rw [hm,
    Measure.restrict_smul, Measure.restrict_map e.symm.continuous.measurable hs,
    Measure.map_smul, Measure.map_map (planeEmbedding_isometry j).continuous.measurable
      e.symm.continuous.measurable]
  rfl

private lemma continuous_dirWeight (b : ι → ℝ) (hb : ∀ k, 1 ≤ b k) : Continuous (dirWeight b) := by
  unfold dirWeight
  exact continuous_finsetProd _ fun k _ =>
    (Real.continuous_rpow_const (sub_nonneg.mpr (hb k))).comp (by fun_prop)

private lemma simplex_ae : ∀ᵐ p ∂simplexMeasure ι, p ∈ simplex ι :=
  ae_restrict_mem simplex_compact.isClosed.measurableSet

private lemma integrable_simplex {V : Type} [NormedAddCommGroup V] {f : E ι → V}
    (hf : Continuous f) : Integrable f (simplexMeasure ι) := by
  obtain ⟨C, hC⟩ := simplex_compact.exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound (p := 1) hf.aestronglyMeasurable C (simplex_ae.mono hC)).integrable le_rfl

/-! ### First moment of the unnormalized Dirichlet weight -/

private lemma interval_pair (u v B : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (∫ t in Icc 0 B, u * (t ^ (u - 1) * (B - t) ^ v) -
      v * (t ^ u * (B - t) ^ (v - 1))) = 0 := by
  by_cases hB : 0 ≤ B
  · let F : ℝ → ℝ := fun t => t ^ u * (B - t) ^ v
    let D : ℝ → ℝ := fun t => u * (t ^ (u - 1) * (B - t) ^ v) -
      v * (t ^ u * (B - t) ^ (v - 1))
    have hD (t : ℝ) : HasDerivAt F (D t) t := by
      have hlin : HasDerivAt (fun x : ℝ => B - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub B
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := u) (Or.inr hu)).mul
        ((Real.hasDerivAt_rpow_const (x := B - t) (p := v) (Or.inr hv)).comp t hlin)
      convert h using 1 <;> try rfl
      all_goals (dsimp [D]; ring)
    have hFc : Continuous F := (Real.continuous_rpow_const (by linarith)).mul
      ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id))
    have hDc : Continuous D := ((continuous_const.mul
      ((Real.continuous_rpow_const (by linarith)).mul
        ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id))))).sub
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).mul
        ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id))))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
    change (∫ t in 0..B, D t) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hFc.continuousOn
      (fun t _ => hD t) (hDc.intervalIntegrable _ _)]
    simp [F, Real.zero_rpow (by linarith : u ≠ 0), Real.zero_rpow (by linarith : v ≠ 0)]
  · rw [Icc_eq_empty hB, setIntegral_empty]

private lemma moment_pair (b : ι → ℝ) (hb : ∀ k, 1 ≤ b k) (i j : ι) :
    b i * (∫ p, dirWeight b p * p j ∂simplexMeasure ι) =
      b j * (∫ p, dirWeight b p * p i ∂simplexMeasure ι) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  let f : E ι → ℝ := fun p => b i * (dirWeight b p * p j) - b j * (dirWeight b p * p i)
  have hw := continuous_dirWeight b hb
  have hf : Continuous f := by dsimp [f]; fun_prop
  suffices (∫ p, f p ∂simplexMeasure ι) = 0 by
    rw [show (∫ p, f p ∂simplexMeasure ι) =
      b i * (∫ p, dirWeight b p * p j ∂simplexMeasure ι) -
      b j * (∫ p, dirWeight b p * p i ∂simplexMeasure ι) by
        unfold f
        rw [integral_sub (integrable_simplex (by fun_prop)) (integrable_simplex (by fun_prop)),
          integral_const_mul, integral_const_mul]] at this
    exact sub_eq_zero.mp this
  obtain ⟨c, _, hm⟩ := simplexMeasure_chart i j hij
  let L := fromChart i j hij
  let S := L ⁻¹' simplex ι
  have hL : Continuous L := fromChart_continuous i j hij
  have hS : MeasurableSet S := hL.measurable simplex_compact.isClosed.measurableSet
  have hcompact : IsCompact S :=
    ((planeEmbedding_isometry j).isClosedEmbedding.comp
      (chartEquiv i j hij).symm.toHomeomorph.isClosedEmbedding).isCompact_preimage simplex_compact
  have hcomp : Integrable (f ∘ L) (volume.restrict S) :=
    (hf.comp hL).continuousOn.integrableOn_compact hcompact
  rw [hm, integral_smul_nnreal_measure, integral_map hL.measurable.aemeasurable hf.aestronglyMeasurable]
  change c • (∫ p in S, (f ∘ L) p) = 0
  have hfi := (integrable_indicator_iff hS).mpr hcomp
  rw [Measure.volume_eq_prod] at hfi
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod_symm _ hfi]
  suffices (∀ y : Rest i j → ℝ, (∫ t : ℝ, S.indicator (f ∘ L) (t, y)) = 0) by simp [this]
  intro y
  by_cases hy : ∀ k, 0 ≤ y k
  · let B := 1 - ∑ k, y k
    let C := ∏ k : Rest i j, (y k) ^ (b k - 1)
    have hslice (t : ℝ) : (t, y) ∈ S ↔ t ∈ Icc 0 B :=
      (fromChart_mem i j hij t y).trans (and_iff_right hy)
    let D : ℝ → ℝ := fun t => b i * (t ^ (b i - 1) * (B - t) ^ b j) -
      b j * (t ^ b i * (B - t) ^ (b j - 1))
    have heq : (fun t : ℝ => S.indicator (f ∘ L) (t, y)) = (Icc 0 B).indicator (fun t => C * D t) := by
      funext t
      by_cases ht : t ∈ Icc 0 B
      · rw [indicator_of_mem ((hslice t).mpr ht), indicator_of_mem ht]
        have hcoord := fromChart_coords i j hij (t, y)
        have hj := fromChart_last i j hij t y
        have hh : dirWeight b (L (t, y)) = t ^ (b i - 1) * (B - t) ^ (b j - 1) * C := by
          rw [dirWeight, prod_two_rest i j hij]
          change _ ^ _ * _ ^ _ * _ = _
          simp only [L, hcoord.1, hcoord.2, hj, B, C]
        change b i * (dirWeight b (L (t, y)) * L (t, y) j) -
          b j * (dirWeight b (L (t, y)) * L (t, y) i) = C * D t
        rw [hh, show L (t, y) i = t from hcoord.1, show L (t, y) j = B-t from hj]
        have hpow (x s : ℝ) (hx : 0 ≤ x) (hs : 1 ≤ s) : x ^ s = x ^ (s - 1) * x := by
          simpa using Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hs) (zero_le_one' ℝ)
        simp only [D, hpow t (b i) ht.1 (hb i), hpow (B-t) (b j) (sub_nonneg.mpr ht.2) (hb j)]
        ring
      · rw [indicator_of_notMem (mt (hslice t).mp ht), indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_const_mul, interval_pair _ _ _ (hb i) (hb j), mul_zero]
  · have heq (t : ℝ) : S.indicator (f ∘ L) (t, y) = 0 :=
      indicator_of_notMem (fun h => hy ((fromChart_mem i j hij t y).mp h).1) _
    simp [heq]

private lemma moment_step (b : ι → ℝ) (hb : ∀ k, 1 ≤ b k) (i : ι) :
    absA b * (∫ p, dirWeight b p * p i ∂simplexMeasure ι) =
      b i * (∫ p, dirWeight b p ∂simplexMeasure ι) := by
  have hw := continuous_dirWeight b hb
  unfold absA
  rw [Finset.sum_mul]
  simp_rw [fun j => moment_pair b hb j i, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => integrable_simplex (by fun_prop))]
  apply integral_congr_ae
  filter_upwards [simplex_ae (ι := ι)] with p hp
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, mul_one]

private lemma absA_pos (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι) : 0 < absA a := by
  unfold absA
  exact Finset.sum_pos' (fun k _ => by linarith [ha k]) ⟨i, Finset.mem_univ i, by linarith [ha i]⟩

private lemma addE_ge (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i k : ι) : 1 ≤ addE a i k := by
  by_cases h : k = i
  · subst k
    simpa [addE] using (show 1 ≤ a i + 1 by linarith [ha i])
  · simpa [addE, Pi.single_eq_of_ne h] using ha k

private lemma peval_cont (g : MvPolynomial ι ℂ) : Continuous (peval g) :=
  g.continuous_eval.comp (continuous_pi fun _ => by fun_prop)

private lemma peval_monomial_full (n : ι →₀ ℕ) (z : ℂ) (p : E ι) :
    peval (monomial n z) p = z * ((∏ k, (p k) ^ n k : ℝ) : ℂ) := by
  simp only [peval, eval_monomial, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private noncomputable def mass (a : ι → ℝ) : ℝ := ∫ p, dirWeight a p ∂simplexMeasure ι

private noncomputable def rawPair (a : ι → ℝ) (v g : MvPolynomial ι ℂ) : ℂ :=
  ∫ p, (dirWeight a p : ℂ) * (star (peval v p) * peval g p) ∂simplexMeasure ι

private lemma dirInner_eq (a : ι → ℝ) (v g : MvPolynomial ι ℂ) :
    dirInner a v g = rawPair a v g / (mass a : ℂ) := rfl

private lemma dirWeight_nonneg (a : ι → ℝ) {p : E ι} (hp : p ∈ simplex ι) : 0 ≤ dirWeight a p :=
  Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hp.1 k) _

private lemma mass_nonneg (a : ι → ℝ) : 0 ≤ mass a :=
  integral_nonneg_of_ae (simplex_ae.mono fun _ hp => dirWeight_nonneg a hp)

private lemma dirWeight_addE (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι) {p : E ι}
    (hp : p ∈ simplex ι) : dirWeight (addE a i) p = dirWeight a p * p i := by
  unfold dirWeight
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
  have h : ∏ k ∈ ({i}ᶜ : Finset ι), p k ^ (addE a i k - 1) =
      ∏ k ∈ ({i}ᶜ : Finset ι), p k ^ (a k - 1) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [addE, Pi.single_eq_of_ne (show k ≠ i by simpa using hk)]
  rw [h, show addE a i i - 1 = (a i - 1) + 1 by simp [addE],
    Real.rpow_add_of_nonneg (hp.1 i) (sub_nonneg.mpr (ha i)) zero_le_one, Real.rpow_one]
  ring

private lemma mass_addE (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι) :
    absA a * mass (addE a i) = a i * mass a := by
  unfold mass
  rw [show (∫ p, dirWeight (addE a i) p ∂simplexMeasure ι) =
    ∫ p, dirWeight a p * p i ∂simplexMeasure ι from
      integral_congr_ae (simplex_ae.mono fun p hp => dirWeight_addE a ha i hp)]
  exact moment_step a ha i

private lemma rawPair_addE (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι)
    (v g : MvPolynomial ι ℂ) : rawPair (addE a i) v g = rawPair a (X i * v) g := by
  unfold rawPair
  apply integral_congr_ae
  filter_upwards [simplex_ae (ι := ι)] with p hp
  simp [dirWeight_addE a ha i hp, peval, mul_assoc]

private lemma posterior (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι)
    (v g : MvPolynomial ι ℂ) :
    ((a i / absA a : ℝ) : ℂ) * dirInner (addE a i) v g = dirInner a (X i * v) g := by
  rw [dirInner_eq, dirInner_eq, rawPair_addE a ha]
  have hA := absA_pos a ha i
  have hi : 0 < a i := by linarith [ha i]
  have hs : mass (addE a i) = (a i / absA a) * mass a := by
    apply (mul_left_cancel₀ hA.ne')
    rw [mass_addE a ha]
    field_simp
  rw [hs, Complex.ofReal_mul]
  by_cases hm : mass a = 0
  · simp [hm]
  · have hc : ((a i / absA a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hi hA).ne'
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hc]

private lemma rawPair_sum_left (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) {κ : Type}
    (s : Finset κ) (v : κ → MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ) :
    rawPair a (∑ k ∈ s, v k) g = ∑ k ∈ s, rawPair a (v k) g := by
  have hw := (Complex.continuous_ofReal.comp (continuous_dirWeight a ha))
  unfold rawPair
  have hi (k : κ) : Integrable (fun p => (dirWeight a p : ℂ) *
      (star (peval (v k) p) * peval g p)) (simplexMeasure ι) :=
    integrable_simplex (hw.mul ((continuous_star.comp (peval_cont (v k))).mul (peval_cont g)))
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  congr 1
  funext p
  simp [peval, map_sum, Finset.sum_mul, Finset.mul_sum]

private lemma rawPair_sum_right (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) {κ : Type}
    (s : Finset κ) (v : MvPolynomial ι ℂ) (g : κ → MvPolynomial ι ℂ) :
    rawPair a v (∑ k ∈ s, g k) = ∑ k ∈ s, rawPair a v (g k) := by
  have hw := (Complex.continuous_ofReal.comp (continuous_dirWeight a ha))
  unfold rawPair
  have hi (k : κ) : Integrable (fun p => (dirWeight a p : ℂ) *
      (star (peval v p) * peval (g k) p)) (simplexMeasure ι) :=
    integrable_simplex (hw.mul ((continuous_star.comp (peval_cont v)).mul (peval_cont (g k))))
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  congr 1
  funext p
  simp [peval, map_sum, Finset.mul_sum]

private lemma rawPair_C_left (a : ι → ℝ) (c : ℂ) (v g : MvPolynomial ι ℂ) :
    rawPair a (C c * v) g = star c * rawPair a v g := by
  unfold rawPair
  rw [← integral_const_mul]
  congr 1
  funext p
  simp only [peval, map_mul, eval_C, star_mul]
  ring

private lemma rawPair_C_right (a : ι → ℝ) (c : ℂ) (v g : MvPolynomial ι ℂ) :
    rawPair a v (C c * g) = c * rawPair a v g := by
  unfold rawPair
  rw [← integral_const_mul]
  congr 1
  funext p
  simp only [peval, map_mul, eval_C]
  ring

/-! ### Moment recurrence for homogeneous polynomial pairings -/

private lemma rawPair_mono (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (n m : ι →₀ ℕ) (c d : ℂ) :
    rawPair a (monomial n c) (monomial m d) =
      (star c * d) * (mass (fun k => a k + n k + m k) : ℂ) := by
  unfold rawPair mass
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [simplex_ae (ι := ι)] with p hp
  rw [peval_monomial_full, peval_monomial_full, star_mul, Complex.star_def, Complex.conj_ofReal]
  have h : dirWeight (fun k => a k + n k + m k) p =
      dirWeight a p * (∏ k, p k ^ n k) * (∏ k, p k ^ m k) := by
    unfold dirWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [show a k + (n k : ℝ) + (m k : ℝ) - 1 = a k - 1 + n k + m k by ring,
      Real.rpow_add_of_nonneg (hp.1 k) (by linarith [ha k]) (Nat.cast_nonneg _),
      Real.rpow_add_of_nonneg (hp.1 k) (sub_nonneg.mpr (ha k)) (Nat.cast_nonneg _),
      Real.rpow_natCast, Real.rpow_natCast]
  rw [h, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private lemma absA_shift (a : ι → ℝ) (n m : ι →₀ ℕ) :
    absA (fun k => a k + n k + m k) = absA a + n.degree + m.degree := by
  simp [absA, Finset.sum_add_distrib, Finsupp.degree_eq_sum]

private lemma rawPair_mono_step (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι)
    (n m : ι →₀ ℕ) (c d : ℂ) :
    ((absA a + n.degree + m.degree : ℝ) : ℂ) *
        rawPair a (X i * monomial n c) (monomial m d) =
      ((a i + n i + m i : ℝ) : ℂ) * rawPair a (monomial n c) (monomial m d) := by
  let b : ι → ℝ := fun k => a k + n k + m k
  have hb : ∀ k, 1 ≤ b k := fun k => by dsimp [b]; linarith [ha k, Nat.cast_nonneg (α := ℝ) (n k), Nat.cast_nonneg (α := ℝ) (m k)]
  have h := congrArg (fun t : ℝ => (t : ℂ)) (mass_addE b hb i)
  push_cast at h
  have hs : (fun k => a k + (↑((Finsupp.single i (1 : ℕ) + n : ι →₀ ℕ) k) : ℝ) + (m k : ℝ)) = addE b i := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [addE, b]
      ring
    · simp [addE, b, hk, Finsupp.single_eq_of_ne, Pi.single_eq_of_ne]
  rw [X, monomial_mul, one_mul, rawPair_mono a ha, rawPair_mono a ha, hs]
  rw [← absA_shift]
  change (absA b : ℂ) * ((star c * d) * (mass (addE b i) : ℂ)) =
    (b i : ℂ) * ((star c * d) * (mass b : ℂ))
  calc
    _ = (star c * d) * ((absA b : ℂ) * (mass (addE b i) : ℂ)) := by ring
    _ = _ := by rw [h]; ring

private lemma rawPair_mono_ibp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι)
    (n m : ι →₀ ℕ) (c d : ℂ) :
    ((absA a + n.degree + m.degree : ℝ) : ℂ) *
        rawPair a (X i * monomial n c) (monomial m d) =
      (a i : ℂ) * rawPair a (monomial n c) (monomial m d) +
        rawPair a (X i * pderiv i (monomial n c)) (monomial m d) +
        rawPair a (X i * monomial n c) (pderiv i (monomial m d)) := by
  rw [rawPair_mono_step a ha]
  rw [show rawPair a (X i * monomial n c) (pderiv i (monomial m d)) =
      rawPair a (monomial n c) (X i * pderiv i (monomial m d)) by
    unfold rawPair
    apply integral_congr_ae
    filter_upwards [simplex_ae (ι := ι)] with p hp
    simp [peval, mul_assoc, mul_left_comm]]
  simp only [X_mul_pderiv_monomial]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
    ← C_mul', ← C_mul', rawPair_C_left, rawPair_C_right]
  push_cast
  rw [star_natCast]
  ring

private lemma exists_homogeneous (g : MvPolynomial ι ℂ) (r : ℕ) (hg : g.totalDegree ≤ r) :
    ∃ G : MvPolynomial ι ℂ, G.IsHomogeneous r ∧ ∀ p ∈ simplex ι, peval G p = peval g p := by
  let S : MvPolynomial ι ℂ := ∑ i : ι, X i
  have hS : S.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℂ i)
  let G := ∑ n ∈ g.support, S ^ (r - n.degree) * monomial n (coeff n g)
  refine ⟨G, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro n hn
    have hd : n.degree ≤ r := (le_totalDegree hn).trans hg
    simpa only [one_mul, Nat.sub_add_cancel hd] using
      (hS.pow (r - n.degree)).mul (isHomogeneous_monomial (d := n) (coeff n g) rfl)
  · intro p hp
    have he : peval S p = 1 := by
      simp only [S, peval, map_sum, eval_X, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]
    calc
      peval G p = ∑ n ∈ g.support, peval (monomial n (coeff n g)) p := by
        change eval (fun i => (p i : ℂ)) G = _
        simp only [G, map_sum, map_mul, map_pow]
        apply Finset.sum_congr rfl
        intro n _
        change peval S p ^ _ * _ = _
        rw [he, one_pow, one_mul]
        rfl
      _ = peval g p := by
        simpa only [peval, map_sum] using congrArg (fun h => peval h p) g.as_sum.symm

private lemma rawPair_congr (a : ι → ℝ) {v v' g g' : MvPolynomial ι ℂ}
    (hv : ∀ p ∈ simplex ι, peval v p = peval v' p)
    (hg : ∀ p ∈ simplex ι, peval g p = peval g' p) : rawPair a v g = rawPair a v' g' := by
  unfold rawPair
  apply integral_congr_ae
  filter_upwards [simplex_ae (ι := ι)] with p hp
  rw [hv p hp, hg p hp]

private lemma rawPair_hom_ibp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (i : ι)
    {n m : ℕ} {v g : MvPolynomial ι ℂ} (hv : v.IsHomogeneous n) (hg : g.IsHomogeneous m) :
    ((absA a + n + m : ℝ) : ℂ) * rawPair a (X i * v) g =
      (a i : ℂ) * rawPair a v g + rawPair a (X i * pderiv i v) g +
        rawPair a (X i * v) (pderiv i g) := by
  have hvn (s : ι →₀ ℕ) (hs : s ∈ v.support) : s.degree = n := by simpa [Finsupp.degree_apply] using (hv.degree_eq_sum_deg_support hs).symm
  have hgm (s : ι →₀ ℕ) (hs : s ∈ g.support) : s.degree = m := by simpa [Finsupp.degree_apply] using (hg.degree_eq_sum_deg_support hs).symm
  let V := ∑ s ∈ v.support, monomial s (coeff s v)
  let G := ∑ t ∈ g.support, monomial t (coeff t g)
  rw [show v = V from v.as_sum, show g = G from g.as_sum]
  simp only [V, G, map_sum, Finset.mul_sum, rawPair_sum_left a ha, rawPair_sum_right a ha]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  rw [← hvn s hs, ← hgm t ht]
  exact rawPair_mono_ibp a ha i s t (coeff s v) (coeff t g)

private lemma homogeneous_pderiv {g : MvPolynomial ι ℂ} {r : ℕ}
    (hg : g.IsHomogeneous r) (i : ι) : (pderiv i g).IsHomogeneous (r - 1) := by
  let G := ∑ s ∈ g.support, monomial s (coeff s g)
  rw [show g = G from g.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  rw [pderiv_monomial]
  by_cases hz : s i = 0
  · simpa [hz] using (isHomogeneous_zero (σ := ι) (R := ℂ) (r - 1))
  · apply isHomogeneous_monomial
    have he := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hz)
    rw [map_add, Finsupp.degree_single, show s.degree = r by simpa [Finsupp.degree_apply] using (hg.degree_eq_sum_deg_support hs).symm] at he
    omega

private lemma euler_homogeneous {g : MvPolynomial ι ℂ} {r : ℕ}
    (hg : g.IsHomogeneous r) : ∑ i, X i * pderiv i g = r • g := by
  let G := ∑ s ∈ g.support, monomial s (coeff s g)
  rw [show g = G from g.as_sum]
  simp only [G, map_sum, Finset.mul_sum, X_mul_pderiv_monomial, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_smul, ← Finsupp.degree_eq_sum, show s.degree = r by simpa [Finsupp.degree_apply] using (hg.degree_eq_sum_deg_support hs).symm]

private lemma rawPair_C_left_real (a : ι → ℝ) (c : ℝ) (v g : MvPolynomial ι ℂ) :
    rawPair a (C (c : ℂ) * v) g = (c : ℂ) * rawPair a v g := by
  simp [rawPair_C_left]

private lemma rawPair_sub_right (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (v g h : MvPolynomial ι ℂ) :
    rawPair a v (g - h) = rawPair a v g - rawPair a v h := by
  have hw := Complex.continuous_ofReal.comp (continuous_dirWeight a ha)
  have hi (q : MvPolynomial ι ℂ) : Integrable (fun p => (dirWeight a p : ℂ) *
      (star (peval v p) * peval q p)) (simplexMeasure ι) :=
    integrable_simplex (hw.mul ((continuous_star.comp (peval_cont v)).mul (peval_cont q)))
  unfold rawPair
  rw [← integral_sub (hi g) (hi h)]
  congr 1
  funext p
  simp [peval, mul_sub]

private lemma normalized_projection {a : ι → ℝ} (ha : ∀ k, 1 ≤ a k)
    {r : ℕ} (hr : 1 ≤ r) {G : MvPolynomial ι ℂ} (hG : G.IsHomogeneous r) (hg : InR a r G)
    (i : ι) : IsProjLe (addE a i) (r - 1) G
      (C (((absA a + 2 * r - 1 : ℝ)⁻¹ : ℝ) : ℂ) * pderiv i G) := by
  let b : ℝ := absA a + 2 * r - 1
  have hb : 0 < b := by dsimp [b]; linarith [absA_pos a ha i, (show (1 : ℝ) ≤ r by exact_mod_cast hr)]
  let P := C ((b⁻¹ : ℝ) : ℂ) * pderiv i G
  have hP : P.totalDegree ≤ r - 1 :=
    (le_trans (by simpa [P] using totalDegree_mul (C ((b⁻¹ : ℝ) : ℂ)) (pderiv i G))
      (homogeneous_pderiv hG i).totalDegree_le)
  refine ⟨hP, ?_⟩
  intro v hv
  obtain ⟨V, hV, he⟩ := exists_homogeneous v (r - 1) hv
  have hcongr : dirInner (addE a i) v (G - P) = dirInner (addE a i) V (G - P) := by
    rw [dirInner_eq, dirInner_eq, rawPair_congr _ (fun p hp => (he p hp).symm) (fun _ _ => rfl)]
  change dirInner (addE a i) v (G - P) = 0
  rw [hcongr]
  have hpn := rawPair_hom_ibp a ha i hV hG
  have hb' : (absA a + (↑(r - 1 : ℕ) : ℝ) + r) = b := by
    rw [Nat.cast_sub hr]
    dsimp [b]
    ring
  rw [hb'] at hpn
  have Vdeg : V.totalDegree + 1 ≤ r := by have := hV.totalDegree_le; omega
  have XVdeg : (X i * pderiv i V).totalDegree + 1 ≤ r := by
    by_cases h : r = 1
    · subst r
      have hzero : pderiv i V = 0 := by
        rw [← homogeneousComponent_eq_self hV]
        simp [homogeneousComponent_zero]
      simp [hzero]
    · have hx := (totalDegree_mul (X i) (pderiv i V)).trans
          (add_le_add (show (X i : MvPolynomial ι ℂ).totalDegree ≤ 1 by simp)
            (homogeneous_pderiv hV i).totalDegree_le)
      omega
  have hnorm := hg.2 V Vdeg
  have hnorm' := hg.2 (X i * pderiv i V) XVdeg
  by_cases hm : mass a = 0
  · have hh : mass (addE a i) = 0 := by
      have he := mass_addE a ha i
      rwa [hm, mul_zero, mul_eq_zero, or_iff_right (absA_pos a ha i).ne'] at he
    simp [dirInner_eq, hh]
  · have hm' : (mass a : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [dirInner_eq, div_eq_zero_iff, or_iff_left hm'] at hnorm hnorm'
    rw [hnorm, hnorm', mul_zero, zero_add, zero_add, ← rawPair_addE a ha,
      ← rawPair_addE a ha] at hpn
    rw [dirInner_eq, rawPair_sub_right _ (addE_ge a ha i), show P = _ from rfl, rawPair_C_right, ← hpn]
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ hbC, sub_self, zero_div]

/-! ### Projection norm and sum over outcomes -/

private noncomputable def weightedEval (a : ι → ℝ) (g : MvPolynomial ι ℂ) (p : E ι) : ℂ :=
  (Real.sqrt (dirWeight a p / mass a) : ℂ) * peval g p

private lemma weightedEval_memLp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (g : MvPolynomial ι ℂ) :
    MemLp (weightedEval a g) 2 (simplexMeasure ι) := by
  have hc : Continuous (weightedEval a g) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_dirWeight a ha).div_const (mass a)))).mul (peval_cont g)
  obtain ⟨C, hC⟩ := simplex_compact.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (simplex_ae.mono hC)

private noncomputable def weightedLp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (g : MvPolynomial ι ℂ) :
    MeasureTheory.Lp ℂ 2 (simplexMeasure ι) := (weightedEval_memLp a ha g).toLp _

private lemma dirInner_Lp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (v g : MvPolynomial ι ℂ) :
    dirInner a v g = inner ℂ (weightedLp a ha v) (weightedLp a ha g) := by
  rw [L2.inner_def, dirInner_eq]
  unfold rawPair
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [simplex_ae (ι := ι), (weightedEval_memLp a ha v).coeFn_toLp,
    (weightedEval_memLp a ha g).coeFn_toLp] with p hp hv hg
  change _ = inner ℂ ((weightedEval_memLp a ha v).toLp _ p) ((weightedEval_memLp a ha g).toLp _ p)
  rw [hv, hg, RCLike.inner_apply]
  change _ = weightedEval a g p * star (weightedEval a v p)
  have hs := Real.sq_sqrt (div_nonneg (dirWeight_nonneg a hp) (mass_nonneg a))
  have hsC := congrArg (fun x : ℝ => (x : ℂ)) hs
  push_cast at hsC
  simp only [weightedEval, star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = (↑(dirWeight a p) / (↑(mass a) : ℂ)) * (star (peval v p) * peval g p) := by simp only [Complex.star_def]; ring
    _ = _ := by rw [← hsC]; simp only [Complex.star_def]; ring

private lemma dirNormSq_Lp (a : ι → ℝ) (ha : ∀ k, 1 ≤ a k) (g : MvPolynomial ι ℂ) :
    dirNormSq a g = ‖weightedLp a ha g‖ ^ 2 := by
  rw [dirNormSq, dirInner_Lp a ha, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private lemma projection_norm {a : ι → ℝ} (ha : ∀ k, 1 ≤ a k) {r : ℕ}
    {g P : MvPolynomial ι ℂ} (hP : IsProjLe a r g P) : projNormLe a r g ^ 2 = dirNormSq a P := by
  let d := ‖weightedLp a ha P‖
  have hd : 0 ≤ d := norm_nonneg _
  have hD : dirNormSq a P = d ^ 2 := dirNormSq_Lp a ha P
  have hp (v : MvPolynomial ι ℂ) (hv : v.totalDegree ≤ r) : dirInner a v g = dirInner a v P := by
    have h := hP.2 v hv
    rw [dirInner_eq, rawPair_sub_right a ha, sub_div, ← dirInner_eq, ← dirInner_eq] at h
    exact sub_eq_zero.mp h
  have upper (v : {v : MvPolynomial ι ℂ // v.totalDegree ≤ r ∧ dirNormSq a v ≤ 1}) :
      ‖dirInner a v.1 g‖ ≤ d := by
    have hle : ‖weightedLp a ha v.1‖ ≤ 1 := by
      have h := v.2.2
      rw [dirNormSq_Lp a ha] at h
      nlinarith [norm_nonneg (weightedLp a ha v.1)]
    rw [hp v.1 v.2.1, dirInner_Lp a ha]
    exact (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hle hd)
  have h0 : (0 : MvPolynomial ι ℂ).totalDegree ≤ r ∧ dirNormSq a (0 : MvPolynomial ι ℂ) ≤ 1 := by
    simp [dirNormSq, dirInner, dirExp, peval]
  let : Nonempty {v : MvPolynomial ι ℂ // v.totalDegree ≤ r ∧ dirNormSq a v ≤ 1} := ⟨⟨0, h0⟩⟩
  have hbd : BddAbove (range fun v : {v : MvPolynomial ι ℂ // v.totalDegree ≤ r ∧ dirNormSq a v ≤ 1} =>
      ‖dirInner a v.1 g‖) := ⟨d, by rintro _ ⟨v, rfl⟩; exact upper v⟩
  have heq : projNormLe a r g = d := by
    apply le_antisymm (ciSup_le upper)
    by_cases hz : d = 0
    · rw [hz]
      exact (norm_nonneg _).trans (le_ciSup hbd ⟨0, h0⟩)
    · let v := C ((d⁻¹ : ℝ) : ℂ) * P
      have hdeg : v.totalDegree ≤ r :=
        (show v.totalDegree ≤ P.totalDegree by
          simpa [v] using totalDegree_mul (C ((d⁻¹ : ℝ) : ℂ)) P).trans hP.1
      have hscale : dirInner a v P = (d⁻¹ : ℝ) * dirInner a P P := by
        rw [dirInner_eq, dirInner_eq, show v = _ from rfl, rawPair_C_left_real, mul_div_assoc]
      have hself : dirInner a P P = ((d ^ 2 : ℝ) : ℂ) := by
        rw [dirInner_Lp a ha, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      have hvP : dirInner a v P = (d : ℂ) := by
        rw [hscale, hself, ← Complex.ofReal_mul]
        congr 1
        field_simp
      have hv : dirNormSq a v = 1 := by
        have hr : dirInner a v v = (d⁻¹ : ℝ) * dirInner a v P := by
          change dirInner a v (C ((d⁻¹ : ℝ) : ℂ) * P) = _
          simp only [dirInner_eq, rawPair_C_right, mul_div_assoc]
        rw [dirNormSq, hr, hvP, ← Complex.ofReal_mul]
        simp [hz]
      have hlow := le_ciSup hbd ⟨v, hdeg, hv.le⟩
      change ‖dirInner a v g‖ ≤ projNormLe a r g at hlow
      rw [hp v hdeg, hvP, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd] at hlow
      exact hlow
  rw [heq, hD]

private lemma dirNormSq_of_proj {a : ι → ℝ} (ha : ∀ k, 1 ≤ a k) {r : ℕ}
    {g P : MvPolynomial ι ℂ} (hP : IsProjLe a r g P) :
    projNormLe a r g ^ 2 = (dirInner a P g).re := by
  rw [projection_norm ha hP]
  have h := hP.2 P hP.1
  rw [dirInner_eq, rawPair_sub_right a ha, sub_div, ← dirInner_eq, ← dirInner_eq] at h
  rw [dirNormSq, sub_eq_zero.mp h]

private lemma homogeneous_result [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 1 ≤ a i)
    (r : ℕ) (hr : 1 ≤ r) (G : MvPolynomial ι ℂ) (hG : G.IsHomogeneous r) (hg : InR a r G) :
    ∑ i, a i / absA a * projNormLe (addE a i) (r - 1) G ^ 2 =
      r / (absA a + 2 * r - 1) * dirNormSq a G := by
  let b : ℝ := absA a + 2 * r - 1
  let P (i : ι) := C ((b⁻¹ : ℝ) : ℂ) * pderiv i G
  have hterm (i : ι) : a i / absA a * projNormLe (addE a i) (r - 1) G ^ 2 =
      (dirInner a (X i * P i) G).re := by
    have hp : IsProjLe (addE a i) (r - 1) G (P i) := normalized_projection ha hr hG hg i
    rw [dirNormSq_of_proj (addE_ge a ha i) hp, ← posterior a ha i]
    simp [Complex.mul_re]
  have he : ∑ i, X i * P i = C (((r : ℝ) / b : ℝ) : ℂ) * G := by
    simp only [P]
    simp_rw [show ∀ i : ι, X i * (C ((b⁻¹ : ℝ) : ℂ) * pderiv i G) =
      C ((b⁻¹ : ℝ) : ℂ) * (X i * pderiv i G) from fun i => by ring]
    rw [← Finset.mul_sum, euler_homogeneous hG, ← Nat.cast_smul_eq_nsmul ℂ,
      ← C_mul', ← mul_assoc, ← map_mul]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [← Complex.re_sum]
  simp only [dirInner_eq, ← Finset.sum_div, ← rawPair_sum_left a ha, he, rawPair_C_left_real,
    mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end TightQLB.Supplement

open TightQLB.Supplement

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∀ i, 1 ≤ a i)
    (r : ℕ) (hr : 1 ≤ r) (g : MvPolynomial ι ℂ) (hg : InR a r g) :
    ∑ i, a i / absA a * projNormLe (addE a i) (r - 1) g ^ 2 =
      r / (absA a + 2 * r - 1) * dirNormSq a g := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hs : simplex ι = ∅ := by ext p; simp [simplex]
    simp [simplexMeasure, hs, dirNormSq, dirInner, dirExp]
  | inr hn =>
    obtain ⟨G, hG, hGe⟩ := exists_homogeneous g r hg.1
    have hpair (b : ι → ℝ) (v : MvPolynomial ι ℂ) : dirInner b v G = dirInner b v g := by
      rw [dirInner_eq, dirInner_eq, rawPair_congr b (fun _ _ => rfl) hGe]
    have hN : dirNormSq a G = dirNormSq a g := by
      simp only [dirNormSq, dirInner_eq]
      rw [rawPair_congr a hGe hGe]
    have hP (b : ι → ℝ) : projNormLe b (r - 1) G = projNormLe b (r - 1) g := by
      simp only [projNormLe, hpair]
    have h := homogeneous_result a ha r hr G hG ⟨hG.totalDegree_le, fun v hv =>
      (hpair a v).trans (hg.2 v hv)⟩
    simpa only [hN, hP] using h
