-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.spectralApprox_of_additive_on_expander
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T02:14:49.993255+00:00
-- url     : https://prove2.me/submissions/9ac9f2d9-b631-4d89-bacc-006765084974

import Theorems.hex_82.hex_17.Thm_AdaptiveRefresh_Main_Reduction_expander_checkpoint_energy
import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false

open Matrix SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound
open scoped BigOperators RealInnerProductSpace

namespace AdaptiveRefresh.Main.Reduction

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

noncomputable def weightedEnergy (n : ℕ) (G : Graph) (x : Fin n → ℝ) : ℝ :=
  lapForm (pairWeights n G) x

def centeredOn {n : ℕ} (active : Fin n → Bool) (x : Fin n → ℝ) (a : ℝ) :
    Fin n → ℝ := fun v => if active v then x v - a else 0

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def positiveSupport (f : V → ℝ) : Finset V :=
  open Classical in Finset.univ.filter fun v => 0 < f v

private noncomputable def cutIndicator (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

private noncomputable def weightedVariation (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * |f u - f v|

private noncomputable def vertexMass (d f : V → ℝ) : ℝ :=
  ∑ u, d u * f u

private theorem abs_sub_peel {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hax : 0 < x → a ≤ x) (hay : 0 < y → a ≤ y) :
    |x - y| =
      |(if 0 < x then x - a else 0) - (if 0 < y then y - a else 0)| +
        a * |(if 0 < x then 1 else 0) - (if 0 < y then 1 else 0)| := by
  by_cases hpx : 0 < x <;> by_cases hpy : 0 < y
  · simp only [if_pos hpx, if_pos hpy, sub_self, abs_zero, mul_zero, add_zero]
    congr 1
    ring
  · have hzero : y = 0 := le_antisymm (le_of_not_gt hpy) hy
    simp [hpx, hzero, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (hax hpx))]
  · have hzero : x = 0 := le_antisymm (le_of_not_gt hpx) hx
    simp [hpy, hzero, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hay hpy))]
  · have hx0 : x = 0 := le_antisymm (le_of_not_gt hpx) hx
    have hy0 : y = 0 := le_antisymm (le_of_not_gt hpy) hy
    simp [hx0, hy0]

private theorem vertexMass_indicator (d : V → ℝ) (S : Finset V) :
    vertexMass d (cutIndicator S) = ∑ u ∈ S, d u := by
  simp only [vertexMass, cutIndicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp

/-- A finite coarea inequality. Peel off the smallest positive value and
charge its threshold cut, then repeat on the strictly smaller support. -/
theorem weightedVariation_ge_mass_of_threshold_cuts (w : V → V → ℝ) (d : V → ℝ)
    (φ : ℝ) (f : V → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hCut : ∀ S ⊆ positiveSupport f,
      φ * (∑ u ∈ S, d u) ≤ weightedVariation w (cutIndicator S)) :
    φ * vertexMass d f ≤ weightedVariation w f := by
  classical
  have step (k : ℕ) : ∀ g : V → ℝ,
      (positiveSupport g).card = k → (∀ u, 0 ≤ g u) →
      (∀ S ⊆ positiveSupport g,
        φ * (∑ u ∈ S, d u) ≤ weightedVariation w (cutIndicator S)) →
      φ * vertexMass d g ≤ weightedVariation w g := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro g hCard hg hCuts
      let S := positiveSupport g
      by_cases hS : S.Nonempty
      · have hImage : (S.image g).Nonempty := hS.image _
        let a := (S.image g).min' hImage
        obtain ⟨u, hu, hau⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image g) hImage)
        change g u = a at hau
        have ha : 0 < a := by
          rw [← hau]
          exact (Finset.mem_filter.mp hu).2
        have hmin (v : V) (hv : 0 < g v) : a ≤ g v :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        let r (v : V) := if 0 < g v then g v - a else 0
        have hr (v : V) : 0 ≤ r v := by
          unfold r
          split
          · exact sub_nonneg.mpr (hmin v ‹_›)
          · exact le_rfl
        have hsub : positiveSupport r ⊆ S := by
          intro v hv
          have hrv := (Finset.mem_filter.mp hv).2
          by_contra h
          have hgv : ¬0 < g v := fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          simp [r, hgv] at hrv
        have hStrict : positiveSupport r ⊂ S := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, fun heq => ?_⟩
          have hur : u ∈ positiveSupport r := heq.symm ▸ hu
          have hgu := (Finset.mem_filter.mp hu).2
          have hru := (Finset.mem_filter.mp hur).2
          have hZero : r u = 0 := by simp only [r, if_pos hgu, hau, sub_self]
          exact (not_lt_of_ge hZero.le) hru
        have hsmall : (positiveSupport r).card < k := hCard ▸ Finset.card_lt_card hStrict
        have hRec := ih _ hsmall r rfl hr (fun T hT => hCuts T (hT.trans hsub))
        have hMass : vertexMass d g = vertexMass d r + a * vertexMass d (cutIndicator S) := by
          simp only [vertexMass, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          have hs : v ∈ S ↔ 0 < g v := by simp [S, positiveSupport]
          by_cases hPos : 0 < g v
          · simp [r, cutIndicator, hs.mpr hPos, hPos]
            ring
          · have hz : g v = 0 := le_antisymm (le_of_not_gt hPos) (hg v)
            simp [r, cutIndicator, show v ∉ S from fun hm => hPos (hs.mp hm), hz]
        have hVariation : weightedVariation w g =
            weightedVariation w r + a * weightedVariation w (cutIndicator S) := by
          simp only [weightedVariation, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro z _
          have hs (i : V) : i ∈ S ↔ 0 < g i := by simp [S, positiveSupport]
          simp only [r, cutIndicator, hs]
          rw [abs_sub_peel (hg v) (hg z) (hmin v) (hmin z)]
          ring
        have hFirst := mul_le_mul_of_nonneg_left (hCuts S (fun _ h => h)) ha.le
        rw [hMass, hVariation, vertexMass_indicator, mul_add]
        calc
          _ ≤ weightedVariation w r + φ * (a * ∑ u ∈ S, d u) := by gcongr
          _ = weightedVariation w r + a * (φ * ∑ u ∈ S, d u) := by ring
          _ ≤ _ := add_le_add le_rfl hFirst
      · have hz : g = 0 := by
          funext v
          have hnot : ¬0 < g v := fun hp => hS ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
          exact le_antisymm (le_of_not_gt hnot) (hg v)
        simp [hz, weightedVariation, vertexMass]
  exact step _ f rfl hf hCut

private noncomputable def weightedSquaredDifferences (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * (f u - f v) ^ 2

private noncomputable def weightedDegree (w : V → V → ℝ) (u : V) : ℝ :=
  ∑ v, w u v

/-- Cheeger's lower bound on a nonnegative function whose threshold cuts
all have volume at most half the graph's volume. The cut premise uses the
directed sum, which counts each undirected crossing edge twice. -/
theorem weightedCheeger_of_threshold_cuts (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hSymm : ∀ u v, w u v = w v u)
    {φ : ℝ} (hφ : 0 ≤ φ) (f : V → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hCut : ∀ S ⊆ positiveSupport f,
      (2 * φ) * (∑ u ∈ S, weightedDegree w u) ≤ weightedVariation w (cutIndicator S)) :
    φ ^ 2 * vertexMass (weightedDegree w) (fun u => f u ^ 2) ≤
      weightedSquaredDifferences w f := by
  let d := weightedDegree w
  let M := vertexMass d (fun u => f u ^ 2)
  let E := weightedSquaredDifferences w f
  let R := weightedVariation w (fun u => f u ^ 2)
  have hM : 0 ≤ M := Finset.sum_nonneg fun u _ =>
    mul_nonneg (Finset.sum_nonneg fun v _ => hw u v) (sq_nonneg _)
  have hE : 0 ≤ E := Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hw u v) (sq_nonneg _)
  have hCapture : positiveSupport (fun u => f u ^ 2) = positiveSupport f := by
    ext u
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hnot
      have hz := le_antisymm (le_of_not_gt hnot) (hf u)
      simp [hz] at h
    · intro h
      positivity
  have hLow : 2 * φ * M ≤ R :=
    weightedVariation_ge_mass_of_threshold_cuts w d (2 * φ) _ (fun _ => sq_nonneg _)
      (fun S hS => hCut S (hCapture ▸ hS))
  let Sums := ∑ u, ∑ v, w u v * (f u + f v) ^ 2
  have hCS : R ^ 2 ≤ E * Sums := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (V × V))
      (r := fun p => w p.1 p.2 * |f p.1 ^ 2 - f p.2 ^ 2|)
      (f := fun p => w p.1 p.2 * (f p.1 - f p.2) ^ 2)
      (g := fun p => w p.1 p.2 * (f p.1 + f p.2) ^ 2)
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _))
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => by
        rw [mul_pow, sq_abs]
        apply le_of_eq
        ring)
    simpa only [Fintype.sum_prod_type, R, E, Sums, weightedVariation, weightedSquaredDifferences]
      using h
  have hMargin : Sums ≤ 4 * M := by
    have hPointwise :
        Sums ≤ ∑ u, ∑ v, w u v * (2 * (f u ^ 2 + f v ^ 2)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f u - f v)]) (hw u v)
    have hFirst : (∑ u, ∑ v, w u v * f u ^ 2) = M := by
      unfold M vertexMass d weightedDegree
      simp only [Finset.sum_mul]
    have hSecond : (∑ u, ∑ v, w u v * f v ^ 2) = M := by
      rw [Finset.sum_comm]
      simpa only [hSymm] using hFirst
    refine hPointwise.trans (le_of_eq ?_)
    simp only [show ∀ u v, w u v * (2 * (f u ^ 2 + f v ^ 2)) =
        2 * (w u v * f u ^ 2 + w u v * f v ^ 2) by intros; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib, hFirst, hSecond]
    ring
  change φ ^ 2 * M ≤ E
  rcases hM.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hE
  have hLowSq : (2 * φ * M) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hLow 2
  have hTotal := hLowSq.trans (hCS.trans (mul_le_mul_of_nonneg_left hMargin hE))
  apply le_of_mul_le_mul_right ?_ hpos
  nlinarith only [hTotal]

omit [DecidableEq V] in
private theorem exists_weighted_median (d : V → ℝ) (hd : ∀ u, 0 ≤ d u) (x : V → ℝ) :
    ∃ a : ℝ, (∑ u ∈ Finset.univ.filter (fun u => x u < a), d u) ≤ (∑ u, d u) / 2 ∧
      (∑ u ∈ Finset.univ.filter (fun u => a < x u), d u) ≤ (∑ u, d u) / 2 := by
  classical
  let half := (∑ u, d u) / 2
  let values := Finset.univ.image x
  let low (t : ℝ) := Finset.univ.filter fun u => x u ≤ t
  by_cases hEmpty : values.Nonempty
  · let heavy := values.filter fun t => half ≤ ∑ u ∈ low t, d u
    have hHeavy : heavy.Nonempty := by
      refine ⟨values.max' hEmpty, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
      have hAll : low (values.max' hEmpty) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro u _
        exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      rw [hAll]
      have hNonneg : 0 ≤ ∑ u, d u := Finset.sum_nonneg fun v _ => hd v
      dsimp [half]
      linarith
    let a := heavy.min' hHeavy
    have hA : a ∈ heavy := Finset.min'_mem heavy hHeavy
    have hRight := (Finset.mem_filter.mp hA).2
    refine ⟨a, ?_, ?_⟩
    · let below := values.filter fun t => t < a
      by_cases hBelow : below.Nonempty
      · let b := below.max' hBelow
        have hb : b ∈ below := Finset.max'_mem below hBelow
        have heq : Finset.univ.filter (fun u => x u < a) = low b := by
          ext u
          simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hu
            exact Finset.le_max' _ _ (Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, hu⟩)
          · intro hu
            exact lt_of_le_of_lt hu (Finset.mem_filter.mp hb).2
        rw [heq]
        apply le_of_lt
        apply lt_of_not_ge
        intro hMass
        have hbHeavy : b ∈ heavy :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hMass⟩
        exact (not_le_of_gt (Finset.mem_filter.mp hb).2) (Finset.min'_le heavy b hbHeavy)
      · have hNone : Finset.univ.filter (fun u => x u < a) = (∅ : Finset V) := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro u hu
          exact hBelow ⟨x u, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨u, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hu).2⟩⟩
        rw [hNone, Finset.sum_empty]
        exact div_nonneg (Finset.sum_nonneg fun v _ => hd v) (by norm_num)
    · have hSum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
        (fun u => x u ≤ a) d
      simp only [not_le] at hSum
      change (∑ u, d u) / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u => x u ≤ a), d u at hRight
      linarith
  · have hAll : Finset.univ = (∅ : Finset V) := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hEmpty ⟨x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
    exact ⟨0, by simp [hAll], by simp [hAll]⟩

/-- Weighted Poincaré inequality obtained by splitting a potential at a
weighted median. The two supports satisfy the half-volume condition. -/
theorem weightedPoincare_of_balanced_cuts (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hSymm : ∀ u v, w u v = w v u)
    {φ : ℝ} (hφ : 0 ≤ φ)
    (hCut : ∀ S : Finset V, (∑ u ∈ S, weightedDegree w u) ≤
        (∑ u, weightedDegree w u) / 2 →
      (2 * φ) * (∑ u ∈ S, weightedDegree w u) ≤ weightedVariation w (cutIndicator S))
    (x : V → ℝ) :
    ∃ a : ℝ, φ ^ 2 * vertexMass (weightedDegree w) (fun u => (x u - a) ^ 2) ≤
      weightedSquaredDifferences w x := by
  classical
  let d := weightedDegree w
  have hd (u : V) : 0 ≤ d u := Finset.sum_nonneg fun v _ => hw u v
  obtain ⟨a, hLeft, hRight⟩ := exists_weighted_median d hd x
  let f (u : V) := max (x u - a) 0
  let g (u : V) := max (a - x u) 0
  have hF : positiveSupport f = Finset.univ.filter (fun u => a < x u) := by
    ext u
    simp [positiveSupport, f]
  have hG : positiveSupport g = Finset.univ.filter (fun u => x u < a) := by
    ext u
    simp [positiveSupport, g]
  have hCoarea (v : V → ℝ)
      (hVol : (∑ u ∈ positiveSupport v, d u) ≤ (∑ u, d u) / 2)
      (hNonneg : ∀ u, 0 ≤ v u) :
      φ ^ 2 * vertexMass d (fun u => v u ^ 2) ≤ weightedSquaredDifferences w v :=
    weightedCheeger_of_threshold_cuts w hw hSymm hφ v hNonneg (fun S hS =>
      hCut S ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun u _ _ => hd u)).trans hVol))
  have hPos := hCoarea f (by rwa [hF]) (fun _ => le_max_right _ _)
  have hNeg := hCoarea g (by rwa [hG]) (fun _ => le_max_right _ _)
  have hSplit (u : V) : (x u - a) ^ 2 = f u ^ 2 + g u ^ 2 := by
    rcases le_total a (x u) with h | h
    · simp [f, g, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · simp [f, g, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have hEdge (u v : V) : (f u - f v) ^ 2 + (g u - g v) ^ 2 ≤ (x u - x v) ^ 2 := by
    rcases le_total a (x u) with hu | hu <;> rcases le_total a (x v) with hv | hv
    · simp [f, g, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
    · simp [f, g, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    · simp [f, g, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    · simp [f, g, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
        max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
      ring_nf
      exact le_rfl
  refine ⟨a, ?_⟩
  calc
    _ = φ ^ 2 * vertexMass d (fun u => f u ^ 2) + φ ^ 2 * vertexMass d (fun u => g u ^ 2) := by
      simp only [d, vertexMass, hSplit, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hPos hNeg
    _ ≤ _ := by
      simp only [weightedSquaredDifferences, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hEdge u v) (hw u v)


end

private theorem variation_indicator_eq_twice_cut {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hs : ∀ u v, w u v = w v u) (S : Finset V) :
    weightedVariation w (cutIndicator S) = 2 * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
  classical
  let row (u : V) := ∑ v, w u v * |cutIndicator S u - cutIndicator S v|
  have inside (u : V) (hu : u ∈ S) : row u = ∑ v ∈ Sᶜ, w u v := by
    change (∑ v, w u v * |cutIndicator S u - cutIndicator S v|) = _
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) (fun v _ hv => by
      have hmem : v ∈ S := by simpa using hv
      simp [cutIndicator, hu, hmem])]
    exact Finset.sum_congr rfl fun v hv => by
      have hmem : v ∉ S := by simpa using hv
      norm_num [cutIndicator, hu, hmem]
  have outside (u : V) (hu : u ∈ Sᶜ) : row u = ∑ v ∈ S, w u v := by
    change (∑ v, w u v * |cutIndicator S u - cutIndicator S v|) = _
    have hnot : u ∉ S := by simpa using hu
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [cutIndicator, hnot, hv])]
    exact Finset.sum_congr rfl fun v hv => by norm_num [cutIndicator, hnot, hv]
  have hS : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
  have hSC : Finset.univ.filter (fun u => u ∉ S) = Sᶜ := by ext u; simp
  have hSum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (fun u => u ∈ S) row
  rw [hS, hSC] at hSum
  have hIn := Finset.sum_congr (f := row) rfl inside
  have hOut := Finset.sum_congr (f := row) rfl outside
  change ∑ u, row u = _
  rw [← hSum, hIn, hOut, Finset.sum_comm (s := Sᶜ) (t := S), two_mul]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs v u

private theorem pairWeights_nonneg_of_valid {n : ℕ} {G : Graph} (hG : ValidGraph n G)
    (u v : Fin n) : 0 ≤ pairWeights n G u v := by
  unfold pairWeights
  refine List.sum_nonneg fun w hw => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  split
  · exact (hG.2 e he).2.2.2.le
  · exact le_rfl

private theorem degree_positive_of_edge {n : ℕ} {G : Graph} (hG : ValidGraph n G)
    (e : Edge) (he : e ∈ G) (hu : e.u < n) (hv : e.v < n) :
    0 < degree n G ⟨e.u, hu⟩ ∧ 0 < degree n G ⟨e.v, hv⟩ := by
  let u : Fin n := ⟨e.u, hu⟩
  let v : Fin n := ⟨e.v, hv⟩
  have hp : 0 < pairWeights n G u v := by
    apply (hG.2 e he).2.2.2.trans_le
    unfold pairWeights
    apply List.single_le_sum
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      split
      · exact (hG.2 f hf).2.2.2.le
      · exact le_rfl
    · exact List.mem_map.mpr ⟨e, he, by simp [u, v]⟩
  have huv : pairWeights n G u v ≤ degree n G u :=
    Finset.single_le_sum (fun j _ => pairWeights_nonneg_of_valid hG u j) (Finset.mem_univ v)
  have hvu : pairWeights n G v u ≤ degree n G v :=
    Finset.single_le_sum (fun j _ => pairWeights_nonneg_of_valid hG v j) (Finset.mem_univ u)
  exact ⟨hp.trans_le huv, (pairWeights_symm n G u v ▸ hp).trans_le hvu⟩

private theorem balanced_pairWeight_cuts {n : ℕ} {G : Graph} {φ : ℝ}
    (hφ : 0 ≤ φ) (hExp : Expander n φ G) (S : Finset (Fin n))
    (hVol : (∑ u ∈ S, degree n G u) ≤ (∑ u, degree n G u) / 2) :
    (2 * φ) * (∑ u ∈ S, degree n G u) ≤
      weightedVariation (pairWeights n G) (cutIndicator S) := by
  rw [variation_indicator_eq_twice_cut _ (pairWeights_symm n G)]
  by_cases hS : S.Nonempty
  · by_cases hAll : S = Finset.univ
    · subst S
      have hh : (∑ u, degree n G u) ≤ 0 := by linarith
      simpa using mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * φ by positivity) hh
    · have hSum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun u => u ∈ S) (degree n G)
      have hS₁ : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
      have hS₂ : Finset.univ.filter (fun u => u ∉ S) = Sᶜ := by ext u; simp
      rw [hS₁, hS₂] at hSum
      have hmin : (∑ u ∈ S, degree n G u) ≤ ∑ u ∈ Sᶜ, degree n G u := by linarith
      have hConductance := hExp S hS hAll
      rw [min_eq_left hmin] at hConductance
      linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- The lower bound is needed only for nonisolated vertices at the checkpoint. -/
theorem _root_.solution {n : ℕ} {G H : Graph}
    {φ ε minDegree : ℝ} (hφ : 0 ≤ φ) (hε : 0 ≤ ε) (hG : ValidGraph n G)
    (hH : ReweightedSubgraph n G H) (hExp : Expander n φ G)
    (hMin : ∀ v : Fin n, 0 < degree n G v → minDegree ≤ degree n G v)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * (φ ^ 2 / 2 * minDegree)) :
    SpectralApprox n ε G H := by
  classical
  let active (u : Fin n) := decide (0 < degree n G u)
  apply expander_checkpoint_energy hε hG hH active _ _ hError
  · intro e he
    obtain ⟨hu, hv, _, _⟩ := hG.2 e he
    obtain ⟨hdu, hdv⟩ := degree_positive_of_edge hG e he hu hv
    exact ⟨hu, hv, by simp [active, hdu], by simp [active, hdv]⟩
  · intro x
    have hCut (S : Finset (Fin n)) := balanced_pairWeight_cuts hφ hExp S
    obtain ⟨a, hGap⟩ := weightedPoincare_of_balanced_cuts
      (pairWeights n G) (pairWeights_nonneg_of_valid hG) (pairWeights_symm n G) hφ hCut x
    refine ⟨a, ?_⟩
    have hMass : minDegree * (∑ v, (centeredOn active x a v) ^ 2) ≤
        vertexMass (weightedDegree (pairWeights n G)) (fun v => (x v - a) ^ 2) := by
      simp only [vertexMass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      change minDegree * (centeredOn active x a v) ^ 2 ≤ degree n G v * (x v - a) ^ 2
      by_cases hp : 0 < degree n G v
      · simp only [centeredOn, active, decide_eq_true_eq, if_pos hp]
        exact mul_le_mul_of_nonneg_right (hMin v hp) (sq_nonneg _)
      · have hDegree : 0 ≤ degree n G v := by
          change 0 ≤ ∑ z : Fin n, pairWeights n G v z
          exact Finset.sum_nonneg fun z _ => pairWeights_nonneg_of_valid hG v z
        simp only [centeredOn, active, decide_eq_true_eq, if_neg hp, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact mul_nonneg hDegree (sq_nonneg _)
    have h := (mul_le_mul_of_nonneg_left hMass (sq_nonneg φ)).trans hGap
    unfold weightedEnergy lapForm weightedSquaredDifferences at *
    simp only [centeredOn] at h
    linarith

end AdaptiveRefresh.Main.Reduction
