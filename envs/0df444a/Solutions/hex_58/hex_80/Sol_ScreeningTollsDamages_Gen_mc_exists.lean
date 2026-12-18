-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.mc_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:08.646518+00:00
-- url     : https://prove2.me/submissions/ebe265b3-eb58-4a99-919b-f1d9d7a0707d

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism
open scoped ENNReal

namespace MCAux

def ASet (L x y : ℝ) : Set (ℝ × ℝ) := typeSquare L ∩ {q | 0 < q.1 - x ∧ q.2 - y ≤ q.1 - x}
def BSet (L x y : ℝ) : Set (ℝ × ℝ) := typeSquare L ∩ {q | 0 < q.2 - y ∧ q.1 - x < q.2 - y}

lemma aset_eq (L x y : ℝ) :
    {q | q ∈ typeSquare L ∧ (tollMech x y).good q = some Good.A} = ASet L x y := by
  ext q
  simp only [ASet, tollMech, tollChoice, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    split_ifs at h with h1 h2 <;> simp_all
  · rintro ⟨hq, h⟩
    exact ⟨hq, by rw [if_pos h]⟩

lemma bset_eq (L x y : ℝ) :
    {q | q ∈ typeSquare L ∧ (tollMech x y).good q = some Good.B} = BSet L x y := by
  ext q
  simp only [BSet, tollMech, tollChoice, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    split_ifs at h with h1 h2 <;> simp_all
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    rw [if_neg (fun h' => by linarith [h'.2, h.2]), if_pos h]

lemma sq_meas (L : ℝ) : MeasurableSet (typeSquare L) := measurableSet_Icc.prod measurableSet_Icc

lemma aset_meas (L x y : ℝ) : MeasurableSet (ASet L x y) := by
  refine (sq_meas L).inter ?_
  show MeasurableSet ({q : ℝ × ℝ | 0 < q.1 - x} ∩ {q | q.2 - y ≤ q.1 - x})
  exact (measurableSet_lt (f := fun _ => (0:ℝ)) (g := fun q : ℝ × ℝ => q.1 - x) measurable_const
    (measurable_fst.sub_const x)).inter
    (measurableSet_le (f := fun q : ℝ × ℝ => q.2 - y) (g := fun q : ℝ × ℝ => q.1 - x)
      (measurable_snd.sub_const y) (measurable_fst.sub_const x))

lemma bset_meas (L x y : ℝ) : MeasurableSet (BSet L x y) := by
  refine (sq_meas L).inter ?_
  show MeasurableSet ({q : ℝ × ℝ | 0 < q.2 - y} ∩ {q | q.1 - x < q.2 - y})
  exact (measurableSet_lt (f := fun _ => (0:ℝ)) (g := fun q : ℝ × ℝ => q.2 - y) measurable_const
    (measurable_snd.sub_const y)).inter
    (measurableSet_lt (f := fun q : ℝ × ℝ => q.1 - x) (g := fun q : ℝ × ℝ => q.2 - y)
      (measurable_fst.sub_const x) (measurable_snd.sub_const y))

lemma aset_mono (L : ℝ) {x y x' y' : ℝ} (hx : x' ≤ x) (hy : y ≤ y') : ASet L x y ⊆ ASet L x' y' := by
  rintro q ⟨hq, h1, h2⟩
  exact ⟨hq, by linarith, by linarith⟩

lemma bset_mono (L : ℝ) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y' ≤ y) : BSet L x y ⊆ BSet L x' y' := by
  rintro q ⟨hq, h1, h2⟩
  exact ⟨hq, by linarith, by linarith⟩

/-- the strip set controlling changes of the allocation sets -/
def Strip (L x y x' y' : ℝ) : Set (ℝ × ℝ) :=
  typeSquare L ∩ ({q | min x x' ≤ q.1 ∧ q.1 ≤ max x x'} ∪ {q | min y y' ≤ q.2 ∧ q.2 ≤ max y y'} ∪
    {q | min (x - y) (x' - y') ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ max (x - y) (x' - y')})

lemma aset_diff (L x y x' y' : ℝ) : ASet L x y \ ASet L x' y' ⊆ Strip L x y x' y' := by
  rintro q ⟨⟨hq, h1, h2⟩, hn⟩
  refine ⟨hq, ?_⟩
  by_cases h : 0 < q.1 - x'
  · have h3 : ¬ q.2 - y' ≤ q.1 - x' := fun h3 => hn ⟨hq, h, h3⟩
    right
    constructor <;> [linarith [min_le_left (x - y) (x' - y')]; linarith [le_max_right (x - y) (x' - y')]]
  · left; left
    constructor <;> [linarith [min_le_left x x']; linarith [le_max_right x x']]

lemma bset_diff (L x y x' y' : ℝ) : BSet L x y \ BSet L x' y' ⊆ Strip L x y x' y' := by
  rintro q ⟨⟨hq, h1, h2⟩, hn⟩
  refine ⟨hq, ?_⟩
  by_cases h : 0 < q.2 - y'
  · have h3 : ¬ q.1 - x' < q.2 - y' := fun h3 => hn ⟨hq, h, h3⟩
    right
    constructor <;> [linarith [min_le_right (x - y) (x' - y')]; linarith [le_max_left (x - y) (x' - y')]]
  · left; right
    constructor <;> [linarith [min_le_left y y']; linarith [le_max_right y y']]

lemma vol_stripA (L u v : ℝ) (hL : 0 ≤ L) (huv : u ≤ v) :
    volume (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 ∧ q.1 ≤ v}) ≤ ENNReal.ofReal ((v - u) * L) := by
  calc volume (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 ∧ q.1 ≤ v})
      ≤ volume (Set.Icc u v ×ˢ Set.Icc 0 L) := by
        apply measure_mono
        rintro q ⟨hq, h1, h2⟩
        simp only [typeSquare, Set.mem_prod, Set.mem_Icc] at hq ⊢
        exact ⟨⟨h1, h2⟩, hq.2⟩
    _ = ENNReal.ofReal ((v - u) * L) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith), sub_zero]

lemma vol_stripB (L u v : ℝ) (hL : 0 ≤ L) (huv : u ≤ v) :
    volume (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.2 ∧ q.2 ≤ v}) ≤ ENNReal.ofReal ((v - u) * L) := by
  calc volume (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.2 ∧ q.2 ≤ v})
      ≤ volume (Set.Icc 0 L ×ˢ Set.Icc u v) := by
        apply measure_mono
        rintro q ⟨hq, h1, h2⟩
        simp only [typeSquare, Set.mem_prod, Set.mem_Icc] at hq ⊢
        exact ⟨hq.1, ⟨h1, h2⟩⟩
    _ = ENNReal.ofReal ((v - u) * L) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith), sub_zero, mul_comm]

lemma vol_diag (L u v : ℝ) (hL : 0 ≤ L) (huv : u ≤ v) :
    volume (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ v}) ≤
      ENNReal.ofReal ((v - u) * L) := by
  have hm : Measurable (fun q : ℝ × ℝ => q.1 - q.2) := measurable_fst.sub measurable_snd
  have hS : MeasurableSet (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ v}) :=
    (sq_meas L).inter (show MeasurableSet ({q : ℝ × ℝ | u ≤ q.1 - q.2} ∩ {q | q.1 - q.2 ≤ v}) from
      (measurableSet_le (f := fun _ => u) measurable_const hm).inter
      (measurableSet_le (g := fun _ => v) hm measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  calc ∫⁻ a, volume (Prod.mk a ⁻¹' (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ v}))
      ≤ ∫⁻ a, (Set.Icc 0 L).indicator (fun _ => ENNReal.ofReal (v - u)) a := by
        apply lintegral_mono
        intro a
        by_cases ha : a ∈ Set.Icc 0 L
        · rw [Set.indicator_of_mem ha]
          calc volume (Prod.mk a ⁻¹' (typeSquare L ∩ {q : ℝ × ℝ | u ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ v}))
              ≤ volume (Set.Icc (a - v) (a - u)) := by
                apply measure_mono
                rintro b ⟨_, h1, h2⟩
                exact ⟨by linarith, by linarith⟩
            _ = ENNReal.ofReal (v - u) := by rw [Real.volume_Icc]; ring_nf
        · rw [Set.indicator_of_notMem ha]
          apply le_of_eq
          apply measure_mono_null _ measure_empty
          rintro b ⟨hb, _⟩
          simp only [typeSquare, Set.mem_prod] at hb
          exact absurd hb.1 ha
    _ = ENNReal.ofReal (v - u) * volume (Set.Icc (0 : ℝ) L) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal ((v - u) * L) := by
        rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by linarith)]

lemma vol_strip (L x y x' y' : ℝ) (hL : 0 ≤ L) :
    volume (Strip L x y x' y') ≤ ENNReal.ofReal (2 * L * (|x - x'| + |y - y'|)) := by
  unfold Strip
  rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (vol_stripA L _ _ hL (min_le_max)) (vol_stripB L _ _ hL (min_le_max)))
    (vol_diag L _ _ hL min_le_max)).trans ?_
  rw [← ENNReal.ofReal_add (by nlinarith [min_le_max (a := x) (b := x')])
      (by nlinarith [min_le_max (a := y) (b := y')]),
    ← ENNReal.ofReal_add (by nlinarith [min_le_max (a := x) (b := x'), min_le_max (a := y) (b := y')])
      (by nlinarith [min_le_max (a := x - y) (b := x' - y')])]
  apply ENNReal.ofReal_le_ofReal
  rw [max_sub_min_eq_abs, max_sub_min_eq_abs, max_sub_min_eq_abs]
  have : |x - y - (x' - y')| ≤ |x - x'| + |y - y'| := by
    rw [show x - y - (x' - y') = (x - x') - (y - y') by ring]; exact abs_sub _ _
  rw [abs_sub_comm x' x, abs_sub_comm y' y, abs_sub_comm (x' - y') (x - y)]
  nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y')]


lemma mu_le (L : ℝ) (g : ℝ → ℝ → ℝ) (M : ℝ) (hM : ∀ p ∈ typeSquare L, g p.1 p.2 ≤ M)
    (F : Set (ℝ × ℝ)) : densityMeasure L g F ≤ ENNReal.ofReal M * volume (F ∩ typeSquare L) := by
  unfold densityMeasure
  rw [withDensity_apply' _ F, Measure.restrict_restrict' (sq_meas L)]
  calc ∫⁻ q in F ∩ typeSquare L, ENNReal.ofReal (g q.1 q.2)
      ≤ ∫⁻ q in F ∩ typeSquare L, ENNReal.ofReal M :=
        setLIntegral_mono measurable_const (fun q hq => ENNReal.ofReal_le_ofReal (hM q hq.2))
    _ = _ := setLIntegral_const _ _

lemma real_bound {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {S S' E : Set (ℝ × ℝ)} {r : ℝ}
    (h : S \ S' ⊆ E) (hE : μ E ≤ ENNReal.ofReal r) (hr : 0 ≤ r) :
    (μ S).toReal ≤ (μ S').toReal + r := by
  have h1 : μ S ≤ μ S' + ENNReal.ofReal r := by
    calc μ S ≤ μ (S' ∪ (S \ S')) := measure_mono (fun q hq => by
            by_cases h' : q ∈ S'
            · exact Or.inl h'
            · exact Or.inr ⟨hq, h'⟩)
      _ ≤ μ S' + μ (S \ S') := measure_union_le _ _
      _ ≤ μ S' + μ E := add_le_add le_rfl (measure_mono h)
      _ ≤ μ S' + ENNReal.ofReal r := add_le_add le_rfl hE
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at this

lemma disj (L x y : ℝ) : Disjoint (ASet L x y) (BSet L x y) := by
  rw [Set.disjoint_left]
  rintro q ⟨_, _, h2⟩ ⟨_, _, h3⟩
  linarith

end MCAux

open MCAux in
theorem solution {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (sA sB : ℝ) (hsA : 0 < sA) (hsB : 0 < sB)
    (hs : sA + sB ≤ ∫ p in typeSquare L, g p.1 p.2) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB := by
  have hTc : IsCompact (typeSquare L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hTc.exists_bound_of_continuousOn hgc
  set M := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ p ∈ typeSquare L, g p.1 p.2 ≤ M := fun p hp =>
    ((le_abs_self _).trans (by simpa using hC p hp)).trans (le_max_left _ _)
  set μ := densityMeasure L g with hμ
  have hfin : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (mu_le L g M hM Set.univ) ?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hTc.measure_lt_top)
  -- strip bound
  have hstrip : ∀ x y x' y', μ (Strip L x y x' y') ≤
      ENNReal.ofReal (M * (2 * L * (|x - x'| + |y - y'|))) := by
    intro x y x' y'
    refine (mu_le L g M hM _).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr; exact (measure_mono Set.inter_subset_left).trans (vol_strip L x y x' y' hL.le)
  have hw0 : ∀ x y x' y' : ℝ, 0 ≤ M * (2 * L * (|x - x'| + |y - y'|)) := fun x y x' y' =>
    mul_nonneg hM0 (mul_nonneg (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  set mA : ℝ × ℝ → ℝ := fun p => (μ (ASet L p.1 p.2)).toReal with hmA
  set mB : ℝ × ℝ → ℝ := fun p => (μ (BSet L p.1 p.2)).toReal with hmB
  have bA : ∀ p p' : ℝ × ℝ, mA p ≤ mA p' + M * (2 * L * (|p.1 - p'.1| + |p.2 - p'.2|)) :=
    fun p p' => real_bound (aset_diff L p.1 p.2 p'.1 p'.2) (hstrip _ _ _ _) (hw0 _ _ _ _)
  have bB : ∀ p p' : ℝ × ℝ, mB p ≤ mB p' + M * (2 * L * (|p.1 - p'.1| + |p.2 - p'.2|)) :=
    fun p p' => real_bound (bset_diff L p.1 p.2 p'.1 p'.2) (hstrip _ _ _ _) (hw0 _ _ _ _)
  have lip : ∀ f : ℝ × ℝ → ℝ, (∀ p p' : ℝ × ℝ, f p ≤ f p' + M * (2 * L * (|p.1 - p'.1| + |p.2 - p'.2|))) →
      Continuous f := by
    intro f hf
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (4 * M * L)) fun p p' => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 := hf p p'
    have h2 := hf p' p
    rw [abs_sub_comm p'.1, abs_sub_comm p'.2] at h2
    have e1 := le_max_left |p.1 - p'.1| |p.2 - p'.2|
    have e2 := le_max_right |p.1 - p'.1| |p.2 - p'.2|
    have hML : 0 ≤ M * L := mul_nonneg hM0 hL.le
    rw [abs_le]
    constructor <;> nlinarith
  have cA_ : Continuous mA := lip mA bA
  have cB_ : Continuous mB := lip mB bB
  -- participation identities
  have hnull : ∀ F : Set (ℝ × ℝ), volume (F ∩ typeSquare L) = 0 → μ F = 0 := fun F hF =>
    le_antisymm ((mu_le L g M hM F).trans (by rw [hF, mul_zero])) (by simp)
  have htot : (μ Set.univ).toReal = ∫ p in typeSquare L, g p.1 p.2 := by
    have : μ Set.univ = ENNReal.ofReal (∫ p in typeSquare L, g p.1 p.2) := by
      rw [hμ, densityMeasure, withDensity_apply' _ Set.univ, Measure.restrict_univ]
      rw [ofReal_integral_eq_lintegral_ofReal (hgc.integrableOn_compact hTc)
        ((ae_restrict_iff' (sq_meas L)).mpr (Filter.Eventually.of_forall hg0))]
    rw [this, ENNReal.toReal_ofReal (setIntegral_nonneg (sq_meas L) hg0)]
  have hpart : ∀ x y : ℝ, (x = 0 ∨ y = 0) → mA (x, y) + mB (x, y) = (μ Set.univ).toReal := by
    intro x y hxy
    have hU : μ Set.univ ≤ μ (ASet L x y ∪ BSet L x y) := by
      have hsub : Set.univ ⊆ (ASet L x y ∪ BSet L x y) ∪
          ((typeSquare L)ᶜ ∪ (typeSquare L ∩ ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 0} ∪
            {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 0}))) := by
        intro q _
        by_cases hq : q ∈ typeSquare L
        · have hq' := hq
          simp only [typeSquare, Set.mem_prod, Set.mem_Icc] at hq'
          rcases hxy with rfl | rfl
          · by_cases h1 : 0 < q.1
            · left
              by_cases h2 : q.2 - y ≤ q.1 - 0
              · exact Or.inl ⟨hq, by linarith, h2⟩
              · exact Or.inr ⟨hq, by linarith, by linarith⟩
            · right; right; exact ⟨hq, Or.inl ⟨hq'.1.1, by linarith⟩⟩
          · by_cases h1 : 0 < q.2
            · left
              by_cases h2 : q.2 - 0 ≤ q.1 - x
              · exact Or.inl ⟨hq, by linarith, h2⟩
              · exact Or.inr ⟨hq, by linarith, by linarith⟩
            · right; right; exact ⟨hq, Or.inr ⟨hq'.2.1, by linarith⟩⟩
        · right; left; exact hq
      have hz : μ ((typeSquare L)ᶜ ∪ (typeSquare L ∩ ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 0} ∪
            {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 0}))) = 0 := by
        apply hnull
        rw [Set.union_inter_distrib_right, Set.compl_inter_self, Set.empty_union]
        apply le_antisymm _ (by simp)
        refine (measure_mono Set.inter_subset_left).trans ?_
        rw [Set.inter_union_distrib_left]
        refine (measure_union_le _ _).trans ?_
        have a1 := vol_stripA L 0 0 hL.le le_rfl
        have a2 := vol_stripB L 0 0 hL.le le_rfl
        simp only [sub_self, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at a1 a2
        rw [a1, a2, add_zero]
      calc μ Set.univ ≤ μ (ASet L x y ∪ BSet L x y) + μ ((typeSquare L)ᶜ ∪ (typeSquare L ∩
            ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 0} ∪ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 0}))) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = _ := by rw [hz, add_zero]
    have heq : μ Set.univ = μ (ASet L x y) + μ (BSet L x y) := by
      rw [← measure_union (disj L x y) (bset_meas L x y)]
      exact le_antisymm hU (measure_mono (Set.subset_univ _))
    simp only [hmA, hmB]
    rw [heq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  -- the feasible set
  set S : Set (ℝ × ℝ) := typeSquare L ∩ ({p | mA p ≤ sA} ∩ {p | mB p ≤ sB}) with hS
  have hSc : IsCompact S := by
    refine hTc.of_isClosed_subset ?_ Set.inter_subset_left
    exact (isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_le cA_ continuous_const).inter (isClosed_le cB_ continuous_const))
  have hLL : (L, L) ∈ S := by
    have e1 : ASet L L L = ∅ := by
      ext q; simp only [ASet, typeSquare, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1.2, h.2.1]
    have e2 : BSet L L L = ∅ := by
      ext q; simp only [BSet, typeSquare, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.2.2, h.2.1]
    refine ⟨⟨⟨hL.le, le_rfl⟩, ⟨hL.le, le_rfl⟩⟩, ?_, ?_⟩
    · show (μ (ASet L L L)).toReal ≤ sA
      rw [e1, measure_empty, ENNReal.toReal_zero]; exact hsA.le
    · show (μ (BSet L L L)).toReal ≤ sB
      rw [e2, measure_empty, ENNReal.toReal_zero]; exact hsB.le
  obtain ⟨p1, hp1S, hp1⟩ := hSc.exists_isMinOn ⟨_, hLL⟩ continuous_fst.continuousOn
  obtain ⟨p2, hp2S, hp2⟩ := hSc.exists_isMinOn ⟨_, hLL⟩ continuous_snd.continuousOn
  have m1 : ∀ q ∈ S, p1.1 ≤ q.1 := fun q hq => hp1 hq
  have m2 : ∀ q ∈ S, p2.2 ≤ q.2 := fun q hq => hp2 hq
  have hT1 := hp1S.1
  have hT2 := hp2S.1
  simp only [typeSquare, Set.mem_prod, Set.mem_Icc] at hT1 hT2
  set c : ℝ × ℝ := (p1.1, p2.2) with hc
  have mAc : mA c ≤ mA p1 := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (aset_mono L le_rfl (m2 p1 hp1S)))
  have mBc : mB c ≤ mB p2 := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (bset_mono L (m1 p2 hp2S) le_rfl))
  have hcT : c ∈ typeSquare L := ⟨hT1.1, hT2.2⟩
  have hcS : c ∈ S := ⟨hcT, mAc.trans hp1S.2.1, mBc.trans hp2S.2.2⟩
  have hK : 0 ≤ M * (2 * L) := mul_nonneg hM0 (by linarith)
  have keyA : mA c = sA := by
    by_contra hne
    have hlt : mA c < sA := lt_of_le_of_ne hcS.2.1 hne
    by_cases h0 : c.1 = 0
    · have := hpart c.1 c.2 (Or.inl h0); rw [Prod.mk.eta] at this
      have : mB c ≤ sB := hcS.2.2
      linarith
    · have hpos : 0 < c.1 := lt_of_le_of_ne hT1.1.1 (Ne.symm h0)
      set ε := min c.1 ((sA - mA c) / (2 * (M * (2 * L) + 1))) with hε
      have hεpos : 0 < ε := lt_min hpos (div_pos (by linarith) (by linarith))
      have hεc : ε ≤ c.1 := min_le_left _ _
      have hεs : ε ≤ (sA - mA c) / (2 * (M * (2 * L) + 1)) := min_le_right _ _
      have hq : (c.1 - ε, c.2) ∈ S := by
        refine ⟨⟨⟨by linarith, by linarith [hT1.1.2]⟩, hcT.2⟩, ?_, ?_⟩
        · show mA (c.1 - ε, c.2) ≤ sA
          have := bA (c.1 - ε, c.2) c
          simp only [sub_sub_cancel_left, abs_neg, sub_self, abs_zero, add_zero,
            abs_of_pos hεpos] at this
          have h3 : M * (2 * L * ε) ≤ (sA - mA c) / 2 := by
            have := mul_le_mul_of_nonneg_left hεs hK
            rw [mul_div_assoc'] at this
            calc M * (2 * L * ε) = M * (2 * L) * ε := by ring
              _ ≤ _ := this
              _ ≤ (sA - mA c) / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
          linarith
        · show mB (c.1 - ε, c.2) ≤ sB
          exact (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (bset_mono L (by linarith) le_rfl))).trans hcS.2.2
      have := m1 _ hq
      simp only at this
      linarith
  have keyB : mB c = sB := by
    by_contra hne
    have hlt : mB c < sB := lt_of_le_of_ne hcS.2.2 hne
    by_cases h0 : c.2 = 0
    · have := hpart c.1 c.2 (Or.inr h0); rw [Prod.mk.eta] at this
      have : mA c ≤ sA := hcS.2.1
      linarith
    · have hpos : 0 < c.2 := lt_of_le_of_ne hT2.2.1 (Ne.symm h0)
      set ε := min c.2 ((sB - mB c) / (2 * (M * (2 * L) + 1))) with hε
      have hεpos : 0 < ε := lt_min hpos (div_pos (by linarith) (by linarith))
      have hεc : ε ≤ c.2 := min_le_left _ _
      have hεs : ε ≤ (sB - mB c) / (2 * (M * (2 * L) + 1)) := min_le_right _ _
      have hq : (c.1, c.2 - ε) ∈ S := by
        refine ⟨⟨hcT.1, ⟨by linarith, by linarith [hT2.2.2]⟩⟩, ?_, ?_⟩
        · show mA (c.1, c.2 - ε) ≤ sA
          exact (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (aset_mono L le_rfl (by linarith)))).trans hcS.2.1
        · show mB (c.1, c.2 - ε) ≤ sB
          have := bB (c.1, c.2 - ε) c
          simp only [sub_sub_cancel_left, abs_neg, sub_self, abs_zero, zero_add,
            abs_of_pos hεpos] at this
          have h3 : M * (2 * L * ε) ≤ (sB - mB c) / 2 := by
            have := mul_le_mul_of_nonneg_left hεs hK
            rw [mul_div_assoc'] at this
            calc M * (2 * L * ε) = M * (2 * L) * ε := by ring
              _ ≤ _ := this
              _ ≤ (sB - mB c) / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
          linarith
      have := m2 _ hq
      simp only at this
      linarith
  refine ⟨c.1, c.2, hT1.1.1, hT2.2.1, ?_, ?_⟩
  · unfold allocMass
    rw [aset_eq, ← keyA]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · unfold allocMass
    rw [bset_eq, ← keyB]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
