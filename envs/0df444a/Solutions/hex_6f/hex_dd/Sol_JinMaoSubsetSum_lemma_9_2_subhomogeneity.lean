-- Prove2me | solution 1 for JinMaoSubsetSum.lemma_9_2_subhomogeneity
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:15:03.057262+00:00
-- url     : https://prove2.me/submissions/3459e24d-205a-4b85-82c3-a9e04faf8196

import Mathlib
import Definitions.hex_00.hex_3b.Def_JinMaoSubsetSum_zonotope
import Definitions.hex_f6.hex_69.Def_JinMaoSubsetSum_qvol

set_option autoImplicit false

open scoped Pointwise

open JinMaoSubsetSum

namespace P2M_6fdd22ff

open MeasureTheory

variable {d : ℕ}

/-- `n_E(x)` as an extended nonnegative real. -/
noncomputable abbrev nE (Λ : AddSubgroup (Fin d → ℝ)) (E : Set (Fin d → ℝ))
    (x : Fin d → ℝ) : ENNReal :=
  ENat.toENNReal (cosetCount Λ E x)

/-- `∫_E n_E(x)⁻¹ dx`. -/
noncomputable def II (Λ : AddSubgroup (Fin d → ℝ)) (E : Set (Fin d → ℝ)) : ENNReal :=
  ∫⁻ x in E, (nE Λ E x)⁻¹

lemma countable_of_discrete (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ] :
    Countable Λ :=
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance

lemma nE_eq_tsum (Λ : AddSubgroup (Fin d → ℝ)) (F : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    nE Λ F x = ∑' l : Λ, F.indicator 1 (x + (l : Fin d → ℝ)) := by
  have hset : {y | y ∈ F ∧ y - x ∈ Λ} =
      (fun l : Λ => x + (l : Fin d → ℝ)) '' {l : Λ | x + (l : Fin d → ℝ) ∈ F} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hy, hyx⟩
      exact ⟨⟨y - x, hyx⟩, by simpa using hy, by simp⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hl, by simpa using l.2⟩
  have hinj : Function.Injective (fun l : Λ => x + (l : Fin d → ℝ)) := by
    intro l₁ l₂ h
    exact Subtype.ext (add_left_cancel h)
  unfold nE cosetCount
  rw [hset, hinj.encard_image, ← ENNReal.tsum_set_one,
    tsum_subtype {l : Λ | x + (l : Fin d → ℝ) ∈ F} (fun _ => (1 : ENNReal))]
  congr 1

lemma nE_add (Λ : AddSubgroup (Fin d → ℝ)) (F : Set (Fin d → ℝ)) (x : Fin d → ℝ) (l : Λ) :
    nE Λ F (x + l) = nE Λ F x := by
  unfold nE cosetCount
  congr 2
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    have := Λ.add_mem h l.2
    rwa [show y - (x + (l : Fin d → ℝ)) + (l : Fin d → ℝ) = y - x by abel] at this
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    have := Λ.sub_mem h l.2
    rwa [show y - x - (l : Fin d → ℝ) = y - (x + (l : Fin d → ℝ)) by abel] at this

lemma measurable_nE (Λ : AddSubgroup (Fin d → ℝ)) [Countable Λ] {F : Set (Fin d → ℝ)}
    (hF : MeasurableSet F) : Measurable (nE Λ F) := by
  have : nE Λ F = fun x => ∑' l : Λ, F.indicator 1 (x + (l : Fin d → ℝ)) :=
    funext (nE_eq_tsum Λ F)
  rw [this]
  exact Measurable.ennreal_tsum fun l =>
    (measurable_const.indicator hF).comp (measurable_add_const _)

lemma tsum_indicator_inv (Λ : AddSubgroup (Fin d → ℝ)) (F : Set (Fin d → ℝ))
    (x : Fin d → ℝ) :
    ∑' l : Λ, F.indicator (fun y => (nE Λ F y)⁻¹) (x + (l : Fin d → ℝ)) =
      nE Λ F x * (nE Λ F x)⁻¹ := by
  have h : ∀ l : Λ, F.indicator (fun y => (nE Λ F y)⁻¹) (x + (l : Fin d → ℝ)) =
      F.indicator 1 (x + (l : Fin d → ℝ)) * (nE Λ F x)⁻¹ := by
    intro l
    by_cases hx : x + (l : Fin d → ℝ) ∈ F
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul, nE_add]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp_rw [h]
  rw [ENNReal.tsum_mul_right, ← nE_eq_tsum]

/-- The unfolding identity: by Tonelli and translation invariance. -/
lemma unfold_eq (Λ : AddSubgroup (Fin d → ℝ)) [Countable Λ] {g h : (Fin d → ℝ) → ENNReal}
    (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ x, g x * ∑' l : Λ, h (x + (l : Fin d → ℝ)) =
      ∫⁻ x, h x * ∑' l : Λ, g (x + (l : Fin d → ℝ)) := by
  calc ∫⁻ x, g x * ∑' l : Λ, h (x + (l : Fin d → ℝ))
      = ∫⁻ x, ∑' l : Λ, g x * h (x + (l : Fin d → ℝ)) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' l : Λ, ∫⁻ x, g x * h (x + (l : Fin d → ℝ)) :=
        lintegral_tsum fun l => (hg.mul (hh.comp (measurable_add_const _))).aemeasurable
    _ = ∑' l : Λ, ∫⁻ x, h x * g (x + ((-l : Λ) : Fin d → ℝ)) := by
        congr 1
        ext l
        rw [← lintegral_add_right_eq_self
          (fun x => h x * g (x + ((-l : Λ) : Fin d → ℝ))) (l : Fin d → ℝ)]
        congr 1
        ext x
        simp only [AddSubgroup.coe_neg, add_neg_cancel_right]
        rw [mul_comm]
    _ = ∫⁻ x, ∑' l : Λ, h x * g (x + ((-l : Λ) : Fin d → ℝ)) :=
        (lintegral_tsum fun l => (hh.mul (hg.comp (measurable_add_const _))).aemeasurable).symm
    _ = ∫⁻ x, h x * ∑' l : Λ, g (x + (l : Fin d → ℝ)) := by
        congr 1
        ext x
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.neg Λ).tsum_eq (fun l => g (x + (l : Fin d → ℝ)))

lemma nE_ne_top (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ] {E : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded E) (x : Fin d → ℝ) : nE Λ E x ≠ ⊤ := by
  unfold nE cosetCount
  rw [ne_eq, ENat.toENNReal_eq_top, Set.encard_eq_top_iff, Set.not_infinite]
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hfin' : (Metric.closedBall (-x) R ∩ (Λ : Set (Fin d → ℝ))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall AddSubgroup.isClosed_of_discrete
  refine (hfin'.image (fun z => z + x)).subset ?_
  rintro y ⟨hy, hyx⟩
  refine ⟨y - x, ⟨?_, hyx⟩, by simp⟩
  have := hR hy
  rw [Metric.mem_closedBall, dist_eq_norm] at this ⊢
  simpa using this

lemma nE_ne_zero (Λ : AddSubgroup (Fin d → ℝ)) {E : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : x ∈ E) : nE Λ E x ≠ 0 := by
  unfold nE cosetCount
  rw [ne_eq, ENat.toENNReal_eq_zero]
  exact Set.encard_ne_zero_of_mem (a := x) ⟨hx, by simp⟩

/-- Monotonicity of `∫_E n_E⁻¹` (the quotient volume) under inclusion. -/
lemma II_mono (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ] {E E' : Set (Fin d → ℝ)}
    (hEE' : E ⊆ E') (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hbdd : Bornology.IsBounded E') : II Λ E ≤ II Λ E' := by
  have := countable_of_discrete Λ
  have hgm : Measurable (E'.indicator (fun y => (nE Λ E' y)⁻¹)) :=
    ((measurable_nE Λ hE').inv).indicator hE'
  have hhm : Measurable (E.indicator (fun y => (nE Λ E y)⁻¹)) :=
    ((measurable_nE Λ hE).inv).indicator hE
  have h1 : II Λ E = ∫⁻ x, E.indicator (fun y => (nE Λ E y)⁻¹) x *
      ∑' l : Λ, E'.indicator (fun y => (nE Λ E' y)⁻¹) (x + (l : Fin d → ℝ)) := by
    unfold II
    rw [← lintegral_indicator hE]
    congr 1
    ext x
    by_cases hx : x ∈ E
    · rw [tsum_indicator_inv, ENNReal.mul_inv_cancel (nE_ne_zero Λ (hEE' hx))
        (nE_ne_top Λ hbdd x), mul_one]
    · simp [hx]
  have h2 : II Λ E' = ∫⁻ x, E'.indicator (fun y => (nE Λ E' y)⁻¹) x := by
    unfold II
    rw [← lintegral_indicator hE']
  rw [h1, h2, unfold_eq Λ hhm hgm]
  apply lintegral_mono
  intro x
  dsimp only
  rw [tsum_indicator_inv]
  calc E'.indicator (fun y => (nE Λ E' y)⁻¹) x * (nE Λ E x * (nE Λ E x)⁻¹)
      ≤ E'.indicator (fun y => (nE Λ E' y)⁻¹) x * 1 := by
        gcongr
        exact ENNReal.mul_inv_le_one _
    _ = E'.indicator (fun y => (nE Λ E' y)⁻¹) x := mul_one _

/-- For a compact set, `qvol` is `∫_A n_A⁻¹`. -/
lemma qvol_eq_II (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ] {A : Set (Fin d → ℝ)}
    (hA : IsCompact A) : qvol Λ A = II Λ A := by
  apply le_antisymm
  · apply iSup_le
    intro R
    exact II_mono Λ Set.inter_subset_left (hA.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
      hA.measurableSet hA.isBounded
  · obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall 0
    obtain ⟨R, hR⟩ := exists_nat_ge r
    have hAR : A ∩ Metric.closedBall (0 : Fin d → ℝ) (R : ℝ) = A :=
      Set.inter_eq_left.2 (hr.trans (Metric.closedBall_subset_closedBall hR))
    unfold qvol
    refine le_trans ?_ (le_iSup _ R)
    rw [hAR]
    exact le_rfl

/-- Change of variables under a positive dilation. -/
lemma setLIntegral_smul_eq (f : (Fin d → ℝ) → ENNReal) {c : ℝ} (hc : 0 < c)
    {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) :
    ∫⁻ x in c • E, f x = ENNReal.ofReal (c ^ d) * ∫⁻ z in E, f (c • z) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hcE : MeasurableSet (c • E) := hE.const_smul_of_ne_zero hc0
  have key : ∫⁻ z, (c • E).indicator f (c • z) =
      ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ x, (c • E).indicator f x := by
    have h1 := lintegral_map_equiv ((c • E).indicator f)
      (MeasurableEquiv.smul₀ c hc0 : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ)) (μ := volume)
    rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul volume hc0, lintegral_smul_measure,
      Module.finrank_fin_fun, smul_eq_mul] at h1
    exact h1.symm
  have hind : ∀ z, (c • E).indicator f (c • z) = E.indicator (fun z => f (c • z)) z := by
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.smul_mem_smul_set hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
      rwa [Set.smul_mem_smul_set_iff₀ hc0]
  simp_rw [hind] at key
  rw [lintegral_indicator hE, lintegral_indicator hcE] at key
  rw [key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < (c ^ d)⁻¹),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Dilation by `c ≥ 1` of a compact convex set increases `∫ n⁻¹` by at most `c^d`. -/
lemma II_smul_le (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ] {E : Set (Fin d → ℝ)}
    (hEc : IsCompact E) (hEv : Convex ℝ E) {c : ℝ} (hc : 1 ≤ c) :
    II Λ (c • E) ≤ ENNReal.ofReal (c ^ d) * II Λ E := by
  have := countable_of_discrete Λ
  have hc0 : 0 < c := by linarith
  unfold II
  rw [setLIntegral_smul_eq _ hc0 hEc.measurableSet]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  apply setLIntegral_mono' hEc.measurableSet
  intro z hz
  apply ENNReal.inv_le_inv.2
  unfold nE cosetCount
  apply ENat.toENNReal_le.2
  apply Set.encard_le_encard_of_injOn (f := fun y => c • z + (y - z))
  · rintro y ⟨hy, hyz⟩
    refine ⟨?_, by simpa using hyz⟩
    have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
    have hci1 : 0 ≤ 1 - c⁻¹ := by
      have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
      linarith
    have hmem : (1 - c⁻¹) • z + c⁻¹ • y ∈ E := hEv hz hy hci1 hci (by ring)
    refine ⟨(1 - c⁻¹) • z + c⁻¹ • y, hmem, ?_⟩
    show c • ((1 - c⁻¹) • z + c⁻¹ • y) = c • z + (y - z)
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ hc0.ne', sub_smul,
      one_smul, one_smul]
    abel
  · intro y₁ _ y₂ _ h
    simpa using h

end P2M_6fdd22ff

open P2M_6fdd22ff in
theorem solution {d : ℕ} (Λ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Λ]
    (K : Set (Fin d → ℝ)) (hK : IsConvexBody K) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (a ^ d) * qvol Λ (b • K) ≤ ENNReal.ofReal (b ^ d) * qvol Λ (a • K) := by
  obtain ⟨hKc, hKv, -⟩ := hK
  have hc1 : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have hbK : b • K = (b / a) • (a • K) := by rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  have haK : IsCompact (a • K) := hKc.smul a
  have hbKc : IsCompact (b • K) := hKc.smul b
  rw [qvol_eq_II Λ hbKc, qvol_eq_II Λ haK, hbK]
  calc ENNReal.ofReal (a ^ d) * II Λ ((b / a) • (a • K))
      ≤ ENNReal.ofReal (a ^ d) * (ENNReal.ofReal ((b / a) ^ d) * II Λ (a • K)) := by
        gcongr
        exact II_smul_le Λ haK (hKv.smul a) hc1
    _ = ENNReal.ofReal (b ^ d) * II Λ (a • K) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          mul_div_cancel₀ _ ha.ne']
