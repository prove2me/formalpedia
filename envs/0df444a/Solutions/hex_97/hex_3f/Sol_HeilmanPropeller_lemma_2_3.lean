-- Prove2me | solution 1 for HeilmanPropeller.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:30.953483+00:00
-- url     : https://prove2.me/submissions/79954716-8137-4993-865b-7f5f701d43c2

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_75.hex_1a.Def_HeilmanPropeller_AchievesCk

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeilmanAux

open OAI.GaussianPropeller

variable {n N : ℕ}

lemma integrable_id_gaussian2 (d : ℕ) :
    Integrable (fun x : Space d => x) (gaussian d) :=
  IsGaussian.integrable_id (μ := stdGaussian (Space d))

lemma integrable_id_restrict2 (d : ℕ) (A : Set (Space d)) :
    Integrable (fun x : Space d => x) ((gaussian d).restrict A) :=
  (integrable_id_gaussian2 d).restrict

lemma integrable_inner2 (d : ℕ) (v : Space d) :
    Integrable (fun x : Space d => ⟪v, x⟫) (gaussian d) :=
  (integrable_id_gaussian2 d).const_inner v

lemma sum_indicator_eq2 {d k : ℕ} {A : Fin k → Set (Space d)} (hA : IsPartition A)
    (f : Space d → Space d) :
    (fun x => ∑ i, (A i).indicator f x) =ᵐ[gaussian d] f := by
  classical
  filter_upwards [hA.2] with x hx
  obtain ⟨i, hi, huniq⟩ := hx
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi f
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) f
  · simp

lemma sum_centroid_eq_zero2 {d k : ℕ} {A : Fin k → Set (Space d)}
    (hA : IsPartition A) : ∑ i, centroid (A i) = 0 := by
  have hi (i : Fin k) : Integrable ((A i).indicator (fun x => x)) (gaussian d) :=
    (integrable_id_gaussian2 d).indicator (hA.1 i)
  calc
    ∑ i, centroid (A i) = ∑ i, ∫ x, (A i).indicator (fun x => x) x ∂gaussian d := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_indicator (hA.1 i)).symm
    _ = ∫ x, ∑ i, (A i).indicator (fun x => x) x ∂gaussian d :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = ∫ x, x ∂gaussian d := integral_congr_ae (sum_indicator_eq2 hA (fun x => x))
    _ = 0 := integral_id_stdGaussian


-- score machinery over any index type with a Fintype and nonempty
section Score
variable {d k : ℕ} [NeZero k]
variable (v : Fin k → Space d)

noncomputable def scoreMax2 (x : Space d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪v i, x⟫)

lemma le_scoreMax2 (i : Fin k) (x : Space d) : ⟪v i, x⟫ ≤ scoreMax2 v x :=
  Finset.le_sup' (fun j => ⟪v j, x⟫) (Finset.mem_univ i)

lemma scoreMax_le_iff2 (x : Space d) (b : ℝ) :
    scoreMax2 v x ≤ b ↔ ∀ i, ⟪v i, x⟫ ≤ b := by
  simp [scoreMax2, Finset.sup'_le_iff]

lemma exists_scoreMax2 (x : Space d) : ∃ i, ⟪v i, x⟫ = scoreMax2 v x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪v i, x⟫)
  exact ⟨i, hi.symm⟩

lemma continuous_scoreMax2 : Continuous (scoreMax2 v) := by
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun _ _ => by fun_prop)

lemma norm_scoreMax_le2 (x : Space d) :
    ‖scoreMax2 v x‖ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) * ‖x‖ := by
  obtain ⟨i, hi⟩ := exists_scoreMax2 v x
  rw [← hi]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ i)) (norm_nonneg x))

lemma integrable_scoreMax2 : Integrable (scoreMax2 v) (gaussian d) := by
  apply ((integrable_id_gaussian2 d).norm.const_mul _).mono'
    (continuous_scoreMax2 v).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_scoreMax_le2 v)

def scoreCell2 (i : Fin k) : Set (Space d) :=
  {x | (∀ j, ⟪v j, x⟫ ≤ ⟪v i, x⟫) ∧ (∀ j, j < i → ⟪v j, x⟫ < ⟪v i, x⟫)}

lemma measurable_scoreCell2 (i : Fin k) : MeasurableSet (scoreCell2 v i) := by
  change MeasurableSet ({x | ∀ j, ⟪v j, x⟫ ≤ ⟪v i, x⟫} ∩
    {x | ∀ j, j < i → ⟪v j, x⟫ < ⟪v i, x⟫})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j < i
    · simpa [h] using
        (measurableSet_lt (show Measurable (fun x : Space d => ⟪v j, x⟫) by fun_prop)
          (show Measurable (fun x : Space d => ⟪v i, x⟫) by fun_prop))
    · simp [h]

lemma exists_unique_scoreCell2 (x : Space d) : ∃! i, x ∈ scoreCell2 v i := by
  classical
  let s := Finset.univ.filter (fun i => ⟪v i, x⟫ = scoreMax2 v x)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := exists_scoreMax2 v x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := s.min' hs
  have hmax : ⟪v i, x⟫ = scoreMax2 v x := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hi : x ∈ scoreCell2 v i := by
    constructor
    · intro j
      rw [hmax]
      exact le_scoreMax2 v j x
    · intro j hji
      have hle : ⟪v j, x⟫ ≤ ⟪v i, x⟫ := hmax ▸ le_scoreMax2 v j x
      apply lt_of_le_of_ne hle
      intro heq
      have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hmax⟩
      exact (not_lt_of_ge (s.min'_le j hmem)) hji
  refine ⟨i, hi, ?_⟩
  intro j hj
  apply le_antisymm
  · by_contra h
    have hlt : i < j := lt_of_not_ge h
    exact (not_lt_of_ge (hi.1 j)) (hj.2 i hlt)
  · by_contra h
    have hlt : j < i := lt_of_not_ge h
    exact (not_lt_of_ge (hj.1 i)) (hi.2 j hlt)

lemma scoreCell_partition2 : IsPartition (scoreCell2 v) :=
  ⟨measurable_scoreCell2 v, Filter.Eventually.of_forall (exists_unique_scoreCell2 v)⟩

lemma scoreCell_score2 {i : Fin k} {x : Space d}
    (hx : x ∈ scoreCell2 v i) : ⟪v i, x⟫ = scoreMax2 v x := by
  exact le_antisymm (le_scoreMax2 v i x) ((scoreMax_le_iff2 v x _).mpr hx.1)

end Score

-- key integral identity: ∫ assigned = ∑ ⟪v i, centroid (A i)⟫
lemma assigned_integral_eq {d k : ℕ} {A : Fin k → Set (Space d)}
    (hA : IsPartition A) (v : Fin k → Space d) :
    (∫ x, ∑ i, (A i).indicator (fun x => ⟪v i, x⟫) x ∂gaussian d)
      = ∑ i, ⟪v i, centroid (A i)⟫ := by
  rw [integral_finsetSum _ (fun i _ => (integrable_inner2 d (v i)).indicator (hA.1 i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hA.1 i), integral_inner (integrable_id_restrict2 d (A i))]
  rfl

lemma pairing_le_score_integral {d k : ℕ} [NeZero k] {A : Fin k → Set (Space d)}
    (hA : IsPartition A) (v : Fin k → Space d) :
    (∑ i, ⟪v i, centroid (A i)⟫) ≤ ∫ x, scoreMax2 v x ∂gaussian d := by
  classical
  have hInt : Integrable (fun x => ∑ i, (A i).indicator (fun x => ⟪v i, x⟫) x)
      (gaussian d) :=
    integrable_finsetSum _ (fun i _ => (integrable_inner2 d (v i)).indicator (hA.1 i))
  rw [← assigned_integral_eq hA v]
  apply integral_mono_ae hInt (integrable_scoreMax2 v)
  filter_upwards [hA.2] with x hx
  obtain ⟨i, hi, huniq⟩ := hx
  rw [Finset.sum_eq_single i]
  · simpa only [Set.indicator_of_mem hi] using le_scoreMax2 v i x
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
  · simp

lemma map_unit_inner_gaussian2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun x => ⟪e, x⟫) = gaussianReal 0 1 := by
  change (stdGaussian E).map (InnerProductSpace.toDual ℝ E e) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, LinearIsometryEquiv.norm_map, he]
  norm_num

lemma gaussianReal_Iic_zero_half :
    (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have h1 : (gaussianReal 0 1) Set.univ = 1 := measure_univ
  have hmap := congrFun (congrArg DFunLike.coe (gaussianReal_map_neg (μ := (0:ℝ)) (v := (1:NNReal)))) (Set.Iic 0)
  rw [Measure.map_apply measurable_neg measurableSet_Iic] at hmap
  have h2' : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
    ext x; simp
  rw [h2'] at hmap
  simp only [neg_zero] at hmap
  have hpart : (gaussianReal 0 1) (Set.Iic 0) = (gaussianReal 0 1) (Set.Ici 0) := hmap.symm
  have hunion : (Set.Iic (0:ℝ)) ∪ Set.Ici 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ≤ 0
    · exact Or.inl hx
    · exact Or.inr (le_of_not_ge hx)
  have hover : (gaussianReal 0 1) ((Set.Iic 0) ∩ Set.Ici 0) = 0 := by
    have hset : (Set.Iic (0:ℝ)) ∩ Set.Ici 0 = {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => by rw [h]; exact ⟨le_refl 0, le_refl 0⟩⟩
    rw [hset]
    haveI := hns
    exact measure_singleton 0
  have hmeas : MeasurableSet (Set.Ici (0:ℝ)) := measurableSet_Ici
  have hun := measure_union_add_inter (μ := gaussianReal 0 1) (Set.Iic (0:ℝ)) (measurableSet_Ici : MeasurableSet (Set.Ici (0:ℝ))) (t := Set.Ici (0:ℝ))
  rw [hunion, h1] at hun
  rw [hover, add_zero, hpart] at hun
  have h2eq : (2:ℝ≥0∞) * (gaussianReal 0 1) (Set.Iic 0) = 1 := by
    rw [two_mul, hpart]; exact hun.symm
  rw [measureReal_def]
  have hto : ((2:ℝ≥0∞) * (gaussianReal 0 1) (Set.Iic 0)).toReal = 1 := by rw [h2eq]; simp
  rw [ENNReal.toReal_mul] at hto
  simp at hto ⊢
  linarith [hto]


end HeilmanAux

open HeilmanAux
open OAI.GaussianPropeller

namespace HeilmanPropeller

open MeasureTheory OAI.GaussianPropeller
open scoped RealInnerProductSpace

theorem lemma_2_3_aux (k : ℕ) [NeZero k] :
    (∀ C : ℝ, (∀ (n : ℕ) (B : Fin k → Set (Space n)), IsPartition B → value B ≤ C) →
      ∀ v : Fin k → Space (k - 1),
        (∫ x, scoreMax2 v x ∂(gaussian (k - 1))) ^ 2 ≤ C * ∑ i, ‖v i‖ ^ 2) ∧
    ∀ A : Fin k → Set (Space (k - 1)), AchievesCk A →
      (∫ x, scoreMax2 (fun i => centroid (A i)) x ∂(gaussian (k - 1))) ^ 2 =
        value A * ∑ i, ‖centroid (A i)‖ ^ 2 := by
  classical
  constructor
  · -- Clause 1: generic bound
    intro C hC v
    -- score-cell partition
    have hpart : IsPartition (scoreCell2 v) := scoreCell_partition2 v
    have hval : value (scoreCell2 v) ≤ C := hC (k - 1) (scoreCell2 v) hpart
    have hvalnn : 0 ≤ value (scoreCell2 v) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    -- key identity: integral of scoreMax = sum ⟪v i, centroid (scoreCell i)⟫
    have hscoreInt : (∫ x, scoreMax2 v x ∂gaussian (k - 1))
        = ∑ i, ⟪v i, centroid (scoreCell2 v i)⟫ := by
      have h1 : (∫ x, scoreMax2 v x ∂gaussian (k - 1))
          = ∫ x, ∑ i, (scoreCell2 v i).indicator (fun x => ⟪v i, x⟫) x ∂gaussian (k - 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        obtain ⟨i, hi, huniq⟩ := exists_unique_scoreCell2 v x
        rw [Finset.sum_eq_single i]
        · rw [Set.indicator_of_mem hi]; exact (scoreCell_score2 v hi).symm
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
        · simp
      rw [h1, integral_finsetSum _ (fun i _ => (integrable_inner2 (k - 1) (v i)).indicator
        ((scoreCell_partition2 v).1 i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator ((scoreCell_partition2 v).1 i),
        integral_inner (integrable_id_restrict2 (k - 1) (scoreCell2 v i))]
      rfl
    -- Cauchy-Schwarz
    have hCS1 : (∑ i, ⟪v i, centroid (scoreCell2 v i)⟫) ^ 2
        ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖centroid (scoreCell2 v i)‖ ^ 2) := by
      have habs : |∑ i, ⟪v i, centroid (scoreCell2 v i)⟫|
          ≤ ∑ i, ‖v i‖ * ‖centroid (scoreCell2 v i)‖ := by
        calc |∑ i, ⟪v i, centroid (scoreCell2 v i)⟫|
            ≤ ∑ i, |⟪v i, centroid (scoreCell2 v i)⟫| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ‖v i‖ * ‖centroid (scoreCell2 v i)‖ := by
              apply Finset.sum_le_sum
              intro i _
              have h := norm_inner_le_norm (𝕜 := ℝ) (v i) (centroid (scoreCell2 v i))
              rwa [Real.norm_eq_abs] at h
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖)
        (fun i => ‖centroid (scoreCell2 v i)‖)
      have hnn : 0 ≤ ∑ i, ‖v i‖ * ‖centroid (scoreCell2 v i)‖ :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc (∑ i, ⟪v i, centroid (scoreCell2 v i)⟫) ^ 2
          ≤ (∑ i, ‖v i‖ * ‖centroid (scoreCell2 v i)‖) ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hnn] using habs)
        _ ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖centroid (scoreCell2 v i)‖ ^ 2) := hsq
    have hsumv : (∑ i, ‖v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := rfl
    have hsumc : (∑ i, ‖centroid (scoreCell2 v i)‖ ^ 2) = value (scoreCell2 v) := rfl
    rw [hscoreInt]
    calc (∑ i, ⟪v i, centroid (scoreCell2 v i)⟫) ^ 2
        ≤ (∑ i, ‖v i‖ ^ 2) * value (scoreCell2 v) := by rw [← hsumc]; exact hCS1
      _ ≤ (∑ i, ‖v i‖ ^ 2) * C := by
          apply mul_le_mul_of_nonneg_left hval
          exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      _ = C * ∑ i, ‖v i‖ ^ 2 := by ring
  · -- Clause 2: equality for AchievesCk A
    intro A hA
    obtain ⟨hpartA, hmaxA⟩ := hA
    haveI : NeZero k := ‹NeZero k›
    set z : Fin k → Space (k - 1) := fun i => centroid (A i) with hzdef
    have hscoreInt : (∫ x, scoreMax2 z x ∂gaussian (k - 1))
        = ∑ i, ⟪z i, centroid (scoreCell2 z i)⟫ := by
      have h1 : (∫ x, scoreMax2 z x ∂gaussian (k - 1))
          = ∫ x, ∑ i, (scoreCell2 z i).indicator (fun x => ⟪z i, x⟫) x ∂gaussian (k - 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        obtain ⟨i, hi, huniq⟩ := exists_unique_scoreCell2 z x
        rw [Finset.sum_eq_single i]
        · rw [Set.indicator_of_mem hi]; exact (scoreCell_score2 z hi).symm
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
        · simp
      rw [h1, integral_finsetSum _ (fun i _ => (integrable_inner2 (k - 1) (z i)).indicator
        ((scoreCell_partition2 z).1 i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator ((scoreCell_partition2 z).1 i),
        integral_inner (integrable_id_restrict2 (k - 1) (scoreCell2 z i))]
      rfl
    have hvalnn : 0 ≤ value A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hscorele : (∫ x, scoreMax2 z x ∂gaussian (k - 1)) ≤ value A := by
      rw [hscoreInt]
      have hvalscore : value (scoreCell2 z) ≤ value A := hmaxA (k - 1) (scoreCell2 z) (scoreCell_partition2 z)
      have hCS1 : (∑ i, ⟪z i, centroid (scoreCell2 z i)⟫) ^ 2
          ≤ (∑ i, ‖z i‖ ^ 2) * (∑ i, ‖centroid (scoreCell2 z i)‖ ^ 2) := by
        have habs : |∑ i, ⟪z i, centroid (scoreCell2 z i)⟫|
            ≤ ∑ i, ‖z i‖ * ‖centroid (scoreCell2 z i)‖ := by
          calc |∑ i, ⟪z i, centroid (scoreCell2 z i)⟫|
              ≤ ∑ i, |⟪z i, centroid (scoreCell2 z i)⟫| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, ‖z i‖ * ‖centroid (scoreCell2 z i)‖ := by
                apply Finset.sum_le_sum
                intro i _
                have h := norm_inner_le_norm (𝕜 := ℝ) (z i) (centroid (scoreCell2 z i))
                rwa [Real.norm_eq_abs] at h
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖z i‖)
          (fun i => ‖centroid (scoreCell2 z i)‖)
        have hnn : 0 ≤ ∑ i, ‖z i‖ * ‖centroid (scoreCell2 z i)‖ :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc (∑ i, ⟪z i, centroid (scoreCell2 z i)⟫) ^ 2
            ≤ (∑ i, ‖z i‖ * ‖centroid (scoreCell2 z i)‖) ^ 2 :=
              sq_le_sq.mpr (by simpa [abs_of_nonneg hnn] using habs)
          _ ≤ (∑ i, ‖z i‖ ^ 2) * (∑ i, ‖centroid (scoreCell2 z i)‖ ^ 2) := hsq
      have hsumz : (∑ i, ‖z i‖ ^ 2) = value A := rfl
      have hsumc : (∑ i, ‖centroid (scoreCell2 z i)‖ ^ 2) = value (scoreCell2 z) := rfl
      rw [hsumz, hsumc] at hCS1
      have hprod_le : value A * value (scoreCell2 z) ≤ value A * value A :=
        mul_le_mul_of_nonneg_left hvalscore hvalnn
      have habsB : |(∑ i, ⟪z i, centroid (scoreCell2 z i)⟫)| ≤ value A :=
        abs_le_of_sq_le_sq (hCS1.trans (by
          calc value A * value (scoreCell2 z) ≤ value A * value A := hprod_le
            _ = value A ^ 2 := by ring)) hvalnn
      exact (le_abs_self _).trans habsB
    have hscorege : value A ≤ ∫ x, scoreMax2 z x ∂gaussian (k - 1) := by
      have hself : (∑ j, ⟪z j, centroid (A j)⟫) = value A := by
        show (∑ j, ⟪centroid (A j), centroid (A j)⟫) = value A
        unfold value
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_self_eq_norm_sq]
      have hge : (∑ j, ⟪z j, centroid (A j)⟫) ≤ ∫ x, scoreMax2 z x ∂gaussian (k - 1) := by
        have hpair := pairing_le_score_integral (d := k - 1) (k := k) hpartA z
        exact hpair
      rw [hself] at hge
      exact hge
    have heq : (∫ x, scoreMax2 z x ∂gaussian (k - 1)) = value A := le_antisymm hscorele hscorege
    rw [heq]
    have hsumz : (∑ i, ‖centroid (A i)‖ ^ 2) = value A := rfl
    rw [hsumz]; ring

end HeilmanPropeller

theorem solution (k : ℕ) [NeZero k] :
    (∀ C : ℝ, (∀ (n : ℕ) (B : Fin k → Set (OAI.GaussianPropeller.Space n)), OAI.GaussianPropeller.IsPartition B → OAI.GaussianPropeller.value B ≤ C) →
      ∀ v : Fin k → OAI.GaussianPropeller.Space (k - 1),
        (∫ x, OAI.GaussianPropeller.Reduction.scoreMax v x ∂(OAI.GaussianPropeller.gaussian (k - 1))) ^ 2 ≤ C * ∑ i, ‖v i‖ ^ 2) ∧
    ∀ A : Fin k → Set (OAI.GaussianPropeller.Space (k - 1)), HeilmanPropeller.AchievesCk A →
      (∫ x, OAI.GaussianPropeller.Reduction.scoreMax (fun i => OAI.GaussianPropeller.centroid (A i)) x ∂(OAI.GaussianPropeller.gaussian (k - 1))) ^ 2 =
        OAI.GaussianPropeller.value A * ∑ i, ‖OAI.GaussianPropeller.centroid (A i)‖ ^ 2 := by
  have h := HeilmanPropeller.lemma_2_3_aux k
  have hscore : ∀ (v : Fin k → OAI.GaussianPropeller.Space (k - 1)) (x : OAI.GaussianPropeller.Space (k - 1)),
      OAI.GaussianPropeller.Reduction.scoreMax v x = HeilmanAux.scoreMax2 v x := by
    intro v x
    rfl
  constructor
  · intro C hC v
    have hC' : ∀ (n : ℕ) (B : Fin k → Set (OAI.GaussianPropeller.Space n)),
        OAI.GaussianPropeller.IsPartition B → OAI.GaussianPropeller.value B ≤ C := hC
    have h1 := h.1 C hC' v
    have heq : (∫ x, OAI.GaussianPropeller.Reduction.scoreMax v x ∂(OAI.GaussianPropeller.gaussian (k - 1)))
        = ∫ x, HeilmanAux.scoreMax2 v x ∂(OAI.GaussianPropeller.gaussian (k - 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hscore v x
    rw [heq]
    exact h1
  · intro A hA
    have h2 := h.2 A hA
    have heq : (∫ x, OAI.GaussianPropeller.Reduction.scoreMax (fun i => OAI.GaussianPropeller.centroid (A i)) x ∂(OAI.GaussianPropeller.gaussian (k - 1)))
        = ∫ x, HeilmanAux.scoreMax2 (fun i => OAI.GaussianPropeller.centroid (A i)) x ∂(OAI.GaussianPropeller.gaussian (k - 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hscore _ x
    rw [heq]
    exact h2

