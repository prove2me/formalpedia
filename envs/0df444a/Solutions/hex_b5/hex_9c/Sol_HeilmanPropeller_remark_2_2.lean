-- Prove2me | solution 1 for HeilmanPropeller.remark_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:36.793613+00:00
-- url     : https://prove2.me/submissions/95d7af01-7358-40f6-9856-9dda2fdb9836

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_36.hex_7f.Def_HeilmanPropeller_MaximizesAmong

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

theorem remark_2_2_proved (n N : ℕ) (hn : 1 ≤ n) (hN : 2 ≤ N) (k : ℕ)
    (A : Fin k → Set (Space n))
    (hA : MaximizesAmong N A) (hpos : ∀ i, 0 < gaussian n (A i)) :
    ∀ i, (gaussian n).real (A i) ≤ 1 / 2 := by
  classical
  obtain ⟨hPart, hkN, hmax⟩ := hA
  haveI : NeZero N := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    intro i
    exact absurd i.isLt (by simp)
  have hkpos : 0 < k := hk0
  haveI : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hkpos⟩
  let B : Fin N → Set (Space n) := fun j => if h : j.val < k then A ⟨j.val, h⟩ else ∅
  have hBpart : IsPartition B := by
    constructor
    · intro j
      by_cases hj : j.val < k
      · simp only [B, dif_pos hj]
        exact hPart.1 ⟨j.val, hj⟩
      · simp only [B, dif_neg hj]
        exact MeasurableSet.empty
    · filter_upwards [hPart.2] with x hx
      obtain ⟨i, hi, huniq⟩ := hx
      refine ⟨Fin.castLE hkN i, ?_, ?_⟩
      · show x ∈ B (Fin.castLE hkN i)
        have hlt : (Fin.castLE hkN i).val < k := i.isLt
        simp only [B, dif_pos hlt]
        have hidx : (⟨(Fin.castLE hkN i).val, hlt⟩ : Fin k) = i := Fin.ext rfl
        rw [hidx]
        exact hi
      · intro j hj
        simp only [B] at hj
        by_cases hjk : j.val < k
        · rw [dif_pos hjk] at hj
          have hji : (⟨j.val, hjk⟩ : Fin k) = i := huniq _ hj
          apply Fin.ext
          have := congrArg Fin.val hji
          simp only [Fin.castLE_mk] at this ⊢
          exact this
        · rw [dif_neg hjk] at hj
          exact absurd hj (by simp)
  have hBval0 : ∀ j : Fin N, k ≤ j.val → centroid (B j) = 0 := by
    intro j hj
    have hBj : B j = ∅ := by simp only [B, dif_neg (by omega : ¬ j.val < k)]
    rw [hBj]; simp [centroid]
  have hBvalue : value B = value A := by
    unfold value
    have hterm : ∀ j : Fin N, ‖centroid (B j)‖ ^ 2 =
        (if h : j.val < k then ‖centroid (A ⟨j.val, h⟩)‖ ^ 2 else 0) := by
      intro j
      by_cases hj : j.val < k
      · simp only [B, dif_pos hj]
      · have h0 : centroid (B j) = 0 := hBval0 j (by omega)
        simp [h0, hj]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    have hsub : Finset.univ.image (Fin.castLE hkN) ⊆ (Finset.univ : Finset (Fin N)) :=
      Finset.subset_univ _
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin N)), j ∉ Finset.univ.image (Fin.castLE hkN) →
        (if h : j.val < k then ‖centroid (A ⟨j.val, h⟩)‖ ^ 2 else (0:ℝ)) = 0 := by
      intro j _ hj
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      rw [dif_neg]
      intro hlt
      exact hj ⟨j.val, hlt⟩ rfl
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (fun x _ y _ hxy => Fin.castLE_injective hkN hxy)]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hBopt : ∀ C : Fin N → Set (Space n), IsPartition C → value C ≤ value B := by
    intro C hC
    rw [hBvalue]
    exact hmax C hC
  let z : Fin N → Space n := fun j => centroid (B j)
  have hzsum : ∑ j, z j = 0 := sum_centroid_eq_zero2 hBpart
  -- integral of assigned function
  have hassignInt : Integrable (fun x => ∑ i, (B i).indicator (fun x => ⟪z i, x⟫) x)
      (gaussian n) :=
    integrable_finsetSum _ (fun i _ => (integrable_inner2 n (z i)).indicator (hBpart.1 i))
  have hassignVal : (∫ x, ∑ i, (B i).indicator (fun x => ⟪z i, x⟫) x ∂gaussian n)
      = ∑ j, ⟪z j, centroid (B j)⟫ := by
    rw [integral_finsetSum _ (fun i _ => (integrable_inner2 n (z i)).indicator (hBpart.1 i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hBpart.1 i), integral_inner (integrable_id_restrict2 n (B i))]
    rfl
  -- gap is zero a.e.
  have hgap : (fun x => scoreMax2 z x - ∑ i, (B i).indicator (fun x => ⟪z i, x⟫) x)
      =ᵐ[gaussian n] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ ((integrable_scoreMax2 z).sub hassignInt)).mp
    · simp only [Pi.sub_apply]
      rw [integral_sub (integrable_scoreMax2 z) hassignInt, hassignVal]
      have hscoreCell_val : (∫ x, scoreMax2 z x ∂gaussian n)
          = ∑ i, ⟪z i, centroid (scoreCell2 z i)⟫ := by
        have h1 : (∫ x, scoreMax2 z x ∂gaussian n)
            = ∫ x, ∑ i, (scoreCell2 z i).indicator (fun x => ⟪z i, x⟫) x ∂gaussian n := by
          apply integral_congr_ae
          filter_upwards [] with x
          obtain ⟨i, hi, huniq⟩ := exists_unique_scoreCell2 z x
          rw [Finset.sum_eq_single i]
          · rw [Set.indicator_of_mem hi]; exact (scoreCell_score2 z hi).symm
          · intro j _ hji
            exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
          · simp
        rw [h1, integral_finsetSum _ (fun i _ => (integrable_inner2 n (z i)).indicator
          ((scoreCell_partition2 z).1 i))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_indicator ((scoreCell_partition2 z).1 i),
          integral_inner (integrable_id_restrict2 n _)]
        rfl
      have hscoreCell_le : (∫ x, scoreMax2 z x ∂gaussian n) ≤ value B := by
        rw [hscoreCell_val]
        have hvalscore : value (scoreCell2 z) ≤ value B := hBopt _ (scoreCell_partition2 z)
        have hvalBnn : 0 ≤ value B := Finset.sum_nonneg (fun i _ => sq_nonneg _)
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
        have hsumz : (∑ i, ‖z i‖ ^ 2) = value B := rfl
        have hsumc : (∑ i, ‖centroid (scoreCell2 z i)‖ ^ 2) = value (scoreCell2 z) := rfl
        rw [hsumz, hsumc] at hCS1
        have hprod_le : value B * value (scoreCell2 z) ≤ value B * value B :=
          mul_le_mul_of_nonneg_left hvalscore hvalBnn
        have habsB : |(∑ i, ⟪z i, centroid (scoreCell2 z i)⟫)| ≤ value B :=
          abs_le_of_sq_le_sq (hCS1.trans (by
            calc value B * value (scoreCell2 z) ≤ value B * value B := hprod_le
              _ = value B ^ 2 := by ring)) hvalBnn
        exact (le_abs_self _).trans habsB
      have hle : (∑ j, ⟪z j, centroid (B j)⟫) ≤ ∫ x, scoreMax2 z x ∂gaussian n := by
        rw [← hassignVal]
        apply integral_mono_ae hassignInt (integrable_scoreMax2 z)
        filter_upwards [hBpart.2] with x hx
        obtain ⟨i, hi, huniq⟩ := hx
        rw [Finset.sum_eq_single i]
        · simpa only [Set.indicator_of_mem hi] using le_scoreMax2 z i x
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
        · simp
      have hself : (∑ j, ⟪z j, centroid (B j)⟫) = value B := by
        show (∑ j, ⟪centroid (B j), centroid (B j)⟫) = value B
        unfold value
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_self_eq_norm_sq]
      linarith [hscoreCell_le, hle, hself.le]
    · filter_upwards [hBpart.2] with x hx
      obtain ⟨i, hi, huniq⟩ := hx
      have hsumval : (∑ j, (B j).indicator (fun x => ⟪z j, x⟫) x) = ⟪z i, x⟫ := by
        rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hi _
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj => hji (huniq j hj)) _
        · simp
      simp only [Pi.sub_apply, hsumval]
      exact sub_nonneg.mpr (le_scoreMax2 z i x)
  -- B i ⊆ᵐ closedCell: for a.e. x in B i, z i wins
  have hclosed : ∀ᵐ x ∂gaussian n, ∀ i, x ∈ B i → ∀ l, ⟪z l, x⟫ ≤ ⟪z i, x⟫ := by
    filter_upwards [hgap, hBpart.2] with x hxgap hxpart i hi
    have hfj : (∑ j, (B j).indicator (fun x => ⟪z j, x⟫) x) = ⟪z i, x⟫ := by
      obtain ⟨j0, hj0, huniq⟩ := hxpart
      have hj0i : j0 = i := (huniq i hi).symm
      rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem hi _
      · intro l _ hli
        exact Set.indicator_of_notMem (fun hl => hli ((huniq l hl).trans hj0i)) _
      · simp
    have hscore : ⟪z i, x⟫ = scoreMax2 z x := by
      have h0 : scoreMax2 z x - (∑ j, (B j).indicator (fun x => ⟪z j, x⟫) x) = 0 := hxgap
      rw [hfj] at h0
      linarith [h0]
    intro l
    rw [hscore]
    exact le_scoreMax2 z l x
  -- value B > 0, hence some centroid nonzero
  have hvalBpos : 0 < value B := by
    -- competitor: halfspace split along a unit vector u
    obtain ⟨u, hu⟩ : ∃ u : Space n, ‖u‖ = 1 :=
      ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩,
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _⟩
    haveI : NeZero N := ⟨by omega⟩
    let idx0 : Fin N := ⟨0, by omega⟩
    let idx1 : Fin N := ⟨1, by omega⟩
    have h01 : (idx0 : Fin N) ≠ idx1 := by
      intro h; have := congrArg Fin.val h; simp at this
    let C : Fin N → Set (Space n) := fun j =>
      if j = idx0 then {x | 0 < ⟪u, x⟫} else if j = idx1 then {x | ⟪u, x⟫ ≤ 0} else ∅
    have hCpart : IsPartition C := by
      constructor
      · intro j
        by_cases hj0 : j = idx0
        · simp only [C, hj0, if_pos hj0]
          exact measurableSet_lt measurable_const (by fun_prop)
        · by_cases hj1 : j = idx1
          · simp only [C, hj0, hj1, if_neg hj0, if_pos hj1]
            exact measurableSet_le (by fun_prop) measurable_const
          · simp only [C, hj0, hj1, if_neg hj0, if_neg hj1]
            exact MeasurableSet.empty
      · filter_upwards [] with x
        by_cases hx : 0 < ⟪u, x⟫
        · refine ⟨idx0, by simp [C, hx], ?_⟩
          intro j hj
          by_cases hj0 : j = idx0
          · exact hj0
          · by_cases hj1 : j = idx1
            · subst hj1; simp [C, hj0] at hj; linarith [hj]
            · simp [C, hj0, hj1] at hj
        · push_neg at hx
          refine ⟨idx1, by simp [C, hx, h01.symm], ?_⟩
          intro j hj
          by_cases hj1 : j = idx1
          · exact hj1
          · by_cases hj0 : j = idx0
            · subst hj0; simp [C] at hj; linarith [hj, hx]
            · simp [C, hj0, hj1] at hj
    have hle := hBopt C hCpart
    have hCvalpos : 0 < value C := by
      unfold value
      apply Finset.sum_pos'
      · intro j _
        positivity
      · refine ⟨idx0, Finset.mem_univ _, ?_⟩
        have hcent : centroid (C idx0) ≠ 0 := by
          intro hcent0
          have hCu : C idx0 = {x | 0 < ⟪u, x⟫} := by simp [C]
          have hint_pos : 0 < ∫ x in C idx0, ⟪u, x⟫ ∂gaussian n := by
            rw [hCu]
            rw [setIntegral_pos_iff_support_of_nonneg_ae]
            · have hmeas_pos : 0 < gaussian n ((Function.support (fun x : Space n => ⟪u, x⟫)) ∩ {x | 0 < ⟪u, x⟫}) := by
                have hsupp : Function.support (fun x : Space n => ⟪u, x⟫) ∩ {x | 0 < ⟪u, x⟫}
                    = {x | 0 < ⟪u, x⟫} := by
                  ext x
                  simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_setOf_eq]
                  constructor
                  · rintro ⟨-, h⟩; exact h
                  · intro h; exact ⟨ne_of_gt h, h⟩
                rw [hsupp]
                have hmap := congrFun (congrArg DFunLike.coe (map_unit_inner_gaussian2 u hu)) (Set.Ioi 0)
                rw [Measure.map_apply (by fun_prop) measurableSet_Ioi] at hmap
                have hpos_real : (0:ℝ≥0∞) < (gaussianReal 0 1) (Set.Ioi 0) := by
                  by_contra hzero
                  push_neg at hzero
                  have h0 : (gaussianReal 0 1) (Set.Ioi 0) = 0 := le_antisymm hzero (bot_le)
                  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
                    gaussianReal_absolutelyContinuous' (μ := (0:ℝ)) (v := (1:NNReal)) (by norm_num)
                  have hvol : volume (Set.Ioi (0:ℝ)) = 0 := hac h0
                  simp [Real.volume_Ioi] at hvol
                have hpre : (fun x : Space n => ⟪u, x⟫) ⁻¹' Set.Ioi 0 = {x | 0 < ⟪u, x⟫} := rfl
                rw [← hmap] at hpos_real
                exact hpos_real
              exact hmeas_pos
            · filter_upwards [ae_restrict_mem (s := {x : Space n | 0 < ⟪u, x⟫})
                (measurableSet_lt measurable_const (by fun_prop))] with x hx
              exact le_of_lt hx
            · exact (integrable_inner2 n u).integrableOn
          have hinner : ⟪u, centroid (C idx0)⟫ = ∫ x in C idx0, ⟪u, x⟫ ∂gaussian n := by
            unfold centroid
            exact (integral_inner (integrable_id_restrict2 n (C idx0)) u).symm
          rw [hcent0] at hinner
          simp at hinner
          linarith [hint_pos, hinner.le]
        exact pow_pos (norm_pos_iff.mpr hcent) 2
    linarith [hle, hCvalpos]
  obtain ⟨j', hj'⟩ : ∃ j', z j' ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : value B = 0 := by
      unfold value
      apply Finset.sum_eq_zero
      intro j _
      have hz0 : centroid (B j) = 0 := hall j
      simp [hz0]
    linarith [hvalBpos, this.le]
  -- halfspace measure
  haveI : IsFiniteMeasure (gaussian n) :=
    inferInstanceAs (IsFiniteMeasure (stdGaussian (Space n)))
  have hhalf : ∀ w : Space n, w ≠ 0 →
      ((gaussian n) {x | ⟪w, x⟫ ≤ 0}).toReal = 1 / 2 := by
    intro w hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set e : Space n := ‖w‖⁻¹ • w with he_def
    have he : ‖e‖ = 1 := by
      rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
        inv_mul_cancel₀ (ne_of_gt hwpos)]
    have hset : {x : Space n | ⟪w, x⟫ ≤ 0} = {x | ⟪e, x⟫ ≤ 0} := by
      ext x
      simp only [Set.mem_setOf_eq, he_def, real_inner_smul_left]
      constructor
      · intro h
        have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwpos.le) h
        exact this
      · intro h
        have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwpos) h
        have hc : ‖w‖ * (‖w‖⁻¹ * ⟪w, x⟫) = ⟪w, x⟫ := by
          field_simp
        rw [hc] at h2
        exact h2
    rw [hset]
    have hmap := congrFun (congrArg DFunLike.coe (map_unit_inner_gaussian2 e he)) (Set.Iic 0)
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic] at hmap
    have hpre : (fun x : Space n => ⟪e, x⟫) ⁻¹' Set.Iic 0 = {x | ⟪e, x⟫ ≤ 0} := rfl
    rw [hpre] at hmap
    show ((stdGaussian (Space n)) {x | ⟪e, x⟫ ≤ 0}).toReal = 1 / 2
    rw [hmap]
    exact gaussianReal_Iic_zero_half
  have hhyper : ∀ w : Space n, w ≠ 0 → (gaussian n) {x | ⟪w, x⟫ = 0} = 0 := by
    intro w hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set e : Space n := ‖w‖⁻¹ • w with he_def
    have he : ‖e‖ = 1 := by
      rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
        inv_mul_cancel₀ (ne_of_gt hwpos)]
    have hset : {x : Space n | ⟪w, x⟫ = 0} = {x | ⟪e, x⟫ = 0} := by
      ext x
      simp only [Set.mem_setOf_eq, he_def, real_inner_smul_left]
      constructor
      · intro h; rw [h, mul_zero]
      · intro h
        have hinv : (‖w‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (ne_of_gt hwpos)
        exact (mul_eq_zero.mp h).resolve_left hinv
    rw [hset]
    have hmap := congrFun (congrArg DFunLike.coe (map_unit_inner_gaussian2 e he)) {0}
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at hmap
    have hpre : (fun x : Space n => ⟪e, x⟫) ⁻¹' {0} = {x | ⟪e, x⟫ = 0} := rfl
    rw [hpre] at hmap
    haveI : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    show (stdGaussian (Space n)) {x | ⟪e, x⟫ = 0} = 0
    rw [hmap]
    exact measure_singleton 0
  -- conclude per cell
  intro i
  have hBi : B (Fin.castLE hkN i) = A i := by
    have hlt : (Fin.castLE hkN i).val < k := i.isLt
    simp only [B, dif_pos hlt]
    congr 1
  have hposB : 0 < gaussian n (B (Fin.castLE hkN i)) := by
    rw [hBi]; exact hpos i
  set j : Fin N := Fin.castLE hkN i with hj_def
  by_cases hzj : z j = 0
  · -- Bj ⊆ᵐ {⟪z j', x⟫ ≤ 0} via winning and z j = 0
    have hae : B j ≤ᵐ[gaussian n] {x | ⟪z j', x⟫ ≤ 0} := by
      rw [ae_le_set]
      have hgood : ∀ᵐ x ∂gaussian n, x ∈ B j → ⟪z j', x⟫ ≤ 0 := by
        filter_upwards [hclosed] with x hxclosed hxB
        have hle := hxclosed j hxB j'
        rw [hzj] at hle
        simpa using hle
      have hcontra : ∀ᵐ x ∂gaussian n, x ∉ B j \ {x | ⟪z j', x⟫ ≤ 0} := by
        filter_upwards [hgood] with x hx hxmem
        exact hxmem.2 (hx hxmem.1)
      rw [ae_iff] at hcontra
      have hseteq : {a | ¬a ∉ B j \ {x | ⟪z j', x⟫ ≤ 0}} = B j \ {x | ⟪z j', x⟫ ≤ 0} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_diff, not_not]
      rw [hseteq] at hcontra
      exact hcontra
    have hle := measure_mono_ae hae
    haveI : IsFiniteMeasure (gaussian n) :=
      inferInstanceAs (IsFiniteMeasure (stdGaussian (Space n)))
    have hfin : (gaussian n) {x | ⟪z j', x⟫ ≤ 0} ≠ ⊤ := measure_ne_top _ _
    have htoReal := ENNReal.toReal_mono hfin hle
    rw [hhalf (z j') hj'] at htoReal
    have hgoal : (gaussian n).real (A i) = ((gaussian n) (B j)).toReal := by
      rw [measureReal_def, hBi]
    rw [hgoal]
    exact htoReal
  · -- halfspace bound
    have hae : B j ≤ᵐ[gaussian n] {x | 0 ≤ ⟪z j, x⟫} := by
      rw [ae_le_set]
      have hnull : gaussian n (B j \ {x | 0 ≤ ⟪z j, x⟫}) = 0 := by
        have hmeas : MeasurableSet (B j) := hBpart.1 j
        have hsub : B j \ {x | 0 ≤ ⟪z j, x⟫} ⊆ {x | x ∈ B j ∧ ¬ (0 ≤ ⟪z j, x⟫)} := fun x hx => ⟨hx.1, hx.2⟩
        have hEq : {x | x ∈ B j ∧ ¬ (0 ≤ ⟪z j, x⟫)} = (B j) ∩ {x | ¬ (0 ≤ ⟪z j, x⟫)} := rfl
        have hgood : ∀ᵐ x ∂gaussian n, x ∈ B j → 0 ≤ ⟪z j, x⟫ := by
          filter_upwards [hclosed] with x hxclosed hxB
          have hle := hxclosed j hxB
          have hsum0 : (∑ l, ⟪z l, x⟫) = 0 := by
            rw [← sum_inner, hzsum, inner_zero_left]
          have hNpos := (Finset.card_univ (α := Fin N))
          by_contra hneg
          push_neg at hneg
          have hlt : ∀ l, ⟪z l, x⟫ < ⟪z j, x⟫ ∨ ⟪z l, x⟫ = ⟪z j, x⟫ := fun l =>
            (hle l).lt_or_eq
          -- sum < N * ⟪z j,x⟫ < 0 unless all equal; all equal gives sum = N⟪z j,x⟫ < 0 anyway
          have hsumle : (∑ l, ⟪z l, x⟫) ≤ ∑ l : Fin N, ⟪z j, x⟫ :=
            Finset.sum_le_sum fun l _ => hle l
          rw [hsum0] at hsumle
          simp [Finset.sum_const, Finset.card_univ] at hsumle
          have hNn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          nlinarith [hneg, hsumle, hNn]
        have : (∀ᵐ x ∂gaussian n, x ∉ B j \ {x | 0 ≤ ⟪z j, x⟫}) := by
          filter_upwards [hgood] with x hx hxmem
          exact hxmem.2 (hx hxmem.1)
        rw [ae_iff] at this
        have hseteq : {a | ¬a ∉ B j \ {x | 0 ≤ ⟪z j, x⟫}} = B j \ {x | 0 ≤ ⟪z j, x⟫} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_diff, not_not]
        rw [hseteq] at this
        exact this
      exact hnull
    have hneghalf : {x : Space n | 0 ≤ ⟪z j, x⟫} = {x | ⟪-z j, x⟫ ≤ 0} := by
      ext x; simp [inner_neg_left]
    have hle := measure_mono_ae hae
    rw [hneghalf] at hle
    have hfin : (gaussian n) {x | ⟪-z j, x⟫ ≤ 0} ≠ ⊤ := measure_ne_top _ _
    have htoReal := ENNReal.toReal_mono hfin hle
    rw [hhalf (-z j) (neg_ne_zero.mpr hzj)] at htoReal
    have hgoal : (gaussian n).real (A i) = ((gaussian n) (B j)).toReal := by
      unfold Measure.real
      rw [hBi]
    rw [hgoal]
    exact htoReal


theorem remark_2_2 (n N : ℕ) (hn : 1 ≤ n) (hN : 2 ≤ N) (k : ℕ)
    (A : Fin k → Set (Space n))
    (hA : MaximizesAmong N A) (hpos : ∀ i, 0 < gaussian n (A i)) :
    ∀ i, (gaussian n).real (A i) ≤ 1 / 2 :=
  remark_2_2_proved n N hn hN k A hA hpos

end HeilmanPropeller

theorem solution (n N : ℕ) (hn : 1 ≤ n) (hN : 2 ≤ N) (k : ℕ)
    (A : Fin k → Set (OAI.GaussianPropeller.Space n))
    (hA : HeilmanPropeller.MaximizesAmong N A) (hpos : ∀ i, 0 < OAI.GaussianPropeller.gaussian n (A i)) :
    ∀ i, (OAI.GaussianPropeller.gaussian n).real (A i) ≤ 1 / 2 :=
  HeilmanPropeller.remark_2_2 n N hn hN k A hA hpos

#print axioms solution

