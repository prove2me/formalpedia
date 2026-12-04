-- Prove2me | solution 1 for WarrantyMatch.conditional_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T22:22:14.346067+00:00
-- url     : https://prove2.me/submissions/79bf5f7e-a7b1-47fa-b892-d293434e7fc1

import Mathlib
import Definitions.hex_60.hex_bf.Def_WarrantyMatch_Model
import Theorems.hex_8c.hex_52.Thm_WarrantyMatch_lemma_EC_1
import Theorems.hex_8a.hex_ba.Thm_WarrantyMatch_eq_EC_3
import Theorems.hex_b6.hex_a0.Thm_WarrantyMatch_moment_identity

open MeasureTheory ProbabilityTheory Finset WarrantyMatch

private lemma ennreal_tsum_zero_add (f : ℕ → ENNReal) :
    ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun n => f 0 + ∑ k ∈ range n, f (k + 1)) N
  · refine iSup_le fun N => ?_
    refine le_iSup_of_le (N + 1) ?_
    rw [Finset.sum_range_succ', add_comm]

private lemma geom_measure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hZ : IsGeomTrials P Z q) :
    P {ω | Z ω = 0} = 0 := by
  have hr0 : 0 ≤ 1 - q := by linarith
  have hr1 : 1 - q < 1 := by linarith
  have hsum_real : HasSum (fun k : ℕ => (1 - q) ^ k * q) 1 := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_right q
    have hval : (1 - (1 - q))⁻¹ * q = 1 := by
      have : 1 - (1 - q) = q := by ring
      rw [this, inv_mul_cancel₀ hq0.ne']
    rwa [hval] at h
  have hsum_enn : ∑' k : ℕ, P {ω | Z ω = k + 1} = 1 := by
    have hterm : ∀ k : ℕ, P {ω | Z ω = k + 1} = ENNReal.ofReal ((1 - q) ^ k * q) := by
      intro k
      rw [← hZ.2 k, ENNReal.ofReal_toReal (measure_ne_top P _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real.summable,
        hsum_real.tsum_eq, ENNReal.ofReal_one]
  have hunion : (Set.univ : Set Ω) = ⋃ n : ℕ, {ω | Z ω = n} := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | Z ω = n}) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hmn (h1.symm.trans h2)
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | Z ω = n} := fun n =>
    hZ.1 (measurableSet_singleton n)
  have htot : ∑' n : ℕ, P {ω | Z ω = n} = 1 := by
    rw [← measure_iUnion hdisj hmeas, ← hunion, measure_univ]
  rw [ennreal_tsum_zero_add, hsum_enn] at htot
  have h0 : P {ω | Z ω = 0} + 1 = 0 + 1 := by simpa using htot
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h0

private def clampDate (t : ℤ) (Tw : ℕ) (x : ℤ) : ℕ :=
  (min (max x t) (t + (Tw : ℤ)) - t + 1).toNat

private lemma clampDate_mem_Icc (t : ℤ) (Tw : ℕ) (x : ℤ) :
    clampDate t Tw x ∈ Icc 1 (Tw + 1) := by
  simp only [clampDate, mem_Icc]
  have h1 : t ≤ min (max x t) (t + (Tw : ℤ)) := le_min (le_max_right x t) (by omega)
  have h2 : min (max x t) (t + (Tw : ℤ)) ≤ t + (Tw : ℤ) := min_le_right _ _
  omega

private lemma clampDate_cast (t : ℤ) (Tw : ℕ) (x : ℤ) :
    (clampDate t Tw x : ℤ) = min (max x t) (t + (Tw : ℤ)) - t + 1 := by
  have h1 : t ≤ min (max x t) (t + (Tw : ℤ)) := le_min (le_max_right x t) (by omega)
  unfold clampDate
  omega

private lemma clampDate_le_iff (t : ℤ) (Tw : ℕ) (x : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Tw) :
    clampDate t Tw x ≤ k ↔ x ≤ t + (k : ℤ) - 1 := by
  have hcast := clampDate_cast t Tw x
  constructor
  · intro h
    have hle : min (max x t) (t + (Tw : ℤ)) ≤ t + (k : ℤ) - 1 := by omega
    have hlt : t + (k : ℤ) - 1 < t + (Tw : ℤ) := by omega
    have hmax : max x t ≤ t + (k : ℤ) - 1 := by
      rcases min_cases (max x t) (t + (Tw : ℤ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · omega
      · omega
    exact le_trans (le_max_left x t) hmax
  · intro h
    have hmax : max x t ≤ t + (k : ℤ) - 1 := max_le h (by omega)
    have hmin : min (max x t) (t + (Tw : ℤ)) ≤ t + (k : ℤ) - 1 := le_trans (min_le_left _ _) hmax
    omega

private lemma f_clampDate_eq {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0)
    (t : ℤ) (Tw : ℕ) {x y : ℤ} (hx : x ≤ t + (Tw : ℤ)) (hy : y ≤ t + (Tw : ℤ)) :
    f (((x - max y t : ℤ) : ℝ)) = f ((clampDate t Tw x : ℝ) - (clampDate t Tw y : ℝ)) := by
  have hcx : (clampDate t Tw x : ℤ) = max x t - t + 1 := by
    rw [clampDate_cast, min_eq_left (max_le hx (by omega))]
  have hcy : (clampDate t Tw y : ℤ) = max y t - t + 1 := by
    rw [clampDate_cast, min_eq_left (max_le hy (by omega))]
  have hdiff : (clampDate t Tw x : ℝ) - (clampDate t Tw y : ℝ) =
      (((max x t - max y t : ℤ) : ℝ)) := by
    have hz : ((clampDate t Tw x : ℤ) - (clampDate t Tw y : ℤ)) = max x t - max y t := by omega
    exact_mod_cast hz
  rw [hdiff]
  by_cases hxt : t ≤ x
  · rw [max_eq_left hxt]
  · push Not at hxt
    have h1 : (((x - max y t : ℤ) : ℝ)) ≤ 0 := by
      have : x - max y t ≤ 0 := by
        have := le_max_right y t
        omega
      exact_mod_cast this
    have h2 : (((max x t - max y t : ℤ) : ℝ)) ≤ 0 := by
      have : max x t - max y t ≤ 0 := by
        rw [max_eq_right hxt.le]
        have := le_max_right y t
        omega
      exact_mod_cast this
    rw [hf0 _ h1, hf0 _ h2]

private lemma fixed_z_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : ℤ → Ω → ℤ) (f : ℝ → ℝ) (ε : ℝ) (Tw l : ℕ) (t : ℤ)
    (hconv : ConvexOn ℝ Set.univ f) (hmono : Monotone f) (hf0 : ∀ x ≤ 0, f x = 0)
    (hD : Admissible P D ε Tw t) (z : ℕ) (hz : 1 ≤ z) :
    ∫ ω, f (((D t ω - max (D (t - (l : ℤ) - (z : ℤ)) ω) t : ℤ) : ℝ)) ∂P ≤
      (1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ) := by
  set u : ℤ := t - (l : ℤ) - (z : ℤ)
  have hut : u < t := by omega
  have hule : u ≤ t := hut.le
  set m : ℕ := Tw + 1
  set X : Ω → ℕ := fun ω => clampDate t Tw (D t ω)
  set Y : Ω → ℕ := fun ω => clampDate t Tw (D u ω)
  have hXmeas : Measurable X := (measurable_of_countable (clampDate t Tw)).comp (hD.measurable t le_rfl)
  have hYmeas : Measurable Y := (measurable_of_countable (clampDate t Tw)).comp (hD.measurable u hule)
  have hε0 : 0 ≤ ε := by
    have := hD.drift (t - 1) (by omega) 0
    exact le_trans (abs_nonneg _) this
  -- Independence of X and Y
  have hne : (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t) ≠ ⟨u, Set.mem_Iic.mpr hule⟩ := by
    intro h
    have : t = u := congrArg Subtype.val h
    omega
  have hind_D : IndepFun (D t) (D u) P := hD.indep.indepFun hne
  have hind_XY : IndepFun X Y P :=
    hind_D.comp (measurable_of_countable (clampDate t Tw)) (measurable_of_countable (clampDate t Tw))
  -- A.e. equality with clamped variables
  have hae : (fun ω => f (((D t ω - max (D u ω) t : ℤ) : ℝ))) =ᵐ[P]
      (fun ω => f ((X ω : ℝ) - (Y ω : ℝ))) := by
    filter_upwards [hD.support t le_rfl, hD.support u hule] with ω hx hy
    exact f_clampDate_eq hf0 t Tw hx hy
  rw [integral_congr_ae hae]
  -- Express integral as double sum over Icc 1 m
  set p : ℕ → ℝ := fun j => (P {ω | X ω = j}).toReal
  set q : ℕ → ℝ := fun i => (P {ω | Y ω = i}).toReal
  have hdouble :
      ∫ ω, f ((X ω : ℝ) - (Y ω : ℝ)) ∂P =
        ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i) := by
    have hunion : (Set.univ : Set Ω) =
        ⋃ j ∈ Icc 1 m, ⋃ i ∈ Icc 1 m, ({ω | Y ω = i} ∩ {ω | X ω = j}) := by
      ext ω
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, true_iff]
      exact ⟨X ω, clampDate_mem_Icc t Tw (D t ω), Y ω, clampDate_mem_Icc t Tw (D u ω), rfl, rfl⟩
    have hmeas_cell : ∀ j i : ℕ, MeasurableSet ({ω | Y ω = i} ∩ {ω | X ω = j}) := fun j i =>
      (hYmeas (measurableSet_singleton i)).inter (hXmeas (measurableSet_singleton j))
    have hint_fXY : Integrable (fun ω => f ((X ω : ℝ) - (Y ω : ℝ))) P := by
      have hmeas_fn : Measurable (fun ω => f ((X ω : ℝ) - (Y ω : ℝ))) := by
        have hpair : Measurable (fun ω => (X ω, Y ω)) := hXmeas.prodMk hYmeas
        exact (measurable_of_countable (fun ab : ℕ × ℕ => f ((ab.1 : ℝ) - ab.2))).comp hpair
      have hbd : ∀ ω, ‖f ((X ω : ℝ) - (Y ω : ℝ))‖ ≤ max (f (Tw : ℝ)) 0 := by
        intro ω
        have hXmem := clampDate_mem_Icc t Tw (D t ω)
        have hYmem := clampDate_mem_Icc t Tw (D u ω)
        have hXle : (X ω : ℝ) ≤ (Tw : ℝ) + 1 := by exact_mod_cast (mem_Icc.mp hXmem).2
        have hYge : (1 : ℝ) ≤ (Y ω : ℝ) := by exact_mod_cast (mem_Icc.mp hYmem).1
        have hnonneg : 0 ≤ f ((X ω : ℝ) - (Y ω : ℝ)) := by
          by_cases h : (X ω : ℝ) - (Y ω : ℝ) ≤ 0
          · rw [hf0 _ h]
          · push Not at h; rw [← hf0 0 le_rfl]; exact hmono h.le
        rw [Real.norm_of_nonneg hnonneg]
        exact le_trans (hmono (by linarith)) (le_max_left _ _)
      exact Integrable.of_bound hmeas_fn.aestronglyMeasurable (max (f (Tw : ℝ)) 0)
        (Filter.Eventually.of_forall hbd)
    rw [← setIntegral_univ, hunion]
    have hdisj_outer : Set.PairwiseDisjoint (Icc 1 m : Set ℕ)
        (fun j => ⋃ i ∈ Icc 1 m, ({ω | Y ω = i} ∩ {ω | X ω = j})) := by
      intro j1 _ j2 _ hne12
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with ⟨_, _, _, hXj1⟩
      rcases h2 with ⟨_, _, _, hXj2⟩
      exact hne12 (hXj1.symm.trans hXj2)
    have hmeas_outer : ∀ j ∈ Icc 1 m,
        MeasurableSet (⋃ i ∈ Icc 1 m, ({ω | Y ω = i} ∩ {ω | X ω = j})) := fun j _ =>
      MeasurableSet.biUnion (Finset.countable_toSet (Icc 1 m)) (fun i _ => hmeas_cell j i)
    rw [integral_biUnion_finset (Icc 1 m) hmeas_outer
          hdisj_outer (fun j _ => hint_fXY.integrableOn)]
    apply sum_congr rfl
    intro j _
    have hdisj_inner : Set.PairwiseDisjoint (Icc 1 m : Set ℕ)
        (fun i => ({ω | Y ω = i} ∩ {ω | X ω = j})) := by
      intro i1 _ i2 _ hne12
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne12 (h1.1.symm.trans h2.1)
    rw [integral_biUnion_finset (Icc 1 m) (fun i _ => hmeas_cell j i)
          hdisj_inner (fun i _ => hint_fXY.integrableOn)]
    apply sum_congr rfl
    intro i _
    have hconst : Set.EqOn (fun ω => f ((X ω : ℝ) - (Y ω : ℝ))) (fun _ => f ((j : ℝ) - i))
        ({ω | Y ω = i} ∩ {ω | X ω = j}) := by
      intro ω ⟨hYi, hXj⟩
      simp only [Set.mem_ofPred_eq] at hYi hXj
      dsimp only
      rw [hXj, hYi]
    rw [setIntegral_congr_fun (hmeas_cell j i) hconst, setIntegral_const, smul_eq_mul]
    have hinter : P ({ω | Y ω = i} ∩ {ω | X ω = j}) = P {ω | Y ω = i} * P {ω | X ω = j} := by
      have hsym : IndepFun Y X P := hind_XY.symm
      simpa [Set.preimage, Set.mem_singleton_iff] using
        hsym.measure_inter_preimage_eq_mul {i} {j}
          (measurableSet_singleton i) (measurableSet_singleton j)
    rw [Measure.real, hinter, ENNReal.toReal_mul]
  rw [hdouble]
  -- Verify hypotheses of lemma_EC_1
  have hp_nonneg : ∀ i ∈ Icc 1 m, 0 ≤ p i := fun _ _ => ENNReal.toReal_nonneg
  have hq_nonneg : ∀ i ∈ Icc 1 m, 0 ≤ q i := fun _ _ => ENNReal.toReal_nonneg
  have hp_sum_k : ∀ k ∈ Icc 1 m, ∑ i ∈ Icc 1 k, p i = (P {ω | X ω ≤ k}).toReal := by
    intro k hk
    have hdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) (fun i => {ω | X ω = i}) := by
      intro i1 _ i2 _ hne12
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne12 (h1.symm.trans h2)
    have hunion : {ω | X ω ≤ k} = ⋃ i ∈ Icc 1 k, {ω | X ω = i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc]
      have hX1 : 1 ≤ X ω := (mem_Icc.mp (clampDate_mem_Icc t Tw (D t ω))).1
      constructor
      · intro h; exact ⟨X ω, ⟨hX1, h⟩, rfl⟩
      · rintro ⟨i, ⟨_, hik⟩, rfl⟩; exact hik
    rw [hunion, measure_biUnion_finset hdisj (fun i _ => hXmeas (measurableSet_singleton i)),
        ENNReal.toReal_sum (fun i _ => measure_ne_top P _)]
  have hq_sum_k : ∀ k ∈ Icc 1 m, ∑ i ∈ Icc 1 k, q i = (P {ω | Y ω ≤ k}).toReal := by
    intro k hk
    have hdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) (fun i => {ω | Y ω = i}) := by
      intro i1 _ i2 _ hne12
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne12 (h1.symm.trans h2)
    have hunion : {ω | Y ω ≤ k} = ⋃ i ∈ Icc 1 k, {ω | Y ω = i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc]
      have hY1 : 1 ≤ Y ω := (mem_Icc.mp (clampDate_mem_Icc t Tw (D u ω))).1
      constructor
      · intro h; exact ⟨Y ω, ⟨hY1, h⟩, rfl⟩
      · rintro ⟨i, ⟨_, hik⟩, rfl⟩; exact hik
    rw [hunion, measure_biUnion_finset hdisj (fun i _ => hYmeas (measurableSet_singleton i)),
        ENNReal.toReal_sum (fun i _ => measure_ne_top P _)]
  have hpsum : ∑ i ∈ Icc 1 m, p i = 1 := by
    rw [hp_sum_k m (mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    have : {ω | X ω ≤ m} = Set.univ := by
      ext ω; exact iff_true_intro (mem_Icc.mp (clampDate_mem_Icc t Tw (D t ω))).2
    rw [this, measure_univ, ENNReal.toReal_one]
  have hqsum : ∑ i ∈ Icc 1 m, q i = 1 := by
    rw [hq_sum_k m (mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    have : {ω | Y ω ≤ m} = Set.univ := by
      ext ω; exact iff_true_intro (mem_Icc.mp (clampDate_mem_Icc t Tw (D u ω))).2
    rw [this, measure_univ, ENNReal.toReal_one]
  have hks : ∀ k ∈ Icc 1 m,
      |∑ i ∈ Icc 1 k, p i - ∑ i ∈ Icc 1 k, q i| ≤ ((l : ℝ) + (z : ℝ)) * ε := by
    intro k hk
    by_cases hkm : k = m
    · subst hkm
      rw [hpsum, hqsum, sub_self, abs_zero]
      positivity
    · have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hk2 : k ≤ Tw := by
        have := (mem_Icc.mp hk).2
        omega
      rw [hp_sum_k k hk, hq_sum_k k hk]
      have hXeq : {ω | X ω ≤ k} = {ω | D t ω ≤ t + (k : ℤ) - 1} := by
        ext ω; exact clampDate_le_iff t Tw (D t ω) hk1 hk2
      have hYeq : {ω | Y ω ≤ k} = {ω | D u ω ≤ t + (k : ℤ) - 1} := by
        ext ω; exact clampDate_le_iff t Tw (D u ω) hk1 hk2
      rw [hXeq, hYeq]
      exact WarrantyMatch.eq_EC_3 P D ε t l hD.drift z (t + (k : ℤ) - 1)
  have hmain := (WarrantyMatch.lemma_EC_1 m (by omega) f hconv hmono hf0).1
    (((l : ℝ) + (z : ℝ)) * ε) p q hp_nonneg hq_nonneg hpsum hqsum hks
  have hm_cast : (m : ℝ) - 1 = (Tw : ℝ) := by
    dsimp [m]; push_cast; ring
  rwa [hm_cast] at hmain

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℤ → Ω → ℤ) (Z : Ω → ℕ) (f : ℝ → ℝ) (ε d y : ℝ) (Tw l : ℕ) (t : ℤ)
    (hd : 0 < d) (hy : 0 ≤ y)
    (hconv : ConvexOn ℝ Set.univ f) (hmono : Monotone f) (hf0 : ∀ x ≤ 0, f x = 0)
    (hD : Admissible P D ε Tw t) (hZ : IsGeomTrials P Z (d / (y + d)))
    (hind : IndepFun Z (fun ω (u : Set.Iic t) => D u ω) P) :
    Integrable (fun ω => (1 + ((l : ℝ) + Z ω) * ε) ^ 2) P ∧
    ∫ ω, f (((D t ω - max (D (t - l - Z ω) ω) t : ℤ) : ℝ)) ∂P ≤
      (∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P) / 4 * f (Tw : ℝ) := by
  have hmom := WarrantyMatch.moment_identity P Z d y ε l hd hy hZ
  have hintZ : Integrable (fun ω => (Z ω : ℝ)) P := hmom.1
  have hintZ2 : Integrable (fun ω => (Z ω : ℝ) ^ 2) P := hmom.2.1
  have hexp : (fun ω => (1 + ((l : ℝ) + Z ω) * ε) ^ 2) =
      fun ω => (1 + (l : ℝ) * ε) ^ 2 + (2 * (1 + (l : ℝ) * ε) * ε) * (Z ω : ℝ) +
        ε ^ 2 * (Z ω : ℝ) ^ 2 := by
    ext ω; ring
  have hintQ : Integrable (fun ω => (1 + ((l : ℝ) + Z ω) * ε) ^ 2) P := by
    rw [hexp]
    exact ((integrable_const _).add (hintZ.const_mul _)).add (hintZ2.const_mul _)
  refine ⟨hintQ, ?_⟩
  have hyd : 0 < y + d := by linarith
  have hq0 : 0 < d / (y + d) := div_pos hd hyd
  have hq1 : d / (y + d) ≤ 1 := (div_le_one hyd).mpr (by linarith)
  have hZ0 : P {ω | Z ω = 0} = 0 := geom_measure_zero P hq0 hq1 hZ
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [hf0 x hx]
    · push Not at hx; rw [← hf0 0 le_rfl]; exact hmono hx.le
  -- Measurability of the LHS integrand
  have hmeas_DZ : Measurable (fun ω => D (t - (l : ℤ) - (Z ω : ℤ)) ω) := by
    intro s _
    have hpre : (fun ω => D (t - (l : ℤ) - (Z ω : ℤ)) ω) ⁻¹' s =
        ⋃ z : ℕ, ({ω | Z ω = z} ∩ D (t - (l : ℤ) - (z : ℤ)) ⁻¹' s) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨Z ω, rfl, h⟩
      · rintro ⟨z, rfl, h⟩; exact h
    rw [hpre]
    refine MeasurableSet.iUnion fun z => ?_
    exact (hZ.1 (measurableSet_singleton z)).inter
      ((hD.measurable (t - (l : ℤ) - (z : ℤ)) (by omega)) (MeasurableSet.of_discrete))
  let g : Ω → ℝ := fun ω => f (((D t ω - max (D (t - (l : ℤ) - (Z ω : ℤ)) ω) t : ℤ) : ℝ))
  have hmeas_g : Measurable g := by
    have hpair : Measurable (fun ω => (D t ω, D (t - (l : ℤ) - (Z ω : ℤ)) ω)) :=
      (hD.measurable t le_rfl).prodMk hmeas_DZ
    exact (measurable_of_countable (fun p : ℤ × ℤ => f (((p.1 - max p.2 t : ℤ) : ℝ)))).comp hpair
  let R : Ω → ℝ := fun ω => (1 + ((l : ℝ) + Z ω) * ε) ^ 2 / 4 * f (Tw : ℝ)
  have hR_nonneg : ∀ ω, 0 ≤ R ω := fun ω => by
    dsimp [R]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hf_nonneg _)
  have hintR : Integrable R P := (hintQ.div_const 4).mul_const (f (Tw : ℝ))
  -- Compare lintegrals piece by piece over {Z = n}
  have hunion : (Set.univ : Set Ω) = ⋃ n : ℕ, {ω | Z ω = n} := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | Z ω = n}) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hmn (h1.symm.trans h2)
  have hmeas_Z : ∀ n : ℕ, MeasurableSet {ω | Z ω = n} := fun n =>
    hZ.1 (measurableSet_singleton n)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (R ω) ∂P := by
    rw [← setLIntegral_univ (f := fun ω => ENNReal.ofReal (g ω)),
        ← setLIntegral_univ (f := fun ω => ENNReal.ofReal (R ω)),
        hunion, lintegral_iUnion hmeas_Z hdisj, lintegral_iUnion hmeas_Z hdisj]
    refine ENNReal.tsum_le_tsum fun n => ?_
    cases n with
    | zero =>
      rw [setLIntegral_measure_zero _ _ hZ0, setLIntegral_measure_zero _ _ hZ0]
    | succ k =>
    set z : ℕ := k + 1
    set u : ℤ := t - (l : ℤ) - (z : ℤ)
    have hule : u ≤ t := by omega
    let hz_fn : Ω → ℝ := fun ω => f (((D t ω - max (D u ω) t : ℤ) : ℝ))
    have hmeas_hz : Measurable hz_fn := by
      have hpair : Measurable (fun ω => (D t ω, D u ω)) :=
        (hD.measurable t le_rfl).prodMk (hD.measurable u hule)
      exact (measurable_of_countable (fun p : ℤ × ℤ => f (((p.1 - max p.2 t : ℤ) : ℝ)))).comp hpair
    have hint_hz : Integrable hz_fn P := by
      refine Integrable.of_bound hmeas_hz.aestronglyMeasurable (f (Tw : ℝ)) ?_
      filter_upwards [hD.support t le_rfl] with ω hxt
      rw [Real.norm_of_nonneg (hf_nonneg _)]
      have hle : (((D t ω - max (D u ω) t : ℤ) : ℝ)) ≤ (Tw : ℝ) := by
        have : D t ω - max (D u ω) t ≤ (Tw : ℤ) := by
          have := le_max_right (D u ω) t
          omega
        exact_mod_cast this
      exact hmono hle
    -- Rewrite LHS piece using hz_fn and independence from {Z = z}
    have hpiece_g : ∫⁻ ω in {ω | Z ω = z}, ENNReal.ofReal (g ω) ∂P =
        ∫⁻ ω in {ω | Z ω = z}, ENNReal.ofReal (hz_fn ω) ∂P := by
      apply setLIntegral_congr_fun (hmeas_Z z)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      simp only [g, hz_fn, u, hω]
    have hpiece_R : ∫⁻ ω in {ω | Z ω = z}, ENNReal.ofReal (R ω) ∂P =
        ENNReal.ofReal ((1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ)) * P {ω | Z ω = z} := by
      have hconst : ∀ ω ∈ {ω | Z ω = z},
          ENNReal.ofReal (R ω) = ENNReal.ofReal ((1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ)) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω
        simp only [R, hω]
      rw [setLIntegral_congr_fun (hmeas_Z z) hconst, setLIntegral_const]
    rw [hpiece_g, hpiece_R]
    -- Convert setLIntegral of hz_fn to real setIntegral
    have hsetint_eq : ∫⁻ ω in {ω | Z ω = z}, ENNReal.ofReal (hz_fn ω) ∂P =
        ENNReal.ofReal (∫ ω in {ω | Z ω = z}, hz_fn ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_hz.integrableOn
            (Filter.Eventually.of_forall fun ω => hf_nonneg _)]
    -- Use IndepFun to factor ∫_{Z = z} hz_fn = P(Z = z).toReal * ∫ hz_fn
    let indZ : Ω → ℝ := fun ω => if Z ω = z then 1 else 0
    have hind_factor : IndepFun indZ hz_fn P := by
      have hm1 : Measurable (fun n : ℕ => if n = z then (1 : ℝ) else 0) :=
        measurable_of_countable _
      have hm2 : Measurable (fun F : Set.Iic t → ℤ =>
          f (((F ⟨t, Set.mem_Iic.mpr le_rfl⟩ - max (F ⟨u, Set.mem_Iic.mpr hule⟩) t : ℤ) : ℝ))) := by
        have hpair : Measurable (fun F : Set.Iic t → ℤ =>
            (F ⟨t, Set.mem_Iic.mpr le_rfl⟩, F ⟨u, Set.mem_Iic.mpr hule⟩)) :=
          (measurable_pi_apply (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t)).prodMk
            (measurable_pi_apply (⟨u, Set.mem_Iic.mpr hule⟩ : Set.Iic t))
        exact (measurable_of_countable (fun p : ℤ × ℤ => f (((p.1 - max p.2 t : ℤ) : ℝ)))).comp hpair
      exact hind.comp hm1 hm2
    have hprod_eq : indZ * hz_fn = Set.indicator {ω | Z ω = z} hz_fn := by
      ext ω
      by_cases h : Z ω = z <;> simp [indZ, Set.indicator, h]
    have hfactor : ∫ ω in {ω | Z ω = z}, hz_fn ω ∂P =
        (P {ω | Z ω = z}).toReal * ∫ ω, hz_fn ω ∂P := by
      rw [← integral_indicator (hmeas_Z z), ← hprod_eq,
          hind_factor.integral_mul_eq_mul_integral
            ((measurable_of_countable (fun n : ℕ => if n = z then (1 : ℝ) else 0)).comp hZ.1).aestronglyMeasurable
            hmeas_hz.aestronglyMeasurable]
      congr 1
      have hind_eq : indZ = Set.indicator {ω | Z ω = z} (fun _ => (1 : ℝ)) := by
        ext ω; by_cases h : Z ω = z <;> simp [indZ, Set.indicator, h]
      rw [hind_eq, integral_indicator_const _ (hmeas_Z z), smul_eq_mul, mul_one, Measure.real]
    rw [hsetint_eq, hfactor]
    have hbd_z : ∫ ω, hz_fn ω ∂P ≤ (1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ) :=
      fixed_z_bound P D f ε Tw l t hconv hmono hf0 hD z (by omega)
    calc
      ENNReal.ofReal ((P {ω | Z ω = z}).toReal * ∫ ω, hz_fn ω ∂P)
          ≤ ENNReal.ofReal ((P {ω | Z ω = z}).toReal *
              ((1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ))) := by
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbd_z ENNReal.toReal_nonneg)
      _ = ENNReal.ofReal ((1 + ((l : ℝ) + (z : ℝ)) * ε) ^ 2 / 4 * f (Tw : ℝ)) * P {ω | Z ω = z} := by
            rw [mul_comm,
                ENNReal.ofReal_mul (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hf_nonneg _)),
                ENNReal.ofReal_toReal (measure_ne_top P _)]
  -- Conclude real integral inequality from lintegral inequality
  have hlint_R_lt : ∫⁻ ω, ENNReal.ofReal (R ω) ∂P ≠ ⊤ := by
    have h := hintR.2
    rw [HasFiniteIntegral] at h
    have hnorm : (fun ω => ‖R ω‖ₑ) = fun ω => ENNReal.ofReal (R ω) := by
      ext ω; exact Real.enorm_eq_ofReal (hR_nonneg ω)
    rw [hnorm] at h
    exact h.ne
  have hg_int : ∫ ω, g ω ∂P = (∫⁻ ω, ENNReal.ofReal (g ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hf_nonneg _)
      hmeas_g.aestronglyMeasurable
  have hR_int : ∫ ω, R ω ∂P = (∫⁻ ω, ENNReal.ofReal (R ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hR_nonneg)
      hintR.aestronglyMeasurable
  have hR_eval : ∫ ω, R ω ∂P = (∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P) / 4 * f (Tw : ℝ) := by
    dsimp [R]
    rw [integral_mul_const, integral_div]
  rw [← hR_eval]
  change ∫ ω, g ω ∂P ≤ ∫ ω, R ω ∂P
  rw [hg_int, hR_int]
  exact ENNReal.toReal_mono hlint_R_lt hlint_le
