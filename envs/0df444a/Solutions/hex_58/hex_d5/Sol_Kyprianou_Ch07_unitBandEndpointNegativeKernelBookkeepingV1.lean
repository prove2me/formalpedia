-- Prove2me | solution 1 for Kyprianou.Ch07.unitBandEndpointNegativeKernelBookkeepingV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T12:39:31.58648+00:00
-- url     : https://prove2.me/submissions/a95ec1f3-3df5-4e22-b3f2-04beeebebdd8

import Mathlib
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Pi : Measure ℝ) (Kp Kn : NNReal)
    (hSq : (∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂Pi) < ⊤)
    (hUV : ¬ ((∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤)) :
    let Pi' := Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1)
    let PiD := Pi'.map (fun z : ℝ => -z)
    let B (t : ℝ) := ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi
    B 1 < ⊤ ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂PiD) = B t + (Kn:ENNReal)*ENNReal.ofReal t ∧
      ENNReal.ofReal t * B 1 ≤ B t ∧ B t ≤ B 1) ∧
    (B 1 = 0 → (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤) := by
  classical
  dsimp only
  set B : ℝ → ℝ≥0∞ :=
    fun t => ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi with hB
  set M : Measure ℝ :=
    Pi.restrict (Icc (-1) 1) + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1) with hM
  -- ### Step 1: pointwise identification of the `t = 1` integrand on `Ico (-1) 0`
  have hB1_eq : B 1 = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal (z^2) ∂Pi := by
    rw [hB]
    refine setLIntegral_congr_fun measurableSet_Ico ?_
    intro z hz
    have hz2 : z < 0 := hz.2
    have hu1 : -z ≤ 1 := by linarith [hz.1]
    simp only []
    rw [min_eq_left hu1]
    rw [show (-z) * -z = z ^ 2 by ring]
  -- ### Step 2: `B 1 < ⊤`
  have hB1_lt : B 1 < ⊤ := by
    rw [hB1_eq]
    have h1 : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal (z^2) ∂Pi)
        = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal (min 1 (z^2)) ∂Pi := by
      refine setLIntegral_congr_fun measurableSet_Ico ?_
      intro z hz
      have hz2 : z < 0 := hz.2
      have hz1 : -1 ≤ z := hz.1
      have hzsq : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z + 1), sq_nonneg (z - 1)]
      simp only []
      rw [min_eq_right hzsq]
    rw [h1]
    refine lt_of_le_of_lt ?_ hSq
    simpa using
      (lintegral_mono_set (μ := Pi) (f := fun z : ℝ => ENNReal.ofReal (min 1 (z^2)))
        (subset_univ (Ico (-1:ℝ) 0)))
  -- ### Step 3: the exact bookkeeping identity
  have hkey : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂(M.map (fun z : ℝ => -z)))
        = B t + (Kn:ENNReal)*ENNReal.ofReal t := by
    intro t ht ht1
    -- map the integral over `PiD` to an integral over `M` on `Ico (-1) 0`
    have hmap : (∫⁻ z in Ioc 0 1, ENNReal.ofReal (z*min t z) ∂(M.map (fun z : ℝ => -z)))
        = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min t (-z)) ∂M := by
      have hset : (fun z : ℝ => -z) ⁻¹' (Ioc 0 1) = Ico (-1) 0 := by
        ext z
        simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc, hset,
        lintegral_map (by fun_prop) (by fun_prop : Measurable fun z : ℝ => -z)]
    -- commute `min t (-z)` into `min (-z) t`
    have hcomm : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min t (-z)) ∂M)
        = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂M := by
      refine setLIntegral_congr_fun measurableSet_Ico ?_
      intro z _
      simp only []
      rw [min_comm t (-z)]
    -- split `M` into its three summands
    have hsplit : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂M)
        = (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂(Pi.restrict (Icc (-1) 1)))
          + (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂((Kp:ENNReal) • Measure.dirac 1))
          + (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂((Kn:ENNReal) • Measure.dirac (-1))) := by
      rw [hM, Measure.restrict_add, Measure.restrict_add, lintegral_add_measure,
        lintegral_add_measure]
    -- the absolutely continuous part
    have hApart : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂(Pi.restrict (Icc (-1) 1)))
        = B t := by
      rw [hB]
      rw [Measure.restrict_restrict measurableSet_Ico]
      have hT : Ico (-1:ℝ) 0 ∩ Icc (-1) 1 = Ico (-1) 0 := by
        refine Set.inter_eq_left.mpr ?_
        intro z hz
        exact ⟨hz.1, le_trans (le_of_lt hz.2) zero_le_one⟩
      rw [hT]
    -- the `+1` atom contributes nothing
    have hBpart : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂((Kp:ENNReal) • Measure.dirac 1)) = 0 := by
      rw [Measure.restrict_smul, lintegral_smul_measure]
      have hzero : (∫⁻ z in Ico (-1) 0,
          ENNReal.ofReal ((-z)*min (-z) t) ∂(Measure.dirac (1:ℝ))) = 0 := by
        rw [← lintegral_indicator measurableSet_Ico, lintegral_dirac,
          Set.indicator_of_notMem (by simp : (1:ℝ) ∉ Ico (-1) 0)]
      rw [hzero, smul_zero]
    -- the `-1` atom contributes `Kn * ofReal t`
    have hCpart : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)*min (-z) t) ∂((Kn:ENNReal) • Measure.dirac (-1)))
        = (Kn:ENNReal) * ENNReal.ofReal t := by
      rw [Measure.restrict_smul, lintegral_smul_measure]
      have hval : (∫⁻ z in Ico (-1) 0,
          ENNReal.ofReal ((-z)*min (-z) t) ∂(Measure.dirac (-1:ℝ))) = ENNReal.ofReal t := by
        rw [← lintegral_indicator measurableSet_Ico, lintegral_dirac,
          Set.indicator_of_mem (by simp : (-1:ℝ) ∈ Ico (-1) 0)]
        simp only [neg_neg, one_mul]
        rw [min_eq_right ht1]
      rw [hval, smul_eq_mul]
    rw [hmap, hcomm, hsplit, hApart, hBpart, hCpart]
    simp
  -- ### Step 4: pointwise comparison estimates
  have hle31 : ∀ t : ℝ, 0 < t → t ≤ 1 → B t ≤ B 1 := by
    intro t ht ht1
    rw [hB]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    have hz2 : z < 0 := hz.2
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith : (0:ℝ) ≤ -z)
    exact min_le_min le_rfl ht1
  have hle12 : ∀ t : ℝ, 0 < t → t ≤ 1 → ENNReal.ofReal t * B 1 ≤ B t := by
    intro t ht ht1
    rw [hB]
    rw [← lintegral_const_mul (ENNReal.ofReal t)
      (f := fun z : ℝ => ENNReal.ofReal ((-z)*min (-z) 1)) (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    have hz1 : -1 ≤ z := hz.1
    have hz2 : z < 0 := hz.2
    have hu0 : (0:ℝ) ≤ -z := by linarith
    have hu1 : -z ≤ 1 := by linarith
    rw [← ENNReal.ofReal_mul (le_of_lt ht)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [min_eq_left hu1]
    have htu : t * (-z) ≤ min (-z) t := by
      rcases le_total (-z) t with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    calc t * (-z * -z) = -z * (t * -z) := by ring
      _ ≤ -z * min (-z) t := mul_le_mul_of_nonneg_left htu hu0
  -- ### Step 5: the degenerate case
  have hlast : B 1 = 0 → (∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi) = ⊤ := by
    intro hzero
    -- `z^2` vanishes a.e. on `Ico (-1) 0`
    have hsq0 : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal (z^2) ∂Pi) = 0 := by
      rw [← hB1_eq]; exact hzero
    have hae : ∀ᵐ z ∂Pi, z ∈ Ico (-1:ℝ) 0 → z = 0 := by
      have h := (setLIntegral_eq_zero_iff measurableSet_Ico
        (f := fun z : ℝ => ENNReal.ofReal (z^2)) (by fun_prop)).mp hsq0
      filter_upwards [h] with z hz hzs
      have hz' : z ^ 2 ≤ 0 := (ENNReal.ofReal_eq_zero).mp (hz hzs)
      nlinarith [sq_nonneg z]
    -- hence `|z|` vanishes a.e. there
    have habs0 : (∫⁻ z in Ico (-1) 0, ENNReal.ofReal |z| ∂Pi) = 0 := by
      rw [setLIntegral_eq_zero_iff measurableSet_Ico
        (f := fun z : ℝ => ENNReal.ofReal |z|) (by fun_prop)]
      filter_upwards [hae] with z hz hzs
      rw [hz hzs]; simp
    have habs0' : (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal |z| ∂Pi) = 0 :=
      le_antisymm (by rw [← habs0]; exact lintegral_mono_set Ioo_subset_Ico_self) (zero_le)
    -- the hypothesis upgrades to `⊤` on `Ioo (-1) 1`
    have hUVtop : (∫⁻ z in Ioo (-1) 1, ENNReal.ofReal |z| ∂Pi) = ⊤ := by
      have hset : {z : ℝ | |z| < 1} = Ioo (-1) 1 := by
        ext z; simp [mem_Ioo, abs_lt]
      rw [← hset]
      exact le_antisymm le_top (not_lt.mp hUV)
    -- split off the non-positive half and the origin
    have hsplitUV : (∫⁻ z in Ioo (-1) 1, ENNReal.ofReal |z| ∂Pi)
        = (∫⁻ z in Ioo 0 1, ENNReal.ofReal |z| ∂Pi)
          + (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal |z| ∂Pi) := by
      have hset : Ioo (-1:ℝ) 1 = Ioo 0 1 ∪ (Ioo (-1) 0 ∪ {0}) := by
        ext z
        simp only [mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy z 0 with h | h | h
          · exact Or.inr (Or.inl ⟨h1, h⟩)
          · exact Or.inr (Or.inr h)
          · exact Or.inl ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl)
          · exact ⟨by linarith, h2⟩
          · exact ⟨h1, by linarith⟩
          · exact ⟨by norm_num, by norm_num⟩
      have hdisj1 : Disjoint (Ioo (0:ℝ) 1) (Ioo (-1) 0 ∪ {0}) := by
        rw [Set.disjoint_left]
        rintro z ⟨h1, _⟩ (⟨_, h2⟩ | h2)
        · linarith
        · rw [Set.mem_singleton_iff] at h2; linarith
      have hdisj2 : Disjoint (Ioo (-1:ℝ) 0) ({0} : Set ℝ) := by
        rw [Set.disjoint_left]
        rintro z ⟨_, h2⟩ h3
        rw [Set.mem_singleton_iff] at h3; linarith
      have hsing : (∫⁻ z in ({0} : Set ℝ), ENNReal.ofReal |z| ∂Pi) = 0 := by
        rw [setLIntegral_eq_zero_iff (measurableSet_singleton 0)
          (f := fun z : ℝ => ENNReal.ofReal |z|) (by fun_prop)]
        filter_upwards with z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz; simp
      rw [hset, Measure.restrict_union hdisj1 (measurableSet_Ioo.union (measurableSet_singleton 0))
        , Measure.restrict_union hdisj2 (measurableSet_singleton 0)
        , lintegral_add_measure, lintegral_add_measure, hsing, add_zero]
    -- conclude `⊤` on the positive half
    have hIoo01 : (∫⁻ z in Ioo 0 1, ENNReal.ofReal |z| ∂Pi) = ⊤ := by
      have h := hUVtop
      rw [hsplitUV, habs0', add_zero] at h
      exact h
    have hIoo01z : (∫⁻ z in Ioo 0 1, ENNReal.ofReal z ∂Pi) = ⊤ := by
      rw [← hIoo01]
      refine setLIntegral_congr_fun measurableSet_Ioo ?_
      intro z hz
      simp only []
      rw [abs_of_pos hz.1]
    -- and finally pass to `Ioc 0 1`
    refine le_antisymm le_top ?_
    rw [← hIoo01z]
    exact lintegral_mono_set Ioo_subset_Ioc_self
  exact ⟨hB1_lt, fun t ht ht1 => ⟨hkey t ht ht1, hle12 t ht ht1, hle31 t ht ht1⟩, hlast⟩
