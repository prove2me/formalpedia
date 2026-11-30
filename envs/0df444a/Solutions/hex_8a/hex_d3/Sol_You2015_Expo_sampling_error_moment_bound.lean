-- Prove2me | solution 1 for You2015.Expo.sampling_error_moment_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:42:07.974033+00:00
-- url     : https://prove2.me/submissions/6541ccd2-ab51-4ad6-a322-5490897ee34e

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.SMBD

open You2015.Shared

theorem d_indep {m1 m2 : MeasurableSpace PUnit.{1}} :
    Indep m1 m2 (Measure.dirac (PUnit.unit : PUnit.{1})) := by
  rw [Indep_iff]
  intro A B _ _
  rw [Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
  by_cases hA : PUnit.unit ∈ A <;> by_cases hB : PUnit.unit ∈ B <;> simp [hA, hB]

theorem d_delta_zero {t : ℝ≥0} (ht : (t : ℝ) < 1 / 4) : delta (1 / 4 : ℝ≥0) t = 0 := by
  unfold delta
  have : t / (1 / 4 : ℝ≥0) < 1 := by
    rw [div_lt_one (by norm_num)]
    exact_mod_cast (show (t : ℝ) < ((1 / 4 : ℝ≥0) : ℝ) by norm_num; exact ht)
  rw [Nat.floor_eq_zero.2 this]; simp

end You2015.Expo.SMBD

open You2015.Expo You2015.Expo.SMBD You2015.Shared

theorem solution : ¬ (∀
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x),
    ∀ s : ℝ≥0, ∫⁻ ω, ‖x s ω - x (You2015.Shared.delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ z in Set.Icc (You2015.Shared.delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P) := by
  intro H
  set x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hx₀
  have hx₀n : ‖x₀‖ = 1 := by simp [hx₀]
  set τ : ℝ≥0 := 1 / 4 with hτdef
  have hτr : (τ : ℝ) = 1 / 4 := by simp [hτdef]
  set Γ : Matrix (Fin 1) (Fin 1) ℝ := 0 with hΓdef
  have hΓ : IsGenerator Γ := ⟨fun i j h => by simp [hΓdef], fun i => by simp [hΓdef]⟩
  set f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ => 0
  set u : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) :=
    fun y _ t => if (t : ℝ) < 1 / 4 then -y else 0 with hudef
  set g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ≥0 → Fin 0 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ _ => 0
  have h21 : Assumption21 f g (1 / 10) (1 / 10) := by
    refine ⟨by norm_num, by norm_num, fun R => ⟨0, le_rfl, fun x y i t _ _ => by simp [f, g]⟩,
      fun x i t => ⟨by simp only [f, norm_zero]; positivity, by simp [g]⟩⟩
  have h22 : Assumption22 u 1 := by
    refine ⟨one_pos, fun x y i t => ?_, fun i t => by simp [hudef]⟩
    simp only [hudef]
    split_ifs
    · rw [one_mul, ← norm_neg]; apply le_of_eq; congr 1; abel
    · simp
  have hτpos : 0 < τ := by simp [hτdef]
  have hτK : (τ : ℝ) ≤ 1 / (4 * 1) := by rw [hτr]; norm_num
  set P : Measure PUnit.{1} := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit.{1}) :=
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  let S : HybridSetup P 0 1 Γ 0 :=
    { 𝓕 := 𝓕
      w := fun _ _ => 0
      r := fun _ _ => 0
      usual := ⟨fun t => by
          show (inferInstance : MeasurableSpace PUnit.{1}) = ⨅ s ∈ Set.Ioi t, (inferInstance : MeasurableSpace PUnit.{1})
          rw [biInf_const ⟨t + 1, by simp⟩], fun A _ => MeasurableSet.of_discrete⟩
      brownian :=
        { brownian := fun k => k.elim0
          indep_coord := by
            rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
            intro s sets _
            have : s = ∅ := Finset.eq_empty_of_isEmpty s
            subst this; simp
          adapted := fun t => measurable_const
          indep_incr := fun s t => by
            rw [Indep_iff]
            intro A B _ _
            show P (A ∩ B) = P A * P B
            simp only [P]
            rw [Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
            by_cases hA : PUnit.unit ∈ A <;> by_cases hB : PUnit.unit ∈ B <;> simp [hA, hB] }
      markov :=
        { right_cont := fun ω t => ⟨1, one_pos, fun s _ _ => rfl⟩
          adapted := fun t => measurable_const
          markov := fun s t j => by
            have hj : j = 0 := Subsingleton.elim _ _
            subst hj
            show P[(fun ω => if (0 : Fin 1) = 0 then (1 : ℝ) else 0) | 𝓕 s] =ᵐ[P]
              fun ω => NormedSpace.exp ((t : ℝ) • Γ) 0 0
            simp only [if_true]
            rw [condExp_const (𝓕.le s)]
            refine Filter.Eventually.of_forall fun ω => ?_
            simp [hΓdef] }
      init := Filter.Eventually.of_forall fun _ => rfl
      indep := by
        rw [IndepFun_iff_Indep]
        exact by
          rw [Indep_iff]
          intro A B _ _
          show P (A ∩ B) = P A * P B
          simp only [P]
          rw [Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply]
          by_cases hA : PUnit.unit ∈ A <;> by_cases hB : PUnit.unit ∈ B <;> simp [hA, hB] }
  set x : ℝ≥0 → PUnit.{1} → EuclideanSpace ℝ (Fin 1) :=
    fun t _ => (1 - min (t : ℝ) (1 / 4)) • x₀ with hxdef
  have hx0 : ∀ ω, x 0 ω = x₀ := fun ω => by simp [hxdef]
  have hdrift : ∀ s : ℝ, f (x s.toNNReal PUnit.unit) (S.r s.toNNReal PUnit.unit) s.toNNReal
      + u (x (delta τ s.toNNReal) PUnit.unit) (S.r s.toNNReal PUnit.unit) s.toNNReal
      = (Set.Iio (1 / 4 : ℝ)).indicator (fun _ => -x₀) s := by
    intro s
    simp only [f, hudef, zero_add]
    by_cases hs : s < 1 / 4
    · have h1 : ((s.toNNReal : ℝ≥0) : ℝ) < 1 / 4 := by
        rcases le_total s 0 with h | h
        · rw [Real.toNNReal_of_nonpos h]; norm_num
        · rw [Real.coe_toNNReal _ h]; exact hs
      rw [if_pos h1, Set.indicator_of_mem (show s ∈ Set.Iio (1 / 4 : ℝ) from hs),
        d_delta_zero h1, hx0 PUnit.unit]
    · have h1 : ¬ ((s.toNNReal : ℝ≥0) : ℝ) < 1 / 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]; exact hs
      rw [if_neg h1, Set.indicator_of_notMem (show s ∉ Set.Iio (1 / 4 : ℝ) from hs)]
  have hx : SolvesSampledHybridSDE S f u g τ x₀ x := by
    refine ⟨?_, Filter.Eventually.of_forall fun ω => ?_, fun t => ?_, fun k => 0, fun k => k.elim0, fun t => ?_⟩
    · refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) (fun ω => ?_)
      · exact stronglyMeasurable_const
      · simp only [hxdef]; fun_prop
    · simp only [hxdef]; fun_prop
    · simp [P, lintegral_dirac]
    · refine Filter.Eventually.of_forall fun ω => ?_
      have hω : ω = PUnit.unit := Subsingleton.elim _ _
      subst hω
      simp only [hdrift]
      refine ⟨IntegrableOn.indicator (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Iio, ?_⟩
      rw [integral_indicator_const _ measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio]
      have hvol : volume (Set.Iio (1 / 4 : ℝ) ∩ Set.Icc 0 (t : ℝ)) =
          ENNReal.ofReal (min (t : ℝ) (1 / 4)) := by
        by_cases ht : (t : ℝ) < 1 / 4
        · rw [show Set.Iio (1 / 4 : ℝ) ∩ Set.Icc 0 (t : ℝ) = Set.Icc 0 (t : ℝ) from
            Set.inter_eq_right.2 fun z hz => lt_of_le_of_lt hz.2 ht, Real.volume_Icc,
            min_eq_left ht.le, sub_zero]
        · push Not at ht
          rw [show Set.Iio (1 / 4 : ℝ) ∩ Set.Icc 0 (t : ℝ) = Set.Ico 0 (1 / 4) from ?_,
            Real.volume_Ico, min_eq_right ht, sub_zero]
          ext z; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (show (0:ℝ) ≤ min (t : ℝ) (1 / 4) by positivity)]
      simp only [hxdef, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_smul, one_smul,
        smul_neg]
      abel
  have key := H Γ hΓ f u g (1 / 10) (1 / 10) 1 h21 h22 τ hτpos hτK x₀ 0 P S x hx (1 / 8)
  have h8 : (((1 / 8 : ℝ≥0) : ℝ≥0) : ℝ) < 1 / 4 := by norm_num
  rw [d_delta_zero h8] at key
  simp only [P, lintegral_dirac] at key
  have hA : ENNReal.ofReal (3 * ((τ : ℝ) * (1 / 10) ^ 2 + (1 / 10) ^ 2) / (1 - 6 * (τ : ℝ) ^ 2 * 1 ^ 2))
      = ENNReal.ofReal (3 / 50) := by congr 1; rw [hτr]; norm_num
  have hB : ENNReal.ofReal (6 * (τ : ℝ) ^ 2 * 1 ^ 2 / (1 - 6 * (τ : ℝ) ^ 2 * 1 ^ 2))
      = ENNReal.ofReal (3 / 5) := by congr 1; rw [hτr]; norm_num
  rw [hA, hB] at key
  have hxle : ∀ z : ℝ, ‖x z.toNNReal PUnit.unit‖ₑ ^ 2 ≤ 1 := by
    intro z
    rw [← ofReal_norm]
    apply pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 _)
    simp only [hxdef, norm_smul, hx₀n, mul_one, Real.norm_eq_abs]
    have h0 : 0 ≤ min ((z.toNNReal : ℝ≥0) : ℝ) (1 / 4) := le_min (NNReal.coe_nonneg _) (by norm_num)
    have h1 : min ((z.toNNReal : ℝ≥0) : ℝ) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    rw [abs_le]; constructor <;> linarith
  have hL : ‖x (1 / 8) PUnit.unit - x 0 PUnit.unit‖ₑ ^ 2 = ENNReal.ofReal (1 / 64) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    have : x (1 / 8) PUnit.unit - x 0 PUnit.unit = (-(1 / 8 : ℝ)) • x₀ := by
      simp only [hxdef]
      rw [← sub_smul]; congr 1; norm_num
    rw [this, norm_smul, hx₀n]; norm_num
  rw [hL] at key
  have hR : ENNReal.ofReal (3 / 50) * ∫⁻ z in Set.Icc ((0 : ℝ≥0) : ℝ) ((1 / 8 : ℝ≥0) : ℝ),
        (‖x z.toNNReal PUnit.unit‖ₑ ^ 2 + ENNReal.ofReal (3 / 5) * ‖x (1 / 8) PUnit.unit‖ₑ ^ 2)
      ≤ ENNReal.ofReal (3 / 250) := by
    calc _ ≤ ENNReal.ofReal (3 / 50) * ∫⁻ z in Set.Icc ((0 : ℝ≥0) : ℝ) ((1 / 8 : ℝ≥0) : ℝ),
          ENNReal.ofReal (8 / 5) := by
          gcongr with z
          calc _ ≤ 1 + ENNReal.ofReal (3 / 5) * 1 := by
                gcongr
                · exact hxle z
                · have h := hxle ((1 / 8 : ℝ≥0) : ℝ); rwa [Real.toNNReal_coe] at h
            _ = ENNReal.ofReal (8 / 5) := by
                rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                norm_num
      _ = ENNReal.ofReal (3 / 250) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
  have := key.trans hR
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
