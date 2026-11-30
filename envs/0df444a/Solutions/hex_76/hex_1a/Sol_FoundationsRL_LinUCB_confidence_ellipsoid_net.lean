-- Prove2me | solution 1 for FoundationsRL.LinUCB.confidence_ellipsoid_net
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:25:00.366331+00:00
-- url     : https://prove2.me/submissions/54b9a736-f01a-478e-9e95-fcb4e11fba04

import Mathlib
import Definitions.hex_f8.hex_c7.Def_FoundationsRL_LinUCB_IsLinUCB
import Definitions.hex_82.hex_89.Def_FoundationsRL_LinUCB_LinearSetting
import Definitions.hex_b4.hex_f7.Def_FoundationsRL_LinUCB_confidenceSet
import Theorems.hex_0d.hex_d4.Thm_FoundationsRL_LinUCB_lemma_10
import Theorems.hex_59.hex_3f.Thm_FoundationsRL_LinUCB_epsilon_net_unit_ball

open MeasureTheory ProbabilityTheory Matrix FoundationsRL.LinUCB

universe u v w

theorem ENaux.dot_cs {d : ℕ} (f g : Fin d → ℝ) : (f ⬝ᵥ g) ^ 2 ≤ (f ⬝ᵥ f) * (g ⬝ᵥ g) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa [dotProduct, sq] using this

theorem ENaux.dot_self_nonneg {d : ℕ} (f : Fin d → ℝ) : 0 ≤ f ⬝ᵥ f :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (f i)

theorem ENaux.quad_vmv {d : ℕ} (a v : Fin d → ℝ) : v ⬝ᵥ (vecMulVec a a *ᵥ v) = (a ⬝ᵥ v) ^ 2 := by
  simp only [mulVec, dotProduct, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ENaux.sub_sq_le {d : ℕ} (a b : Fin d → ℝ) :
    (a - b) ⬝ᵥ (a - b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (a i + b i)]

theorem ENaux.ellip_design {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ} {d : ℕ}
    (ϕ : X → Act → Fin d → ℝ) (R : ContextualBanditRun P Mstar) (t : ℕ) (ω : Ω)
    (v : Fin d → ℝ) :
    ellipNormSq (designMatrix ϕ R t ω) v =
      ∑ i ∈ Finset.range t, (ϕ (R.x i ω) (R.act i ω) ⬝ᵥ v) ^ 2 + v ⬝ᵥ v := by
  unfold ellipNormSq designMatrix
  rw [add_mulVec, sum_mulVec, one_mulVec, dotProduct_add, dotProduct_sum]
  simp only [ENaux.quad_vmv]

theorem ENaux.term_le (a b r ε : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : |a - b| ≤ ε) : (a - r) ^ 2 ≤ (b - r) ^ 2 + 2 * ε := by
  have e : (a - r) ^ 2 - (b - r) ^ 2 = (a - b) * (a + b - 2 * r) := by ring
  have h2 : |a + b - 2 * r| ≤ 2 := by
    rw [abs_le]; obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; obtain ⟨_, _⟩ := hr
    constructor <;> linarith
  have : (a - b) * (a + b - 2 * r) ≤ ε * 2 := by
    calc (a - b) * (a + b - 2 * r) ≤ |(a - b) * (a + b - 2 * r)| := le_abs_self _
      _ = |a - b| * |a + b - 2 * r| := abs_mul _ _
      _ ≤ ε * 2 := mul_le_mul h h2 (abs_nonneg _) ((abs_nonneg _).trans h)
  linarith

theorem ENaux.arith (d : ℕ) (hd : 0 < d) (T : ℕ) (hT : 2 ≤ T) (δ : ℝ) (hδ0 : 0 < δ)
    (hδT : Real.log (1 / δ) ≤ d * Real.log T) (n : ℝ) (hn1 : 1 ≤ n)
    (hn : n ≤ (3 / (1 / (T : ℝ))) ^ d + 1) :
    8 * (8 * Real.log (n / (δ / 2))) + 5 ≤ 16 * (25 * d * Real.log T) + 4 := by
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 3 / (1 / (T : ℝ)) = 3 * T := by field_simp
  have hpow1 : 1 ≤ (3 * (T : ℝ)) ^ d := one_le_pow₀ (by linarith)
  have hn2 : n ≤ 2 * (3 * (T : ℝ)) ^ d := by rw [h3] at hn; linarith
  have hlogn : Real.log n ≤ Real.log 2 + d * (Real.log 3 + Real.log T) := by
    calc Real.log n ≤ Real.log (2 * (3 * (T : ℝ)) ^ d) := Real.log_le_log (by linarith) hn2
      _ = Real.log 2 + d * (Real.log 3 + Real.log T) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) (by positivity)]
  have hdiv : Real.log (n / (δ / 2)) = Real.log n + Real.log 2 + Real.log (1 / δ) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div hδ0.ne' two_ne_zero,
      one_div, Real.log_inv]
    ring
  have hl2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hTR
  have hl3 : Real.log 3 ≤ 2 * Real.log T := by
    have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hl2pos : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlT0 : 0 ≤ Real.log T := by linarith
  have hlogTd : Real.log T ≤ d * Real.log T := le_mul_of_one_le_left hlT0 hdR
  have hd3 : (d : ℝ) * Real.log 3 ≤ d * (2 * Real.log T) :=
    mul_le_mul_of_nonneg_left hl3 (by positivity)
  rw [hdiv]
  nlinarith

theorem ENaux.path {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ} {d : ℕ}
    {Θ : Set (Fin d → ℝ)} {ϕ : X → Act → Fin d → ℝ} {θstar : Fin d → ℝ}
    (hset : LinearSetting Mstar Θ ϕ θstar) {β β' : ℝ} {T : ℕ} (hT : 2 ≤ T)
    {R : ContextualBanditRun P Mstar} {thetaHat : ℕ → Ω → Fin d → ℝ}
    (hrun : IsLinUCB Θ ϕ β T R thetaHat) (N : Finset (Fin d → ℝ))
    (hNΘ : (N : Set (Fin d → ℝ)) ⊆ Θ)
    (hnet : ∀ θ ∈ Θ, ∃ θ' ∈ N, (θ - θ') ⬝ᵥ (θ - θ') ≤ (1 / (T : ℝ)) ^ 2)
    (hβ' : 2 ≤ β') (ω : Ω) (hr : ∀ i < T, R.r i ω ∈ Set.Icc (0 : ℝ) 1)
    (hgood : ∀ τ < T, ∀ f ∈ confidenceSet (linearFunction ϕ '' ((N : Set (Fin d → ℝ)) ∪ {θstar}))
      R β' τ ω, ∑ t ∈ Finset.range τ,
        ∫ a, (f (R.x t ω) a - meanReward Mstar (R.x t ω) a) ^ 2 ∂(R.p t ω) ≤ 4 * β')
    (t : ℕ) (ht : t < T) :
    ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω) ≤ 8 * β' + 5 := by
  set θh := thetaHat t ω with hθhdef
  have hθh : θh ∈ Θ := hrun.thetaHat_mem t ht ω
  obtain ⟨θ', hθ'N, hclose⟩ := hnet θh hθh
  have hθ'Θ : θ' ∈ Θ := hNΘ hθ'N
  have hTpos : (0 : ℝ) < T := by have : (2 : ℝ) ≤ T := by exact_mod_cast hT
                                 linarith
  set ε := 1 / (T : ℝ) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hSΘ : (N : Set (Fin d → ℝ)) ∪ {θstar} ⊆ Θ :=
    Set.union_subset hNΘ (Set.singleton_subset_iff.2 hset.star_mem)
  have hcl : ∀ x a, ((θh - θ') ⬝ᵥ ϕ x a) ^ 2 ≤ ε ^ 2 := by
    intro x a
    calc ((θh - θ') ⬝ᵥ ϕ x a) ^ 2 ≤ ((θh - θ') ⬝ᵥ (θh - θ')) * (ϕ x a ⬝ᵥ ϕ x a) :=
          ENaux.dot_cs _ _
      _ ≤ ε ^ 2 * 1 := mul_le_mul hclose (hset.feature_ball x a) (ENaux.dot_self_nonneg _)
          (sq_nonneg _)
      _ = ε ^ 2 := mul_one _
  have habs : ∀ x a, |θ' ⬝ᵥ ϕ x a - θh ⬝ᵥ ϕ x a| ≤ ε := by
    intro x a
    apply abs_le_of_sq_le_sq _ hε0
    have : θ' ⬝ᵥ ϕ x a - θh ⬝ᵥ ϕ x a = -((θh - θ') ⬝ᵥ ϕ x a) := by
      rw [sub_dotProduct]; ring
    rw [this, neg_sq]; exact hcl x a
  -- loss comparison
  have hloss : sqLoss R (linearFunction ϕ θ') t ω ≤ sqLoss R (linearFunction ϕ θh) t ω + 2 := by
    unfold sqLoss linearFunction
    have hsum : ∑ i ∈ Finset.range t, (θ' ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - R.r i ω) ^ 2 ≤
        ∑ i ∈ Finset.range t, ((θh ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - R.r i ω) ^ 2 + 2 * ε) :=
      Finset.sum_le_sum fun i hi => ENaux.term_le _ _ _ _ (hset.class_range θ' hθ'Θ _ _)
        (hset.class_range θh hθh _ _) (hr i (by simp at hi; omega)) (habs _ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have : (t : ℝ) * (2 * ε) ≤ 2 := by
      rw [hεdef]
      have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
      rw [show (t : ℝ) * (2 * (1 / (T : ℝ))) = 2 * (t / T) by ring]
      have : (t : ℝ) / T ≤ 1 := (div_le_one hTpos).2 this
      linarith
    linarith
  have hconf : linearFunction ϕ θ' ∈ confidenceSet
      (linearFunction ϕ '' ((N : Set (Fin d → ℝ)) ∪ {θstar})) R β' t ω := by
    refine ⟨⟨θ', Set.mem_union_left _ hθ'N, rfl⟩, ?_⟩
    rintro g ⟨θg, hθg, rfl⟩
    have := hrun.thetaHat_min t ht ω θg (hSΘ hθg)
    linarith
  have hg := hgood t ht _ hconf
  have hlin : ∀ θ : Fin d → ℝ, Measurable fun v : Fin d → ℝ => θ ⬝ᵥ v := by
    intro θ; unfold dotProduct; fun_prop
  have hint : ∀ i ∈ Finset.range t,
      ∫ a, (linearFunction ϕ θ' (R.x i ω) a - meanReward Mstar (R.x i ω) a) ^ 2 ∂(R.p i ω) =
        (θ' ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - θstar ⬝ᵥ ϕ (R.x i ω) (R.act i ω)) ^ 2 := by
    intro i hi
    have hiT : i < T := by simp at hi; omega
    simp only [hset.realizable, linearFunction]
    rw [hrun.dirac i hiT ω]
    have hϕa : Measurable fun a => ϕ (R.x i ω) a :=
      hset.measurable_feature.comp (measurable_prodMk_left (x := R.x i ω))
    refine integral_dirac' _ _ ?_
    exact (((hlin θ').comp hϕa).sub ((hlin θstar).comp hϕa)).pow_const 2 |>.stronglyMeasurable
  rw [Finset.sum_congr rfl hint] at hg
  rw [ENaux.ellip_design]
  have hnorm : (θstar - θh) ⬝ᵥ (θstar - θh) ≤ 4 := by
    have := ENaux.sub_sq_le θstar θh
    have := hset.theta_ball θstar hset.star_mem
    have := hset.theta_ball θh hθh
    linarith
  have hterm : ∀ i ∈ Finset.range t, (ϕ (R.x i ω) (R.act i ω) ⬝ᵥ (θstar - θh)) ^ 2 ≤
      2 * (θ' ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - θstar ⬝ᵥ ϕ (R.x i ω) (R.act i ω)) ^ 2 + 2 * ε ^ 2 := by
    intro i _
    have e1 : ϕ (R.x i ω) (R.act i ω) ⬝ᵥ (θstar - θh) =
        θstar ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - θh ⬝ᵥ ϕ (R.x i ω) (R.act i ω) := by
      rw [dotProduct_comm, sub_dotProduct]
    have e2 : (θh - θ') ⬝ᵥ ϕ (R.x i ω) (R.act i ω) =
        θh ⬝ᵥ ϕ (R.x i ω) (R.act i ω) - θ' ⬝ᵥ ϕ (R.x i ω) (R.act i ω) := sub_dotProduct _ _ _
    have h := hcl (R.x i ω) (R.act i ω)
    rw [e2] at h
    rw [e1]
    generalize θstar ⬝ᵥ ϕ (R.x i ω) (R.act i ω) = A at *
    generalize θh ⬝ᵥ ϕ (R.x i ω) (R.act i ω) = B at *
    generalize θ' ⬝ᵥ ϕ (R.x i ω) (R.act i ω) = C at *
    nlinarith [sq_nonneg ((C - A) - (B - C))]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hε2 : (t : ℝ) * (2 * ε ^ 2) ≤ 1 := by
    rw [hεdef]
    have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    rw [show (t : ℝ) * (2 * (1 / (T : ℝ)) ^ 2) = 2 * (t / T) * (1 / T) by ring]
    have h1 : (t : ℝ) / T ≤ 1 := (div_le_one hTpos).2 htT
    have h2 : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTR
    have h0 : 0 ≤ (t : ℝ) / T := by positivity
    have h3 : 0 ≤ 1 / (T : ℝ) := by positivity
    nlinarith
  linarith

theorem ENaux.null_rewards {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] {P : Measure Ω} {Mstar : Kernel (X × Act) ℝ}
    (hreward : ∀ z, Mstar z (Set.Icc (0 : ℝ) 1)ᶜ = 0) (R : ContextualBanditRun P Mstar) (T : ℕ) :
    P {ω | ∃ i < T, R.r i ω ∉ Set.Icc (0 : ℝ) 1} = 0 := by
  have hsub : {ω | ∃ i < T, R.r i ω ∉ Set.Icc (0 : ℝ) 1} ⊆
      ⋃ i : ℕ, R.r i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by
    rintro ω ⟨i, -, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  have h := (R.reward_law i).setLIntegral (Set.Icc (0 : ℝ) 1)ᶜ measurableSet_Icc.compl Set.univ MeasurableSet.univ
  simp only [hreward, lintegral_zero, Set.univ_inter] at h
  exact h

theorem ENaux.main_gen {Ω X Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
    (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ)
    (hset : LinearSetting Mstar Θ ϕ θstar) (hd : 0 < d)
    (T : ℕ) (δ : ℝ) (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδT : Real.log (1 / δ) ≤ d * Real.log T)
    (β : ℝ) (hβ : β = 25 * d * Real.log T)
    (R : ContextualBanditRun P Mstar) (thetaHat : ℕ → Ω → Fin d → ℝ)
    (hrun : IsLinUCB Θ ϕ β T R thetaHat) :
    P {ω | ∃ t < T, 16 * β + 4 <
      ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω)} ≤ ENNReal.ofReal δ := by
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hε0 : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  have hε1 : 1 / (T : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨N, hNΘ, hNcard, hnet⟩ :=
    epsilon_net_unit_ball Θ hset.theta_ball (1 / (T : ℝ)) hε0 hε1
  set S : Set (Fin d → ℝ) := (N : Set (Fin d → ℝ)) ∪ {θstar} with hSdef
  set F : Set (X → Act → ℝ) := linearFunction ϕ '' S with hFdef
  have hSΘ : S ⊆ Θ := Set.union_subset hNΘ (Set.singleton_subset_iff.2 hset.star_mem)
  have hSfin : S.Finite := N.finite_toSet.union (Set.finite_singleton _)
  have hFfin : F.Finite := hSfin.image _
  have hstarF : meanReward Mstar ∈ F := by
    refine ⟨θstar, Set.mem_union_right _ rfl, ?_⟩
    funext x a
    simp [linearFunction, hset.realizable]
  have hlin : ∀ θ : Fin d → ℝ, Measurable fun v : Fin d → ℝ => θ ⬝ᵥ v := by
    intro θ; unfold dotProduct; fun_prop
  have hmeas : ∀ f ∈ F, Measurable fun z : X × Act => f z.1 z.2 := by
    rintro f ⟨θ, -, rfl⟩
    exact (hlin θ).comp hset.measurable_feature
  have hrange : ∀ f ∈ F, ∀ x a, f x a ∈ Set.Icc (0 : ℝ) 1 := by
    rintro f ⟨θ, hθ, rfl⟩ x a
    exact hset.class_range θ (hSΘ hθ) x a
  have hcard1 : (1 : ℝ) ≤ F.ncard := by
    have : 0 < F.ncard := (Set.ncard_pos hFfin).2 ⟨_, hstarF⟩
    exact_mod_cast this
  have hcardle : (F.ncard : ℝ) ≤ (3 / (1 / (T : ℝ))) ^ d + 1 := by
    have h1 : F.ncard ≤ S.ncard := Set.ncard_image_le hSfin
    have h2 : S.ncard ≤ (N : Set (Fin d → ℝ)).ncard + ({θstar} : Set (Fin d → ℝ)).ncard :=
      Set.ncard_union_le _ _
    rw [Set.ncard_coe_finset, Set.ncard_singleton] at h2
    have : (F.ncard : ℝ) ≤ N.card + 1 := by exact_mod_cast h1.trans h2
    linarith
  set δ' := δ / 2 with hδ'def
  set β' := 8 * Real.log (F.ncard / δ') with hβ'def
  have hL := lemma_10 P Mstar hset.reward_range F hFfin hmeas hrange hstarF R T δ'
    (by positivity) (by linarith) β' rfl
  have hβ'2 : 2 ≤ β' := by
    have h1 : 2 ≤ (F.ncard : ℝ) / δ' := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.log 2 ≤ Real.log ((F.ncard : ℝ) / δ') := Real.log_le_log (by norm_num) h1
    have := Real.log_two_gt_d9
    linarith
  have harith : 8 * β' + 5 ≤ 16 * (25 * d * Real.log T) + 4 := by
    rw [hβ'def, hδ'def]; exact ENaux.arith d hd T hT δ hδ0 hδT _ hcard1 hcardle
  have hnull := ENaux.null_rewards hset.reward_range R T
  set B := {ω | (∃ t < T, meanReward Mstar ∉ confidenceSet F R β' t ω) ∨
        ∃ τ < T, ∃ f ∈ confidenceSet F R β' τ ω,
          4 * β' < ∑ t ∈ Finset.range τ,
            ∫ a, (f (R.x t ω) a - meanReward Mstar (R.x t ω) a) ^ 2 ∂(R.p t ω)} with hBdef
  have hsub : {ω | ∃ t < T, 16 * β + 4 <
      ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω)} ⊆
      B ∪ {ω | ∃ i < T, R.r i ω ∉ Set.Icc (0 : ℝ) 1} := by
    rintro ω ⟨t, ht, hbig⟩
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨hnB, hnr⟩ := hno
    have hr : ∀ i < T, R.r i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi; by_contra h; exact hnr ⟨i, hi, h⟩
    have hgood : ∀ τ < T, ∀ f ∈ confidenceSet F R β' τ ω, ∑ t ∈ Finset.range τ,
        ∫ a, (f (R.x t ω) a - meanReward Mstar (R.x t ω) a) ^ 2 ∂(R.p t ω) ≤ 4 * β' := by
      intro τ hτ f hf
      by_contra h
      exact hnB (Or.inr ⟨τ, hτ, f, hf, lt_of_not_ge h⟩)
    have hp := ENaux.path hset hT hrun N hNΘ hnet hβ'2 ω hr hgood t ht
    rw [hβ] at hbig
    linarith
  calc P {ω | ∃ t < T, 16 * β + 4 <
        ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω)}
      ≤ P (B ∪ {ω | ∃ i < T, R.r i ω ∉ Set.Icc (0 : ℝ) 1}) := measure_mono hsub
    _ ≤ P B + P {ω | ∃ i < T, R.r i ω ∉ Set.Icc (0 : ℝ) 1} := measure_union_le _ _
    _ = P B := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal δ' := hL
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type u} {X : Type v} {Act : Type w} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
      [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
      (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
      (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ),
      LinearSetting Mstar Θ ϕ θstar → 0 < d →
      ∀ (T : ℕ) (δ : ℝ), 2 ≤ T → 0 < δ → δ < 1 → Real.log (1 / δ) ≤ d * Real.log T →
      ∀ (β : ℝ), β = c * d * Real.log T →
      ∀ (R : ContextualBanditRun P Mstar) (thetaHat : ℕ → Ω → Fin d → ℝ),
        IsLinUCB Θ ϕ β T R thetaHat →
        P {ω | ∃ t < T, 16 * β + 4 <
          ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω)} ≤ ENNReal.ofReal δ := by
  refine ⟨25, by norm_num, ?_⟩
  intro Ω X Act mΩ _ _ P _ Mstar _ d Θ ϕ θstar hset hd T δ hT hδ0 hδ1 hδT β hβ R thetaHat hrun
  exact ENaux.main_gen P Mstar Θ ϕ θstar hset hd T δ hT hδ0 hδ1 hδT β hβ R thetaHat hrun
