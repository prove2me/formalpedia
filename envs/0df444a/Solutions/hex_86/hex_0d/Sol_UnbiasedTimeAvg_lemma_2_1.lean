-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:43:00.384393+00:00
-- url     : https://prove2.me/submissions/aa465d55-8c79-43ef-bd46-59dcefb6bb66

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Theorems.hex_83.hex_15.Thm_UnbiasedTimeAvg_proposition_B_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma sqrt_variance_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance (fun ω => X ω + Y ω) P) ≤
      Real.sqrt (variance X P) + Real.sqrt (variance Y P) := by
  set μX : ℝ := ∫ ω, X ω ∂P
  set μY : ℝ := ∫ ω, Y ω ∂P
  let Xc : Ω → ℝ := fun ω => X ω - μX
  let Yc : Ω → ℝ := fun ω => Y ω - μY
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const μX)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const μY)
  have hvarX : variance X P = ∫ ω, (Xc ω) ^ 2 ∂P := variance_eq_integral hX.aemeasurable
  have hvarY : variance Y P = ∫ ω, (Yc ω) ^ 2 ∂P := variance_eq_integral hY.aemeasurable
  have hvarXY : variance (fun ω => X ω + Y ω) P = ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P := by
    have hXY : MemLp (fun ω => X ω + Y ω) 2 P := hX.add hY
    rw [variance_eq_integral hXY.aemeasurable]
    have hmean : ∫ ω, (X ω + Y ω) ∂P = μX + μY :=
      integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
    rw [hmean]
    congr 1; funext ω; simp only [Xc, Yc]; ring
  have hint_sqX : Integrable (fun ω => (Xc ω) ^ 2) P := hXc.integrable_sq
  have hint_sqY : Integrable (fun ω => (Yc ω) ^ 2) P := hYc.integrable_sq
  have hint_mul : Integrable (fun ω => Xc ω * Yc ω) P := hXc.integrable_mul hYc
  have hexpand : ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P =
      (∫ ω, (Xc ω) ^ 2 ∂P) + 2 * (∫ ω, Xc ω * Yc ω ∂P) + ∫ ω, (Yc ω) ^ 2 ∂P := by
    have hpt : (fun ω => (Xc ω + Yc ω) ^ 2) =
        fun ω => ((Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
      funext ω; ring
    have hint1 : Integrable (fun ω => (Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) P :=
      hint_sqX.add (hint_mul.const_mul 2)
    rw [hpt, integral_add hint1 hint_sqY, integral_add hint_sqX (hint_mul.const_mul 2),
      integral_const_mul]
  have hcs : ∫ ω, Xc ω * Yc ω ∂P ≤
      Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) := by
    set a : ℝ := ∫ ω, (Xc ω) ^ 2 ∂P
    set b : ℝ := ∫ ω, Xc ω * Yc ω ∂P
    set c : ℝ := ∫ ω, (Yc ω) ^ 2 ∂P
    have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
    have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := fun t => by
      have h1 : 0 ≤ ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P = a * t ^ 2 - 2 * b * t + c := by
        have hpt : (fun ω => (t * Xc ω - Yc ω) ^ 2) =
            fun ω => (t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
          funext ω; ring
        have hint1 : Integrable (fun ω => t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) P :=
          (hint_sqX.const_mul _).sub (hint_mul.const_mul _)
        rw [hpt, integral_add hint1 hint_sqY,
          integral_sub (hint_sqX.const_mul _) (hint_mul.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
      linarith
    have hb2 : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · by_contra hgt
        push Not at hgt
        have hb0 : b ≠ 0 := by intro h; rw [h, ha0] at hgt; norm_num at hgt
        have := hquad ((c + 1) / (2 * b))
        rw [ha0] at this
        have hcalc : 0 * ((c + 1) / (2 * b)) ^ 2 - 2 * b * ((c + 1) / (2 * b)) + c = -1 := by
          field_simp; ring
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have := hquad (b / a)
        have hcalc : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
          field_simp; ring
        rw [hcalc, div_nonneg_iff] at this
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hle : b ≤ Real.sqrt (a * c) := by
      calc b ≤ |b| := le_abs_self b
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hb2
    rwa [Real.sqrt_mul ha] at hle
  rw [hvarXY, hvarX, hvarY, hexpand, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hsqX : Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Xc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hsqY : Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Yc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  nlinarith

private lemma sqrt_variance_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq ι] (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P) :
    Real.sqrt (variance (fun ω => ∑ i ∈ s, X i ω) P) ≤
      ∑ i ∈ s, Real.sqrt (variance (X i) P) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [variance_eq_integral aemeasurable_const]
    simp
  | @insert a s ha ih =>
    have hX_a : MemLp (X a) 2 P := hX a (Finset.mem_insert_self a s)
    have hX_s : ∀ i ∈ s, MemLp (X i) 2 P := fun i hi => hX i (Finset.mem_insert_of_mem hi)
    have hsum_memLp : MemLp (fun ω => ∑ i ∈ s, X i ω) 2 P := by
      simpa [Finset.sum_apply] using memLp_finsetSum s hX_s
    have hfn : (fun ω => ∑ i ∈ insert a s, X i ω) = fun ω => X a ω + ∑ i ∈ s, X i ω := by
      funext ω; rw [Finset.sum_insert ha]
    rw [hfn, Finset.sum_insert ha]
    exact (sqrt_variance_add_le hX_a hsum_memLp).trans (add_le_add le_rfl (ih hX_s))

private lemma variance_le_integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    variance X P ≤ ∫ ω, (X ω - c) ^ 2 ∂P := by
  set m : ℝ := ∫ ω, X ω ∂P
  have hXc : MemLp (fun ω => X ω - m) 2 P := hX.sub (memLp_const m)
  have hint_Xc : Integrable (fun ω => X ω - m) P := hXc.integrable one_le_two
  have hint_Xc2 : Integrable (fun ω => (X ω - m) ^ 2) P := hXc.integrable_sq
  have hzero : ∫ ω, (X ω - m) ∂P = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, one_smul]
    ring
  have hvar : variance X P = ∫ ω, (X ω - m) ^ 2 ∂P := variance_eq_integral hX.aemeasurable
  have hpt : (fun ω => (X ω - c) ^ 2) =
      fun ω => ((X ω - m) ^ 2 + (2 * (m - c)) * (X ω - m)) + (m - c) ^ 2 := by
    funext ω; ring
  have hint1 : Integrable (fun ω => (X ω - m) ^ 2 + (2 * (m - c)) * (X ω - m)) P :=
    hint_Xc2.add (hint_Xc.const_mul _)
  rw [hpt, integral_add hint1 (integrable_const _), integral_add hint_Xc2 (hint_Xc.const_mul _),
    integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul, ← hvar]
  linarith [sq_nonneg (m - c)]

private lemma variance_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hind : IndepFun X Y P) :
    variance (fun ω => X ω + Y ω) P = variance X P + variance Y P := by
  set μX : ℝ := ∫ ω, X ω ∂P
  set μY : ℝ := ∫ ω, Y ω ∂P
  let Xc : Ω → ℝ := fun ω => X ω - μX
  let Yc : Ω → ℝ := fun ω => Y ω - μY
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const μX)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const μY)
  have hXY : MemLp (fun ω => X ω + Y ω) 2 P := hX.add hY
  rw [variance_eq_integral hXY.aemeasurable, variance_eq_integral hX.aemeasurable,
    variance_eq_integral hY.aemeasurable]
  have hmean : ∫ ω, (X ω + Y ω) ∂P = μX + μY :=
    integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
  rw [hmean]
  have hpt : (fun ω => (X ω + Y ω - (μX + μY)) ^ 2) =
      fun ω => ((Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
    funext ω; simp only [Xc, Yc]; ring
  have hint_sqX : Integrable (fun ω => (Xc ω) ^ 2) P := hXc.integrable_sq
  have hint_sqY : Integrable (fun ω => (Yc ω) ^ 2) P := hYc.integrable_sq
  have hint_mul : Integrable (fun ω => Xc ω * Yc ω) P := hXc.integrable_mul hYc
  have hint1 : Integrable (fun ω => (Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) P :=
    hint_sqX.add (hint_mul.const_mul 2)
  rw [hpt, integral_add hint1 hint_sqY, integral_add hint_sqX (hint_mul.const_mul 2),
    integral_const_mul]
  have hindc : IndepFun Xc Yc P :=
    hind.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hcross : ∫ ω, Xc ω * Yc ω ∂P = (∫ ω, Xc ω ∂P) * ∫ ω, Yc ω ∂P :=
    hindc.integral_fun_mul_eq_mul_integral hXc.aestronglyMeasurable hYc.aestronglyMeasurable
  have hzeroX : ∫ ω, Xc ω ∂P = 0 := by
    simp only [Xc]
    rw [integral_sub (hX.integrable one_le_two) (integrable_const μX), integral_const,
      probReal_univ, one_smul]
    ring
  rw [hcross, hzeroX, zero_mul, mul_zero, add_zero]

private def drivenChainFin {F F' : Type*} (g : F → F' → F) (x₀ : F) :
    (k : ℕ) → (Fin k → F') → F
  | 0, _ => x₀
  | k + 1, v => g (drivenChainFin g x₀ k (fun i => v i.castSucc)) (v (Fin.last k))

private lemma measurable_drivenChainFin {F F' : Type*} [MeasurableSpace F] [MeasurableSpace F']
    {g : F → F' → F} (hg : Measurable (Function.uncurry g)) (x₀ : F) :
    ∀ k : ℕ, Measurable (drivenChainFin g x₀ k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_drivenChainFin hg x₀ k
      have h1 : Measurable (fun v : Fin (k + 1) → F' =>
          drivenChainFin g x₀ k (fun i => v i.castSucc)) :=
        ih.comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)
      have h2 : Measurable (fun v : Fin (k + 1) → F' => v (Fin.last k)) :=
        measurable_pi_apply (Fin.last k)
      exact hg.comp (h1.prodMk h2)

private lemma drivenChain_eq_drivenChainFin {Ω F F' : Type*} (g : F → F' → F) (x₀ : F)
    (U : ℤ → Ω → F') (s : ℤ) :
    ∀ (k : ℕ) (ω : Ω),
      drivenChain g x₀ U s k ω = drivenChainFin g x₀ k (fun i : Fin k => U (s + (i : ℤ)) ω)
  | 0, _ => rfl
  | k + 1, ω => by
      simp only [drivenChain, drivenChainFin, Fin.val_castSucc, Fin.val_last]
      rw [drivenChain_eq_drivenChainFin g x₀ U s k ω]

private lemma identDistrib_shift_fin {Ω F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'}
    (hmeas : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hident : ∀ i j, IdentDistrib (U i) (U j) P P)
    (a b : ℤ) (N : ℕ) :
    IdentDistrib (fun ω (j : Fin N) => U (a + ((j : ℕ) : ℤ)) ω)
      (fun ω (j : Fin N) => U (b + ((j : ℕ) : ℤ)) ω) P P := by
  have ha_inj : Function.Injective (fun j : Fin N => a + ((j : ℕ) : ℤ)) := by
    intro j₁ j₂ h
    exact Fin.ext (Int.ofNat.inj (add_left_cancel h))
  have hb_inj : Function.Injective (fun j : Fin N => b + ((j : ℕ) : ℤ)) := by
    intro j₁ j₂ h
    exact Fin.ext (Int.ofNat.inj (add_left_cancel h))
  have ha_indep : iIndepFun (fun j : Fin N => U (a + ((j : ℕ) : ℤ))) P :=
    hindep.precomp ha_inj
  have hb_indep : iIndepFun (fun j : Fin N => U (b + ((j : ℕ) : ℤ))) P :=
    hindep.precomp hb_inj
  have ha_meas : Measurable (fun ω (j : Fin N) => U (a + ((j : ℕ) : ℤ)) ω) :=
    measurable_pi_lambda _ fun j => hmeas (a + ((j : ℕ) : ℤ))
  have hb_meas : Measurable (fun ω (j : Fin N) => U (b + ((j : ℕ) : ℤ)) ω) :=
    measurable_pi_lambda _ fun j => hmeas (b + ((j : ℕ) : ℤ))
  have hmap_a : P.map (fun ω (j : Fin N) => U (a + ((j : ℕ) : ℤ)) ω) =
      Measure.pi (fun j : Fin N => P.map (U (a + ((j : ℕ) : ℤ)))) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun (j : Fin N) => (hmeas (a + ((j : ℕ) : ℤ))).aemeasurable)).mp ha_indep
  have hmap_b : P.map (fun ω (j : Fin N) => U (b + ((j : ℕ) : ℤ)) ω) =
      Measure.pi (fun j : Fin N => P.map (U (b + ((j : ℕ) : ℤ)))) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun (j : Fin N) => (hmeas (b + ((j : ℕ) : ℤ))).aemeasurable)).mp hb_indep
  refine ⟨ha_meas.aemeasurable, hb_meas.aemeasurable, ?_⟩
  rw [hmap_a, hmap_b]
  congr 1
  funext j
  exact (hident (a + ((j : ℕ) : ℤ)) (b + ((j : ℕ) : ℤ))).map_eq

private lemma indepFun_blocks {Ω F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'}
    (hmeas : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (a b : ℤ) (N₁ N₂ : ℕ) (hab : a + (N₁ : ℤ) ≤ b) :
    IndepFun (fun ω (j : Fin N₁) => U (a + ((j : ℕ) : ℤ)) ω)
      (fun ω (j : Fin N₂) => U (b + ((j : ℕ) : ℤ)) ω) P := by
  let S : Finset ℤ := Finset.Ico a (a + (N₁ : ℤ))
  let T : Finset ℤ := Finset.Ico b (b + (N₂ : ℤ))
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_Ico] at hxS hxT
    omega
  have hindST : IndepFun (fun ω (i : S) => U i ω) (fun ω (i : T) => U i ω) P :=
    hindep.indepFun_finset S T hST hmeas
  let φ : (S → F') → (Fin N₁ → F') := fun v j =>
    v ⟨a + ((j : ℕ) : ℤ), by simp [S]⟩
  let ψ : (T → F') → (Fin N₂ → F') := fun v j =>
    v ⟨b + ((j : ℕ) : ℤ), by simp [T]⟩
  have hφ : Measurable φ := measurable_pi_lambda _ fun j =>
    measurable_pi_apply (⟨a + ((j : ℕ) : ℤ), by simp [S]⟩ : S)
  have hψ : Measurable ψ := measurable_pi_lambda _ fun j =>
    measurable_pi_apply (⟨b + ((j : ℕ) : ℤ), by simp [T]⟩ : T)
  exact hindST.comp hφ hψ

private noncomputable def sigmaSeq (ν : ℕ → ℝ) (l : ℕ) : ℝ :=
  (Real.sqrt 2) ^ l *
    (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
      ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l))

private lemma sqrt_two_pow_sq (l : ℕ) : ((Real.sqrt 2) ^ l) ^ 2 = (2 : ℝ) ^ l := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sigmaSeq_term_nonneg (ν : ℕ → ℝ) (l i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ l) :
    0 ≤ Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) := by
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have hr_pos : 0 < (Real.sqrt 2) ^ l := pow_pos (Real.sqrt_pos.mpr (by norm_num)) l
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have hle : Real.sqrt i ≤ (Real.sqrt 2) ^ l := by
    have h1 : (i : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hi2
    rw [← sqrt_two_pow_sq l] at h1
    calc Real.sqrt i ≤ Real.sqrt (((Real.sqrt 2) ^ l) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (Real.sqrt 2) ^ l := Real.sqrt_sq (le_of_lt hr_pos)
  have hdiv : 1 / (Real.sqrt 2) ^ l ≤ 1 / Real.sqrt i :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hi_pos) hle
  linarith

private lemma sqrt_nu_zero_le_sigmaSeq (ν : ℕ → ℝ) (l : ℕ) :
    Real.sqrt (ν 0) ≤ sigmaSeq ν l := by
  unfold sigmaSeq
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (2 ^ l),
      Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) :=
    Finset.sum_nonneg fun i hi => by
      simp only [Finset.mem_Icc] at hi
      exact sigmaSeq_term_nonneg ν l i hi.1 hi.2
  have hge1 : 1 ≤ (Real.sqrt 2) ^ l :=
    one_le_pow₀ (by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact this)
  have h1 : Real.sqrt (ν 0) ≤
      Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) := by
    have : 0 ≤ (Real.sqrt 2 + 1) *
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) :=
      mul_nonneg (by positivity) hsum_nonneg
    linarith
  calc Real.sqrt (ν 0) = 1 * Real.sqrt (ν 0) := (one_mul _).symm
    _ ≤ (Real.sqrt 2) ^ l * Real.sqrt (ν 0) :=
        mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt 2) ^ l *
        (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
          ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.sqrt_nonneg _) l)

private lemma sigmaSeq_step (ν : ℕ → ℝ) (l : ℕ) :
    Real.sqrt 2 * sigmaSeq ν l + ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) ≤
      sigmaSeq ν (l + 1) := by
  unfold sigmaSeq
  set r : ℝ := (Real.sqrt 2) ^ l
  have hr_pos : 0 < r := pow_pos (Real.sqrt_pos.mpr (by norm_num)) l
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow : (Real.sqrt 2) ^ (l + 1) = Real.sqrt 2 * r := by
    rw [pow_succ, mul_comm]
  rw [hpow]
  have halg : Real.sqrt 2 * (r * (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / r))) +
      ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) =
      Real.sqrt 2 * r * (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2 * r))) := by
    have hsum_eq : Real.sqrt 2 * r * (Real.sqrt 2 + 1) *
          (∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / r)) +
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) =
        Real.sqrt 2 * r * (Real.sqrt 2 + 1) *
          ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2 * r)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoef : Real.sqrt 2 * r * (Real.sqrt 2 + 1) * (1 / Real.sqrt i - 1 / r) + 1 =
          Real.sqrt 2 * r * (Real.sqrt 2 + 1) * (1 / Real.sqrt i - 1 / (Real.sqrt 2 * r)) := by
        field_simp
        ring_nf
        rw [hs2_sq]
        ring
      calc Real.sqrt 2 * r * (Real.sqrt 2 + 1) *
              (Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / r)) + Real.sqrt (ν i)
          = Real.sqrt (ν i) *
              (Real.sqrt 2 * r * (Real.sqrt 2 + 1) * (1 / Real.sqrt i - 1 / r) + 1) := by ring
        _ = Real.sqrt (ν i) *
              (Real.sqrt 2 * r * (Real.sqrt 2 + 1) * (1 / Real.sqrt i - 1 / (Real.sqrt 2 * r))) := by
            rw [hcoef]
        _ = Real.sqrt 2 * r * (Real.sqrt 2 + 1) *
              (Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2 * r))) := by ring
    linarith
  rw [halg]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt hs2_pos) (le_of_lt hr_pos))
  refine add_le_add le_rfl ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))⟩
  · intro i hi _
    simp only [Finset.mem_Icc] at hi
    rw [← hpow]
    exact sigmaSeq_term_nonneg ν (l + 1) i hi.1 hi.2

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (h k : ℕ) (hk : 0 < k) :
    Real.sqrt (variance (fun ω => (1 / (k : ℝ)) *
        ∑ i ∈ Finset.Ico h (h + k), f (coupledChain g x₀ U i 0 ω)) P)
      ≤ 5 * nuBar ν 0 / Real.sqrt k := by
  -- Helper: E[(f(X_{i, m}) - f(X_{i, 0}))^2] ≤ ν(i)
  have hcoup_int : ∀ i m : ℕ,
      ∫ ω, (f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) ^ 2 ∂P ≤ ν i := fun i m => by
    have hB1 := (proposition_B_1 hM (i : ℤ) (m : ℤ) 0 (by omega) (by omega)).1
    have hident : IdentDistrib (fun ω => f (coupledChain g x₀ U i m ω))
        (fun ω => f (coupledChain g x₀ U (i + m : ℕ) 0 ω)) P P := by
      simpa [Function.comp_def, Nat.cast_add] using hB1.comp (hM.measurable_f.comp measurable_fst)
    have hmem_im : MemLp (fun ω => f (coupledChain g x₀ U i m ω)) 2 P :=
      hident.memLp_iff.mpr (hM.memLp_f (i + m))
    have hmem_diff : MemLp (fun ω => f (coupledChain g x₀ U i m ω) - f (coupledChain g x₀ U i 0 ω)) 2 P :=
      hmem_im.sub (hM.memLp_f i)
    have hcoup := hA1.coupling i m
    rw [← ofReal_integral_eq_lintegral_ofReal hmem_diff.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hcoup
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (hA1.seq.pos i))).mp hcoup
  -- Helper: Std(f(X_h)) ≤ √ν(0)
  have hsingle : ∀ h₀ : ℕ,
      Real.sqrt (variance (fun ω => f (coupledChain g x₀ U h₀ 0 ω)) P) ≤ Real.sqrt (ν 0) := fun h₀ => by
    have hB1 := (proposition_B_1 hM 0 (h₀ : ℤ) 0 (by omega) (by omega)).2
    have h0_eq : ∫ ω, (f (coupledChain g x₀ U h₀ 0 ω) - f x₀) ^ 2 ∂P ≤ ν 0 := by
      have hsymm : ∫ ω, (f (coupledChain g x₀ U 0 (h₀ : ℤ) ω) - f (coupledChain g x₀ U 0 0 ω)) ^ 2 ∂P ≤ ν 0 :=
        hcoup_int 0 h₀
      have hB1' := (proposition_B_1 hM 0 0 (h₀ : ℤ) (by omega) (by omega)).2
      -- Use proposition_B_1 with n=0, m=h₀, m'=0:
      -- E[(f(X_{0,0}) - f(X_{0,h₀}))^2] = E[(f(X_{h₀,-h₀}) - f(X_{h₀,0}))^2]
      have hX0 : ∀ ω, coupledChain g x₀ U 0 0 ω = x₀ := fun _ => rfl
      have hXhh : ∀ ω, coupledChain g x₀ U (0 + (h₀ : ℤ)) (0 - (h₀ : ℤ)) ω = x₀ := fun _ => by
        simp [coupledChain, drivenChain]
      have hsq_eq : (fun ω => (f (coupledChain g x₀ U h₀ 0 ω) - f x₀) ^ 2) =
          fun ω => (f (coupledChain g x₀ U (0 + (h₀ : ℤ)) (0 - (h₀ : ℤ)) ω) -
            f (coupledChain g x₀ U (0 + (h₀ : ℤ)) 0 ω)) ^ 2 := by
        funext ω
        rw [hXhh ω]
        simp only [zero_add]
        ring
      have hsq_eq2 : (fun ω => (f (coupledChain g x₀ U 0 0 ω) - f (coupledChain g x₀ U 0 (h₀ : ℤ) ω)) ^ 2) =
          fun ω => (f (coupledChain g x₀ U 0 (h₀ : ℤ) ω) - f (coupledChain g x₀ U 0 0 ω)) ^ 2 := by
        funext ω; ring
      rw [hsq_eq, ← hB1, hsq_eq2]
      exact hsymm
    have hvar_le : variance (fun ω => f (coupledChain g x₀ U h₀ 0 ω)) P ≤ ν 0 :=
      (variance_le_integral_sub_const_sq (hM.memLp_f h₀) (f x₀)).trans h0_eq
    exact Real.sqrt_le_sqrt hvar_le
  -- Main induction on l: for all h and k ≤ 2^l, Std(∑_{i=h}^{h+k-1} f(X_i)) ≤ σ_l
  have hind : ∀ l : ℕ, ∀ h₀ k₀ : ℕ, k₀ ≤ 2 ^ l →
      Real.sqrt (variance (fun ω => ∑ i ∈ Finset.Ico h₀ (h₀ + k₀), f (coupledChain g x₀ U i 0 ω)) P)
        ≤ sigmaSeq ν l := by
    intro l
    induction l with
    | zero =>
      intro h₀ k₀ hk₀
      have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
        rw [variance_eq_integral aemeasurable_const]
        simp only [integral_const, smul_eq_mul, mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Real.sqrt_zero]
        exact (Real.sqrt_nonneg (ν 0)).trans (sqrt_nu_zero_le_sigmaSeq ν 0)
      · have hsum1 : (fun ω => ∑ i ∈ Finset.Ico h₀ (h₀ + 1), f (coupledChain g x₀ U i 0 ω)) =
            fun ω => f (coupledChain g x₀ U h₀ 0 ω) := by
          funext ω; simp
        rw [hsum1]
        exact (hsingle h₀).trans (sqrt_nu_zero_le_sigmaSeq ν 0)
    | succ l ih =>
      intro h₀ k₀ hk₀
      by_cases hk1 : k₀ ≤ 1
      · have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
          rw [variance_eq_integral aemeasurable_const]
          simp only [integral_const, smul_eq_mul, mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, Real.sqrt_zero]
          exact (Real.sqrt_nonneg (ν 0)).trans (sqrt_nu_zero_le_sigmaSeq ν (l + 1))
        · have hsum1 : (fun ω => ∑ i ∈ Finset.Ico h₀ (h₀ + 1), f (coupledChain g x₀ U i 0 ω)) =
              fun ω => f (coupledChain g x₀ U h₀ 0 ω) := by
            funext ω; simp
          rw [hsum1]
          exact (hsingle h₀).trans (sqrt_nu_zero_le_sigmaSeq ν (l + 1))
      -- Case k₀ ≥ 2
      set j : ℕ := k₀ / 2
      have hj_pos : 1 ≤ j := by omega
      have hj_le : j ≤ 2 ^ l := by
        have : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
        omega
      have hkj_pos : 1 ≤ k₀ - j := by omega
      have hkj_le : k₀ - j ≤ 2 ^ l := by
        have : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
        omega
      let V₁ : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico h₀ (h₀ + j), f (coupledChain g x₀ U i 0 ω)
      let V₂ : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico (h₀ + j) (h₀ + k₀), f (coupledChain g x₀ U i 0 ω)
      let X' : ℕ → Ω → F := fun i ω =>
        coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) (1 - (h₀ : ℤ) - (j : ℤ)) ω
      let V'₂ : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico 1 (k₀ - j + 1), f (X' i ω)
      let V'₂_ref : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico 1 (1 + (k₀ - j)), f (coupledChain g x₀ U i 0 ω)
      -- Express V₁ and V'₂ as measurable functions of disjoint blocks of U
      set N₁ : ℕ := h₀ + j - 1
      set N₂ : ℕ := k₀ - j
      let Φ₁ : (Fin N₁ → F') → ℝ := fun v =>
        ∑ i ∈ Finset.Ico h₀ (h₀ + j),
          if hi : i ≤ N₁ then f (drivenChainFin g x₀ i (fun t : Fin i => v ⟨t.1, by omega⟩)) else 0
      let Φ₂ : (Fin N₂ → F') → ℝ := fun v =>
        ∑ i ∈ Finset.Ico 1 (N₂ + 1),
          if hi : i ≤ N₂ then f (drivenChainFin g x₀ i (fun t : Fin i => v ⟨t.1, by omega⟩)) else 0
      have hΦ₁_meas : Measurable Φ₁ := by
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : i ≤ N₁
        · simp only [dif_pos hi]
          exact hM.measurable_f.comp ((measurable_drivenChainFin hM.measurable_g x₀ i).comp
            (measurable_pi_lambda _ fun t => measurable_pi_apply (⟨t.1, by omega⟩ : Fin N₁)))
        · simp only [dif_neg hi]; exact measurable_const
      have hΦ₂_meas : Measurable Φ₂ := by
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : i ≤ N₂
        · simp only [dif_pos hi]
          exact hM.measurable_f.comp ((measurable_drivenChainFin hM.measurable_g x₀ i).comp
            (measurable_pi_lambda _ fun t => measurable_pi_apply (⟨t.1, by omega⟩ : Fin N₂)))
        · simp only [dif_neg hi]; exact measurable_const
      have hV₁_eq : V₁ = Φ₁ ∘ (fun ω (t : Fin N₁) => U (0 + ((t : ℕ) : ℤ)) ω) := by
        funext ω
        simp only [Function.comp_apply, V₁, Φ₁]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_Ico] at hi
        have hiN : i ≤ N₁ := by omega
        rw [dif_pos hiN]
        congr 1
        simp only [coupledChain, neg_zero, add_zero, Int.toNat_natCast]
        rw [drivenChain_eq_drivenChainFin]
      have hV'₂_eq : V'₂ = Φ₂ ∘ (fun ω (t : Fin N₂) => U ((N₁ : ℤ) + ((t : ℕ) : ℤ)) ω) := by
        funext ω
        simp only [Function.comp_apply, V'₂, Φ₂, X', N₂]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_Ico] at hi
        have hiN : i ≤ k₀ - j := by omega
        rw [dif_pos hiN]
        congr 1
        simp only [coupledChain]
        have hstep : (((h₀ + j + i - 1 : ℕ) : ℤ) + (1 - (h₀ : ℤ) - (j : ℤ))).toNat = i := by omega
        have hstart : -(1 - (h₀ : ℤ) - (j : ℤ)) = (N₁ : ℤ) := by omega
        rw [hstep, hstart, drivenChain_eq_drivenChainFin]
      have hV'₂_ref_eq : V'₂_ref = Φ₂ ∘ (fun ω (t : Fin N₂) => U (0 + ((t : ℕ) : ℤ)) ω) := by
        funext ω
        simp only [Function.comp_apply, V'₂_ref, Φ₂, N₂]
        rw [show 1 + (k₀ - j) = k₀ - j + 1 by omega]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_Ico] at hi
        have hiN : i ≤ k₀ - j := by omega
        rw [dif_pos hiN]
        congr 1
        simp only [coupledChain, neg_zero, add_zero, Int.toNat_natCast]
        rw [drivenChain_eq_drivenChainFin]
      -- IdentDistrib V'₂ V'₂_ref
      have hV'₂_ident : IdentDistrib V'₂ V'₂_ref P P := by
        rw [hV'₂_eq, hV'₂_ref_eq]
        exact (identDistrib_shift_fin hM.measurable_U hM.iIndep_U hM.identDistrib_U (N₁ : ℤ) 0 N₂).comp hΦ₂_meas
      -- IndepFun V₁ V'₂
      have hind_V1_V'2 : IndepFun V₁ V'₂ P := by
        rw [hV₁_eq, hV'₂_eq]
        exact (indepFun_blocks hM.measurable_U hM.iIndep_U 0 (N₁ : ℤ) N₁ N₂ (by omega)).comp hΦ₁_meas hΦ₂_meas
      -- MemLp facts
      have hV₁_memLp : MemLp V₁ 2 P := by
        simpa [V₁, Finset.sum_apply] using memLp_finsetSum (Finset.Ico h₀ (h₀ + j)) fun i _ => hM.memLp_f i
      have hV₂_memLp : MemLp V₂ 2 P := by
        simpa [V₂, Finset.sum_apply] using memLp_finsetSum (Finset.Ico (h₀ + j) (h₀ + k₀)) fun i _ => hM.memLp_f i
      have hV'₂_ref_memLp : MemLp V'₂_ref 2 P := by
        simpa [V'₂_ref, Finset.sum_apply] using memLp_finsetSum (Finset.Ico 1 (1 + (k₀ - j))) fun i _ => hM.memLp_f i
      have hV'₂_memLp : MemLp V'₂ 2 P := hV'₂_ident.memLp_iff.mpr hV'₂_ref_memLp
      -- Variance bound on V₁ + V'₂
      have hstd_V1 : Real.sqrt (variance V₁ P) ≤ sigmaSeq ν l := ih h₀ j hj_le
      have hstd_V'2 : Real.sqrt (variance V'₂ P) ≤ sigmaSeq ν l := by
        rw [hV'₂_ident.variance_eq]
        exact ih 1 (k₀ - j) hkj_le
      have hσl_nonneg : 0 ≤ sigmaSeq ν l := (Real.sqrt_nonneg _).trans (sqrt_nu_zero_le_sigmaSeq ν l)
      have hvar_V1 : variance V₁ P ≤ (sigmaSeq ν l) ^ 2 := by
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hstd_V1
        rw [Real.mul_self_sqrt (variance_nonneg _ _)] at hsq
        simpa [sq] using hsq
      have hvar_V'2 : variance V'₂ P ≤ (sigmaSeq ν l) ^ 2 := by
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hstd_V'2
        rw [Real.mul_self_sqrt (variance_nonneg _ _)] at hsq
        simpa [sq] using hsq
      have hstd_sum_ind : Real.sqrt (variance (fun ω => V₁ ω + V'₂ ω) P) ≤ Real.sqrt 2 * sigmaSeq ν l := by
        rw [variance_add_of_indepFun hV₁_memLp hV'₂_memLp hind_V1_V'2]
        have hle : variance V₁ P + variance V'₂ P ≤ (Real.sqrt 2 * sigmaSeq ν l) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        calc Real.sqrt (variance V₁ P + variance V'₂ P)
            ≤ Real.sqrt ((Real.sqrt 2 * sigmaSeq ν l) ^ 2) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt 2 * sigmaSeq ν l := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hσl_nonneg)
      -- Bound on Std(V₂ - V'₂)
      have hV₂_reindex : ∀ ω, V₂ ω =
          ∑ i ∈ Finset.Ico 1 (k₀ - j + 1), f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) := fun ω => by
        simp only [V₂]
        refine Finset.sum_bij (fun a _ => a - (h₀ + j) + 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb
          refine ⟨h₀ + j + b - 1, ?_, by omega⟩
          simp only [Finset.mem_Ico]; omega
        · intro a ha; simp only [Finset.mem_Ico] at ha
          congr 2; omega
      have hdiff_eq : (fun ω => V₂ ω - V'₂ ω) =
          fun ω => ∑ i ∈ Finset.Ico 1 (k₀ - j + 1),
            (f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) := by
        funext ω
        rw [hV₂_reindex ω]
        simp only [V'₂, Finset.sum_sub_distrib]
      have hterm_memLp : ∀ i ∈ Finset.Ico 1 (k₀ - j + 1),
          MemLp (fun ω => f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) 2 P := by
        intro i hi
        simp only [Finset.mem_Ico] at hi
        have hB1 := (proposition_B_1 hM ((h₀ + j + i - 1 : ℕ) : ℤ) (1 - (h₀ : ℤ) - (j : ℤ)) 0
          (by omega) (by omega)).1
        have hX'i_ident : IdentDistrib (fun ω => f (X' i ω))
            (fun ω => f (coupledChain g x₀ U i 0 ω)) P P := by
          have hcomp := hB1.comp (hM.measurable_f.comp measurable_fst)
          have hadd : ((h₀ + j + i - 1 : ℕ) : ℤ) + (1 - (h₀ : ℤ) - (j : ℤ)) = (i : ℤ) := by omega
          simpa [Function.comp_def, X', hadd] using hcomp
        exact (hM.memLp_f (h₀ + j + i - 1)).sub (hX'i_ident.memLp_iff.mpr (hM.memLp_f i))
      have hstd_diff : Real.sqrt (variance (fun ω => V₂ ω - V'₂ ω) P) ≤
          ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) := by
        rw [hdiff_eq]
        calc Real.sqrt (variance (fun ω => ∑ i ∈ Finset.Ico 1 (k₀ - j + 1),
                (f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω))) P)
            ≤ ∑ i ∈ Finset.Ico 1 (k₀ - j + 1),
                Real.sqrt (variance (fun ω =>
                  f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) P) :=
              sqrt_variance_finset_sum_le _ _ hterm_memLp
          _ ≤ ∑ i ∈ Finset.Ico 1 (k₀ - j + 1), Real.sqrt (ν i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simp only [Finset.mem_Ico] at hi
              have hvar_le_sq : variance (fun ω =>
                    f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) P ≤
                  ∫ ω, (f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) ^ 2 ∂P := by
                have := variance_le_integral_sub_const_sq (hterm_memLp i (Finset.mem_Ico.mpr hi)) 0
                simpa using this
              have hB1 := (proposition_B_1 hM ((h₀ + j + i - 1 : ℕ) : ℤ) (1 - (h₀ : ℤ) - (j : ℤ)) 0
                (by omega) (by omega)).2
              have hadd : ((h₀ + j + i - 1 : ℕ) : ℤ) + (1 - (h₀ : ℤ) - (j : ℤ)) = (i : ℤ) := by omega
              have hsub : (0 : ℤ) - (1 - (h₀ : ℤ) - (j : ℤ)) = ((h₀ + j - 1 : ℕ) : ℤ) := by omega
              have hB1' : ∫ ω, (f (coupledChain g x₀ U ((h₀ + j + i - 1 : ℕ) : ℤ) 0 ω) - f (X' i ω)) ^ 2 ∂P =
                  ∫ ω, (f (coupledChain g x₀ U i ((h₀ + j - 1 : ℕ) : ℤ) ω) -
                    f (coupledChain g x₀ U i 0 ω)) ^ 2 ∂P := by
                simpa only [X', hadd, hsub] using hB1
              exact Real.sqrt_le_sqrt (hvar_le_sq.trans (hB1' ▸ hcoup_int i (h₀ + j - 1)))
          _ ≤ ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.sqrt_nonneg _)
              intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
      -- Combine: ∑_{h₀}^{h₀+k₀-1} = (V₁ + V'₂) + (V₂ - V'₂)
      have htotal_eq : (fun ω => ∑ i ∈ Finset.Ico h₀ (h₀ + k₀), f (coupledChain g x₀ U i 0 ω)) =
          fun ω => (V₁ ω + V'₂ ω) + (V₂ ω - V'₂ ω) := by
        funext ω
        have hsplit : ∑ i ∈ Finset.Ico h₀ (h₀ + k₀), f (coupledChain g x₀ U i 0 ω) = V₁ ω + V₂ ω :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        linarith
      rw [htotal_eq]
      exact (sqrt_variance_add_le (hV₁_memLp.add hV'₂_memLp) (hV₂_memLp.sub hV'₂_memLp)).trans
        ((add_le_add hstd_sum_ind hstd_diff).trans (sigmaSeq_step ν l))
  -- Choose l minimal with k ≤ 2^l, so 2^l ≤ 2 * k
  have hex : ∃ l : ℕ, k ≤ 2 ^ l := ⟨k, Nat.le_of_lt Nat.lt_two_pow_self⟩
  classical
  set l : ℕ := Nat.find hex
  have hk_le_pow : k ≤ 2 ^ l := Nat.find_spec hex
  have hpow_le_2k : 2 ^ l ≤ 2 * k := by
    cases hl : l with
    | zero => omega
    | succ m =>
      have hlt : ¬(k ≤ 2 ^ m) := Nat.find_min hex (by omega)
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  have hind_k := hind l h k hk_le_pow
  -- Bound sigmaSeq ν l ≤ 5 * √k * nuBar ν 0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_le : (Real.sqrt 2) ^ l ≤ Real.sqrt 2 * Real.sqrt k := by
    have h1 : ((Real.sqrt 2) ^ l) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt k) ^ 2 := by
      rw [sqrt_two_pow_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (le_of_lt hk_pos)]
      exact_mod_cast hpow_le_2k
    calc (Real.sqrt 2) ^ l = Real.sqrt (((Real.sqrt 2) ^ l) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) l)).symm
      _ ≤ Real.sqrt ((Real.sqrt 2 * Real.sqrt k) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Real.sqrt k := Real.sqrt_sq (by positivity)
  have hterm_le : ∀ i ∈ Finset.Icc 1 (2 ^ l),
      Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) ≤
        Real.sqrt 2 * Real.sqrt (ν i / ((i : ℝ) + 1)) := fun i hi => by
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have h1 : 1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l ≤ 1 / Real.sqrt i := by
      have : 0 ≤ 1 / (Real.sqrt 2) ^ l := by positivity
      linarith
    have h2 : 1 / Real.sqrt i ≤ Real.sqrt 2 / Real.sqrt ((i : ℝ) + 1) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hi_pos) (Real.sqrt_pos.mpr (by linarith))]
      rw [one_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
      linarith
    calc Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l)
        ≤ Real.sqrt (ν i) * (1 / Real.sqrt i) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (ν i) * (Real.sqrt 2 / Real.sqrt ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (Real.sqrt (ν i) / Real.sqrt ((i : ℝ) + 1)) := by ring
      _ = Real.sqrt 2 * Real.sqrt (ν i / ((i : ℝ) + 1)) := by
          rw [Real.sqrt_div (le_of_lt (hA1.seq.pos i))]
  have hinner_le : Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
        ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) ≤
      (2 + Real.sqrt 2) * ∑ i ∈ Finset.Icc 0 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 (2 ^ l),
          Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) ≤
        Real.sqrt 2 * ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hcoef : (Real.sqrt 2 + 1) * Real.sqrt 2 = 2 + Real.sqrt 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    have hIcc_split : ∑ i ∈ Finset.Icc 0 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) =
        Real.sqrt (ν 0) + ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) := by
      have hmem : (0 : ℕ) ∉ Finset.Icc 1 (2 ^ l) := by simp
      have hset : Finset.Icc 0 (2 ^ l) = insert 0 (Finset.Icc 1 (2 ^ l)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert hmem]
      simp
    have h0_le : Real.sqrt (ν 0) ≤ (2 + Real.sqrt 2) * Real.sqrt (ν 0) := by
      have : (1 : ℝ) ≤ 2 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg (2 : ℝ)]
      nlinarith [Real.sqrt_nonneg (ν 0)]
    have hmul1 : (Real.sqrt 2 + 1) *
          ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) ≤
        (2 + Real.sqrt 2) * ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) := by
      calc (Real.sqrt 2 + 1) *
              ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l)
          ≤ (Real.sqrt 2 + 1) *
              (Real.sqrt 2 * ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = (2 + Real.sqrt 2) * ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) := by
            rw [← mul_assoc, hcoef]
    rw [hIcc_split, mul_add]
    linarith
  have hfin_le_nuBar : ∑ i ∈ Finset.Icc 0 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1)) ≤ nuBar ν 0 := by
    unfold nuBar
    have hsumm : Summable (fun i : ℕ => Real.sqrt (ν (i + 0) / (((i + 0 : ℕ) : ℝ) + 1))) := by
      simpa using hA1.seq.summable_sqrt
    have hle := hsumm.sum_le_tsum (Finset.Icc 0 (2 ^ l)) (fun _ _ => Real.sqrt_nonneg _)
    simpa using hle
  have hinner_nonneg : 0 ≤ Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
      ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l) := by
    refine add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg fun i hi => by
      simp only [Finset.mem_Icc] at hi
      exact sigmaSeq_term_nonneg ν l i hi.1 hi.2
  have hsigma_le : sigmaSeq ν l ≤ 5 * nuBar ν 0 * Real.sqrt k := by
    unfold sigmaSeq
    have h1 : (Real.sqrt 2) ^ l *
          (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
            ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l)) ≤
        (Real.sqrt 2 * Real.sqrt k) * ((2 + Real.sqrt 2) * nuBar ν 0) := by
      calc (Real.sqrt 2) ^ l *
              (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
                ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l))
          ≤ (Real.sqrt 2 * Real.sqrt k) *
              (Real.sqrt (ν 0) + (Real.sqrt 2 + 1) *
                ∑ i ∈ Finset.Icc 1 (2 ^ l), Real.sqrt (ν i) * (1 / Real.sqrt i - 1 / (Real.sqrt 2) ^ l)) :=
            mul_le_mul_of_nonneg_right hr_le hinner_nonneg
        _ ≤ (Real.sqrt 2 * Real.sqrt k) *
              ((2 + Real.sqrt 2) * ∑ i ∈ Finset.Icc 0 (2 ^ l), Real.sqrt (ν i / ((i : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hinner_le (by positivity)
        _ ≤ (Real.sqrt 2 * Real.sqrt k) * ((2 + Real.sqrt 2) * nuBar ν 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin_le_nuBar (by positivity))
              (by positivity)
    have hconst : Real.sqrt 2 * (2 + Real.sqrt 2) ≤ 5 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      nlinarith [hs2, hs2_le]
    have hnu_nonneg : 0 ≤ nuBar ν 0 := tsum_nonneg fun _ => Real.sqrt_nonneg _
    have h2 : (Real.sqrt 2 * Real.sqrt k) * ((2 + Real.sqrt 2) * nuBar ν 0) ≤
        5 * nuBar ν 0 * Real.sqrt k := by
      have heq : (Real.sqrt 2 * Real.sqrt k) * ((2 + Real.sqrt 2) * nuBar ν 0) =
          (Real.sqrt 2 * (2 + Real.sqrt 2)) * (nuBar ν 0 * Real.sqrt k) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right hconst (mul_nonneg hnu_nonneg (Real.sqrt_nonneg (k : ℝ)))
      linarith
    exact h1.trans h2
  -- Scale by 1 / k
  rw [variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hscaled := mul_le_mul_of_nonneg_left (hind_k.trans hsigma_le) (show 0 ≤ 1 / (k : ℝ) by positivity)
  have hsimp : 1 / (k : ℝ) * (5 * nuBar ν 0 * Real.sqrt k) = 5 * nuBar ν 0 / Real.sqrt k := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hsk_ne : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
    have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (le_of_lt hk_pos)
    field_simp
    rw [hsk2]
    ring
  linarith
