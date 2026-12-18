-- Prove2me | solution 1 for CreativeOwnership.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:03.074684+00:00
-- url     : https://prove2.me/submissions/7e4bc13d-b5b8-4507-8e3f-1ce130cbc302

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process

open MeasureTheory Filter CreativeOwnership

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0)))
    (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (hr : ∀ n : ℕ, 0 < K * Real.log n / n → K * Real.log n / n ≤ 1 →
      0 ≤ r n ∧ (P {ω | r n < ‖X 0 ω‖}).toReal = K * Real.log n / n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖X n ω‖ ≤ (1 + δ) * r (n + 1) := by
  set q : ℕ → ℝ := fun m => K * Real.log m / m with hqdef
  set η : ℝ := δ / (2 * (1 + δ)) with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hηdef, div_lt_one (by positivity)]; linarith
  -- bound q m ≤ K/η * m^(η-1)
  have hqb : ∀ m : ℕ, 0 < m → q m ≤ K / η * (m : ℝ) ^ (η - 1) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog : Real.log m ≤ (m : ℝ) ^ η / η := Real.log_le_rpow_div hm'.le hη
    have h1 : K * Real.log m ≤ K * ((m : ℝ) ^ η / η) := mul_le_mul_of_nonneg_left hlog hK.le
    rw [Real.rpow_sub_one hm'.ne']
    calc q m = K * Real.log m / m := rfl
      _ ≤ K * ((m : ℝ) ^ η / η) / m := div_le_div_of_nonneg_right h1 hm'.le
      _ = K / η * ((m : ℝ) ^ η / m) := by ring
  -- eventually 0 < q m ≤ 1
  have hev : ∀ᶠ m : ℕ in atTop, 0 < q m ∧ q m ≤ 1 := by
    have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (η - 1)) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1 - η) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, neg_sub] using this
    have hpos : (0 : ℝ) < η / K := by positivity
    filter_upwards [ht.eventually (gt_mem_nhds hpos), eventually_ge_atTop 2] with m hm hm2
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    refine ⟨?_, ?_⟩
    · have : 0 < Real.log m := Real.log_pos (by linarith)
      exact div_pos (mul_pos hK this) (by linarith)
    · calc q m ≤ K / η * (m : ℝ) ^ (η - 1) := hqb m (by omega)
        _ ≤ K / η * (η / K) := by gcongr
        _ = 1 := by field_simp
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  have hr' : ∀ n, N0 ≤ n → 0 ≤ r (n + 1) ∧
      (P {ω | r (n + 1) < ‖X 0 ω‖}).toReal = q (n + 1) := by
    intro n hn
    have := hN0 (n + 1) (by omega)
    exact hr (n + 1) this.1 this.2
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · -- dimension zero: norms vanish
    subst hd0
    refine Filter.Eventually.of_forall (fun ω => ?_)
    filter_upwards [eventually_ge_atTop N0] with n hn
    have h0 : X n ω = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    have := (hr' n hn).1
    positivity
  · -- dimension ≥ 1
    have hXm := hX.measurable
    set μ := P.map (X 0) with hμ
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hXm 0).aemeasurable
    have hmeasS : ∀ a : ℝ, MeasurableSet {x : Creation d | a < ‖x‖} :=
      fun a => measurableSet_lt measurable_const measurable_norm
    have hPμ : ∀ n a, P {ω | a < ‖X n ω‖} = μ {x | a < ‖x‖} := by
      intro n a
      rw [hμ, Measure.map_apply (hXm 0) (hmeasS a)]
      exact (hX.identDistrib n).measure_mem_eq (hmeasS a)
    -- F̄(0) = 1
    have hF0 : (μ {x : Creation d | (0 : ℝ) < ‖x‖}).toReal = 1 := by
      haveI : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      have hsing : μ {0} = 0 := by
        obtain ⟨f, hf, -, hμf⟩ := hX.positiveDensity
        rw [← hμ] at hμf
        rw [hμf]
        exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
      have hset : {x : Creation d | (0 : ℝ) < ‖x‖} = ({0} : Set (Creation d))ᶜ := by
        ext x; simp [norm_pos_iff]
      rw [hset, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), hsing]
      simp
    -- tail bound
    have hbound : ∀ n, N0 ≤ n →
        P {ω | (1 + δ) * r (n + 1) < ‖X n ω‖} ≤ ENNReal.ofReal (q (n + 1) ^ (1 + δ)) := by
      intro n hn
      obtain ⟨hr0, hrq⟩ := hr' n hn
      obtain ⟨hq0, hq1⟩ := hN0 (n + 1) (by omega)
      rw [hPμ, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      apply ENNReal.ofReal_le_ofReal
      set t := r (n + 1)
      have hqt : (μ {x | t < ‖x‖}).toReal = q (n + 1) := by rw [← hPμ 0 t]; exact hrq
      have hcc : ConcaveOn ℝ (Set.Ici 0)
          (fun t : ℝ => Real.log (μ {x : Creation d | t < ‖x‖}).toReal) := hult.1
      have h1d : (0:ℝ) < 1 + δ := by linarith
      have hconc := hcc.2
        (show (1 + δ) * t ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (by positivity))
        (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl)
        (show (0:ℝ) ≤ 1 / (1 + δ) by positivity) (show (0:ℝ) ≤ δ / (1 + δ) by positivity)
        (by field_simp)
      simp only [smul_eq_mul, mul_zero, add_zero] at hconc
      have harg : 1 / (1 + δ) * ((1 + δ) * t) = t := by field_simp
      rw [harg, hF0, Real.log_one, mul_zero, add_zero, hqt] at hconc
      set F := (μ {x | (1 + δ) * t < ‖x‖}).toReal
      have hFle : Real.log F ≤ (1 + δ) * Real.log (q (n + 1)) := by
        have h1d : (0:ℝ) < 1 + δ := by linarith
        have := mul_le_mul_of_nonneg_left hconc h1d.le
        rwa [← mul_assoc, mul_one_div_cancel h1d.ne', one_mul] at this
      rcases (ENNReal.toReal_nonneg : 0 ≤ F).eq_or_lt with hF | hF
      · rw [show F = 0 from hF.symm]; positivity
      · rw [Real.rpow_def_of_pos hq0]
        calc F = Real.exp (Real.log F) := (Real.exp_log hF).symm
          _ ≤ Real.exp (Real.log (q (n + 1)) * (1 + δ)) := by
            apply Real.exp_le_exp.mpr; linarith
    -- summable majorant
    set p : ℝ := (η - 1) * (1 + δ) with hp
    have hp1 : p < -1 := by
      rw [hp, hηdef]
      have h1d : (0:ℝ) < 1 + δ := by linarith
      have : (δ / (2 * (1 + δ)) - 1) * (1 + δ) = -(1 + δ / 2) := by field_simp; ring
      rw [this]; linarith
    set C : ℝ := (K / η) ^ (1 + δ)
    set b : ℕ → ℝ := fun n => C * ((n + 1 : ℕ) : ℝ) ^ p
    have hbsum : Summable b := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp1)
      exact h.mul_left C
    have hqb' : ∀ n, q (n + 1) ^ (1 + δ) ≤ b n := by
      intro n
      have hm' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hq0 : 0 ≤ q (n + 1) := by
        simp only [hqdef]
        apply div_nonneg (mul_nonneg hK.le (Real.log_nonneg ?_)) hm'.le
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      calc q (n + 1) ^ (1 + δ) ≤ (K / η * ((n + 1 : ℕ) : ℝ) ^ (η - 1)) ^ (1 + δ) :=
            Real.rpow_le_rpow hq0 (hqb (n + 1) (Nat.succ_pos n)) (by positivity)
        _ = b n := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm'.le]
    set s : ℕ → Set Ω := fun n => if N0 ≤ n then {ω | (1 + δ) * r (n + 1) < ‖X n ω‖} else ∅
    have hs_le : ∀ n, P (s n) ≤ ENNReal.ofReal (b n) := by
      intro n
      by_cases hn : N0 ≤ n
      · simp only [s, if_pos hn]
        exact (hbound n hn).trans (ENNReal.ofReal_le_ofReal (hqb' n))
      · simp [s, if_neg hn]
    have htsum : (∑' n, P (s n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hbsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    filter_upwards [hω, eventually_ge_atTop N0] with n hn hnN
    simp only [s, if_pos hnN, Set.mem_setOf_eq, not_lt] at hn
    exact hn
