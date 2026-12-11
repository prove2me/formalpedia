-- Prove2me | solution 1 for Mata2024.Bridges.infiniteNegativeActivityEarlyJumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:56.081025+00:00
-- url     : https://prove2.me/submissions/9f38409e-162e-4bef-8558-290cbb2eb16f

import Theorems.hex_57.hex_d5.Thm_Mata2024_Bridges_levyNegativeFiniteBand
import Theorems.hex_8c.hex_81.Thm_Mata2024_Bridges_originalNegativeBandZeroCount
import Theorems.hex_23.hex_9d.Thm_Mata2024_Bridges_negativeBandCountZeroWithoutEarlyJump
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hinf : M.ν (Iio (0:ℝ)) = ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0<T → ∃ t : ℝ≥0, 0<t ∧ t<T ∧ ∃ l : ℝ,
      Tendsto (fun s => M.X s ω) (𝓝[<] t) (𝓝 l) ∧ M.X t ω < l := by
  let a (n : ℕ) := -(1/((n:ℝ)+1))
  have ha (n : ℕ) : a n < 0 := neg_neg_of_pos (by positivity)
  have hMon : Monotone (fun n => Iic (a n)) := by
    intro m n h
    apply Iic_subset_Iic.mpr
    dsimp [a]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl))
  have hu : (⋃ n,Iic (a n)) = Iio 0 := by
    ext x
    simp only [mem_iUnion,mem_Iic,mem_Iio]
    constructor
    · rintro ⟨n,h⟩
      exact h.trans_lt (ha n)
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (1/(-x))
      refine ⟨n,?_⟩
      have H : 1/((n:ℝ)+1) ≤ -x := by
        apply (div_le_iff₀ (by positivity)).mpr
        have h := (div_lt_iff₀ (neg_pos.mpr hx)).mp hn
        nlinarith
      exact (le_neg.mpr H)
  have hSup : (⨆ n, M.ν (Iic (a n))) = ⊤ := by rw [← hMon.measure_iUnion,hu,hinf]
  have hLarge (k : ℕ) : ∃ n, (k:ℝ) ≤ (M.ν (Iic (a n))).toReal := by
    have H : ∃ n, (k:ℝ≥0∞) < M.ν (Iic (a n)) := by
      by_contra! h
      have hh := iSup_le h
      rw [hSup] at hh
      exact ENNReal.natCast_ne_top _ (top_le_iff.mp hh)
    obtain ⟨n,hn⟩ := H
    exact ⟨n,by simpa using ENNReal.toReal_mono (Mata2024.Bridges.levyNegativeFiniteBand M _ (ha n)).ne hn.le⟩
  let Good (T : ℝ≥0) (ω : Ω) : Prop := ∃ t : ℝ≥0, 0<t ∧ t<T ∧ ∃ l : ℝ,
    Tendsto (fun s => M.X s ω) (𝓝[<] t) (𝓝 l) ∧ M.X t ω < l
  have H (T : ℝ≥0) (hT : 0<T) : ∀ᵐ ω ∂P, Good T ω := by
    let U : ℝ≥0 := T/2
    have hUT : U<T := (div_lt_iff₀ (by norm_num)).mpr (by simpa [mul_two] using lt_add_of_pos_right T hT)
    have hU : 0 < (U:ℝ) := by change 0 < (T:ℝ)/2; exact div_pos (by exact_mod_cast hT) (by norm_num)
    let B : Set Ω := {ω | ¬ Good T ω}
    have hBound (k : ℕ) : P B ≤ ENNReal.ofReal (Real.exp (-((U:ℝ)*(k:ℝ)))) := by
      obtain ⟨n,hn⟩ := hLarge k
      let S := Ioc (0:ℝ) (U:ℝ) ×ˢ Iic (a n)
      have hN : P B ≤ P {ω | pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω S = 0} := by
        apply measure_mono_ae
        filter_upwards [M.levy.cadlag_ae] with ω ho hb
        exact Mata2024.Bridges.negativeBandCountZeroWithoutEarlyJump
          (fun t => M.X t ω) ho T U hUT (a n) (ha n) hb
      exact hN.trans ((Mata2024.Bridges.originalNegativeBandZeroCount M U (a n) (ha n)).trans_le
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hn hU.le)))))
    have hLim : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (-((U:ℝ)*(k:ℝ))))) atTop (𝓝 0) := by
      have h : Tendsto (fun k : ℕ => (Real.exp (-(U:ℝ)))^k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hU))
      have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
      simpa only [Function.comp_def,← Real.exp_nat_mul,neg_mul,mul_neg,mul_comm (U:ℝ),ENNReal.ofReal_zero] using H
    have hz : P B ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hBound)
    exact ae_iff.mpr (le_antisymm hz bot_le)
  have hQ (q : ℚ) : ∀ᵐ ω ∂P, 0<(q:ℝ).toNNReal → Good (q:ℝ).toNNReal ω := by
    by_cases h : 0<(q:ℝ).toNNReal
    · exact (H _ h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hz => (h hz).elim)
  filter_upwards [ae_all_iff.mpr hQ] with ω ho T hT
  obtain ⟨q,hq,ht⟩ := exists_rat_btwn (show (0:ℝ)<T by exact_mod_cast hT)
  have hpos : 0<(q:ℝ).toNNReal := Real.toNNReal_pos.mpr hq
  have hlt : (q:ℝ).toNNReal<T := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hq.le]; exact ht
  obtain ⟨s,hs,hq',l,hl,he⟩ := ho q hpos
  exact ⟨s,hs,hq'.trans hlt,l,hl,he⟩
