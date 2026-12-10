-- Prove2me | solution 1 for Mata2024.lemma3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:14:21.488023+00:00
-- url     : https://prove2.me/submissions/23c3523a-b779-4888-9907-da9a5a34ae77
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2e.hex_ce.Thm_Noba2021_Bridges_cashExhaustion
import Theorems.hex_54.hex_8c.Thm_Noba2021_Bridges_cashLimitOrder
import Theorems.hex_03.hex_f4.Thm_Mata2024_verification_finite
import Theorems.hex_be.hex_b3.Thm_Mata2024_Bridges_terminalRewardExhaustion
import Theorems.hex_c6.hex_26.Thm_Mata2024_Bridges_terminalCashRepack
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) :
  ∀ x : ℝ, terminalOpt M q r β x w ≤ (f x : EReal) := by
  intro x
  unfold terminalOpt
  apply iSup_le
  intro ⟨π,hπ⟩
  let α := q+r
  have ha : 0 < α := add_pos hq hr
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  let L (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (Real.exp (-α*t))
    ∂(pathMeasure (fun s => π.L s ω)) ∂P
  let R (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (Real.exp (-α*t))
    ∂(pathMeasure (fun s => π.R s ω)) ∂P
  let A (t : ℝ) (ω : Ω) := Real.exp (-α*t)*w (reserve M x π t.toNNReal ω)
  let Wp (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (A t ω) ∂volume ∂P
  let Wn (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (-A t ω) ∂volume ∂P
  let Pp := ∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (A t ω) ∂volume ∂P
  let Pn := ∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (-A t ω) ∂volume ∂P
  let Pf := dividendNPV P α π
  let Rf := injectionNPV P α π
  have hR : Rf < ⊤ := hπ.2.2
  have hRle (n : ℕ) : R n ≤ Rf := by
    unfold R Rf injectionNPV discountedIntegral AvramDividend.BailOut.discountedIntegral
    exact lintegral_mono (fun _ => lintegral_mono' Measure.restrict_le_self le_rfl)
  have hNle (n : ℕ) : Wn n ≤ Pn := by
    exact lintegral_mono (fun _ => lintegral_mono' (Measure.restrict_mono (fun _ h => h.1) le_rfl) le_rfl)
  have hN : Pn < ⊤ := by
    let D (t : ℝ) := Real.exp (-α*t)*|w 0|
    have hd : Integrable D (volume.restrict (Ici (0:ℝ))) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)).mul_const _
    refine lt_of_le_of_lt ?_ hd.lintegral_lt_top
    calc
      Pn ≤ ∫⁻ (_ : Ω), ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (D t) ∂volume ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hπ.2.1] with ω ho
        apply lintegral_mono
        intro t
        have h1 := hw.2.1 (show (0:ℝ) ∈ Ici 0 by simp) (ho t.toNNReal) (ho t.toNNReal)
        apply ENNReal.ofReal_le_ofReal
        dsimp [D,A]
        rw [← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith [neg_abs_le (w 0)]
      _ = _ := by simp
  have hm (t : ℝ≥0) : Measurable (π.L t) := (hπ.1.1 t).mono (F.le t) le_rfl
  have hLreg : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t := by
    filter_upwards [hπ.1.2.2] with ω ho
    exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
  have hL : Tendsto L atTop (𝓝 Pf) := Noba2021.Bridges.cashExhaustion π.L P hm hLreg α
  have hWp : Tendsto Wp atTop (𝓝 Pp) := Mata2024.Bridges.terminalRewardExhaustion P F M α x π hπ w hw.1
  let U (n : ℕ) := L n + ENNReal.ofReal r*Wp n
  let D (n : ℕ) := ENNReal.ofReal β*R n + ENNReal.ofReal r*Wn n
  let Uf := Pf+ENNReal.ofReal r*Pp
  let Df := ENNReal.ofReal β*Rf+ENNReal.ofReal r*Pn
  have hU : Tendsto U atTop (𝓝 Uf) := hL.add (ENNReal.Tendsto.const_mul hWp (Or.inr ENNReal.ofReal_ne_top))
  have hD (n : ℕ) : D n ≤ Df := by
    dsimp [D,Df]
    gcongr
    · exact hRle n
    · exact hNle n
  have hDf : Df < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN⟩
  let err (n : ℕ) := Real.exp (-α*(n:ℝ))*f 0
  have hErr : Tendsto err atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => α*(n:ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop
    have hex := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [err,Function.comp_def,neg_mul,zero_mul] using hex.mul_const (f 0)
  have hFin (n : ℕ) : (U n : EReal) - (D n : EReal) + (err n : EReal) ≤ (f x : EReal) := by
    have H := Mata2024.verification_finite P F M hM q r β hq hr hβ w hw f d e hf hf2 hs hg
      x π hπ (n:ℝ≥0)
    dsimp only at H
    rw [NNReal.coe_natCast] at H
    dsimp only [U,D]
    rw [← Mata2024.Bridges.terminalCashRepack (L n) (R n) (Wp n) (Wn n) β r hβ0 hr
      ((hRle n).trans_lt hR) ((hNle n).trans_lt hN)]
    exact H
  have hBudget : (Uf : EReal) - (Df : EReal) ≤ (f x : EReal) := by
    simpa only [EReal.coe_one,one_mul] using Noba2021.Bridges.cashLimitOrder U D Uf Df hU hD hDf
      1 (f x) (by norm_num) err hErr (fun n => by simpa only [EReal.coe_one,one_mul] using hFin n)
  unfold terminalValue terminalReward value AvramDividend.BailOut.policyValue
  change (Pf : EReal) - (β : EReal)*(Rf : EReal) + (r : EReal)*((Pp : EReal)-(Pn : EReal)) ≤ _
  rw [Mata2024.Bridges.terminalCashRepack Pf Rf Pp Pn β r hβ0 hr hR hN]
  exact hBudget
