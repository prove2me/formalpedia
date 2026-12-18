-- Prove2me | solution 1 for RiskBasedADL.waterfilling_cvar_optimal_nonunique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:19:53.636085+00:00
-- url     : https://prove2.me/submissions/8522c981-d8d0-4f50-9644-f083084075c4

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Theorems.hex_db.hex_58.Thm_RiskBasedADL_waterfilling_cvar_optimal

open MeasureTheory ProbabilityTheory Set

namespace RBADL_CVAR_G2

open RiskBasedADL

/-- the instance: two identical accounts, `pτ = q = p^(e) = m = Q = 1`, so `E = 1`. -/
noncomputable def Mex : SingleAssetModel 2 where
  pτ := 1
  Q := 1
  q := fun _ => 1
  pe := fun _ => 1
  m := fun _ => 1
  pτ_pos := one_pos
  Q_pos := one_pos
  q_pos := fun _ => one_pos
  m_nonneg := fun _ => zero_le_one

theorem Mex_loss (x : Fin 2 → ℝ) (p : ℝ) :
    Mex.loss x p = max ((1 - x 0) * (p - 1) - 1) 0 + max ((1 - x 1) * (p - 1) - 1) 0 := by
  unfold SingleAssetModel.loss SingleAssetModel.shortfall SingleAssetModel.equity
  rw [Fin.sum_univ_two]
  simp only [Mex]
  congr 1 <;> congr 1 <;> ring

def Good (x : Fin 2 → ℝ) : Prop := (∀ i, 1 / 4 ≤ x i ∧ x i ≤ 3 / 4) ∧ x 0 + x 1 = 1

theorem loss_big {x : Fin 2 → ℝ} (hx : Good x) {p : ℝ} (hp : 5 ≤ p) : Mex.loss x p = p - 3 := by
  rw [Mex_loss]
  obtain ⟨hb, hs⟩ := hx
  have h0 := hb 0
  have h1 := hb 1
  rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
  nlinarith

theorem loss_small {x : Fin 2 → ℝ} (hx : Good x) {p : ℝ} (hp : p < 5) : Mex.loss x p ≤ 2 := by
  rw [Mex_loss]
  obtain ⟨hb, hs⟩ := hx
  have h0 := hb 0
  have h1 := hb 1
  have a0 : max ((1 - x 0) * (p - 1) - 1) 0 ≤ 4 * (1 - x 0) - 1 :=
    max_le (by nlinarith) (by linarith)
  have a1 : max ((1 - x 1) * (p - 1) - 1) 0 ≤ 4 * (1 - x 1) - 1 :=
    max_le (by nlinarith) (by linarith)
  linarith

theorem set_big {x : Fin 2 → ℝ} (hx : Good x) {z : ℝ} (hz : 2 ≤ z) :
    {ω : ℝ | Mex.loss x (id ω) ≤ z} = {ω | ω ≤ z + 3} := by
  ext ω
  simp only [mem_ofPred_eq, id]
  by_cases hp : 5 ≤ ω
  · rw [loss_big hx hp]; constructor <;> intro h <;> linarith
  · push Not at hp
    have := loss_small hx hp
    constructor <;> intro _ <;> linarith

theorem set_small {x : Fin 2 → ℝ} (hx : Good x) {z : ℝ} (hz : z < 2) :
    {ω : ℝ | Mex.loss x (id ω) ≤ z} ⊆ Iio 5 := by
  intro ω hω
  simp only [mem_ofPred_eq, id] at hω
  by_contra hp
  simp only [mem_Iio, not_lt] at hp
  rw [loss_big hx hp] at hω
  linarith

noncomputable abbrev P' : Measure ℝ := gaussianReal 0 1

theorem VaR_eq {x x' : Fin 2 → ℝ} (hx : Good x) (hx' : Good x') {u : ℝ}
    (hu : P'.real (Iio 5) < u) :
    VaR P' (fun ω => Mex.loss x (id ω)) u = VaR P' (fun ω => Mex.loss x' (id ω)) u := by
  unfold VaR
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  by_cases hz : 2 ≤ z
  · rw [set_big hx hz, set_big hx' hz]
  · push Not at hz
    have a := measureReal_mono (μ := P') (set_small hx hz)
    have b := measureReal_mono (μ := P') (set_small hx' hz)
    constructor <;> intro h <;> linarith

theorem CVaR_eq {x x' : Fin 2 → ℝ} (hx : Good x) (hx' : Good x') {β : ℝ}
    (hβ : P'.real (Iio 5) ≤ β) :
    CVaR P' (fun ω => Mex.loss x (id ω)) β = CVaR P' (fun ω => Mex.loss x' (id ω)) β := by
  unfold CVaR
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  exact VaR_eq hx hx' (lt_of_le_of_lt hβ hu.1)

theorem P'_lt : P'.real (Iio 5) < 1 := by
  have hac := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  have hpos : P' (Ici 5) ≠ 0 := by
    intro h
    have := hac h
    rw [Real.volume_Ici] at this
    exact ENNReal.top_ne_zero this
  have hreal : 0 < P'.real (Ici 5) :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have : P'.real (Iio 5) = 1 - P'.real (Ici 5) := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  linarith

theorem h21 : Mex.Assumption21 := by
  unfold SingleAssetModel.Assumption21
  simp [Mex]

theorem h22 : Mex.Assumption22 := by
  intro i
  simp [Mex, SingleAssetModel.E]

theorem h23 : Assumption23 P' Mex.pτ id := by
  refine ⟨measurable_id, ?_, gaussianPDF 0 1, measurable_gaussianPDF 0 1, ?_,
    fun p _ => gaussianPDF_pos 0 one_ne_zero p⟩
  · exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  · rw [Measure.map_id]; exact gaussianReal_of_var_ne_zero 0 one_ne_zero

theorem hG : Mex.G (1 / 2) = Mex.Q := by
  simp [SingleAssetModel.G, SingleAssetModel.yCap, SingleAssetModel.E, Mex, Fin.sum_univ_two]; norm_num

theorem good_w : Good (Mex.yCap (1 / 2)) := by
  have : ∀ i, Mex.yCap (1 / 2) i = 1 / 2 := by
    intro i; simp [SingleAssetModel.yCap, SingleAssetModel.E, Mex]; norm_num
  refine ⟨fun i => ?_, ?_⟩
  · rw [this]; norm_num
  · rw [this, this]; norm_num

end RBADL_CVAR_G2

open RiskBasedADL RBADL_CVAR_G2 in
theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (tstar : ℝ) (hG : M.G tstar = M.Q) :
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, M.SolvesCVaR P pT β (M.yCap tstar)) ∧
    ∃ (m : ℕ) (M' : SingleAssetModel m) (P' : Measure ℝ) (pT' : ℝ → ℝ) (β : ℝ),
      IsProbabilityMeasure P' ∧ M'.Assumption21 ∧ M'.Assumption22 ∧ Assumption23 P' M'.pτ pT' ∧
      β ∈ Set.Ioo 0 1 ∧
      ∃ x y : Fin m → ℝ, x ≠ y ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, M'.SolvesCVaR P' pT' β (x + θ • (y - x)) := by
  refine ⟨fun β hβ => waterfilling_cvar_optimal M h21 h22 P pT h23 β hβ tstar hG, ?_⟩
  set β : ℝ := (RBADL_CVAR_G2.P'.real (Iio 5) + 1) / 2 with hβdef
  have hlt := RBADL_CVAR_G2.P'_lt
  have hnn : 0 ≤ RBADL_CVAR_G2.P'.real (Iio 5) := measureReal_nonneg
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by rw [hβdef]; linarith, by rw [hβdef]; linarith⟩
  have hβ' : RBADL_CVAR_G2.P'.real (Iio 5) ≤ β := by rw [hβdef]; linarith
  refine ⟨2, Mex, RBADL_CVAR_G2.P', id, β, inferInstance, RBADL_CVAR_G2.h21,
    RBADL_CVAR_G2.h22, RBADL_CVAR_G2.h23, hβ, ![1/4, 3/4], ![3/4, 1/4], ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro θ hθ
    set xθ : Fin 2 → ℝ := ![1/4, 3/4] + θ • (![3/4, 1/4] - ![1/4, 3/4]) with hxθ
    have h0 : xθ 0 = 1/4 + θ / 2 := by
      simp [hxθ]; ring
    have h1 : xθ 1 = 3/4 - θ / 2 := by
      simp [hxθ]; ring
    have hgood : Good xθ := by
      refine ⟨fun i => ?_, by rw [h0, h1]; ring⟩
      fin_cases i
      · show 1/4 ≤ xθ 0 ∧ xθ 0 ≤ 3/4
        rw [h0]; constructor <;> linarith [hθ.1, hθ.2]
      · show 1/4 ≤ xθ 1 ∧ xθ 1 ≤ 3/4
        rw [h1]; constructor <;> linarith [hθ.1, hθ.2]
    have hfeas : xθ ∈ Mex.feasible := by
      refine ⟨?_, fun i => ?_⟩
      · show ∑ i, xθ i = 1
        rw [Fin.sum_univ_two, hgood.2]
      · have := hgood.1 i
        show 0 ≤ xθ i ∧ xθ i ≤ 1
        constructor <;> linarith [this.1, this.2]
    have hopt := waterfilling_cvar_optimal Mex RBADL_CVAR_G2.h21 RBADL_CVAR_G2.h22
      RBADL_CVAR_G2.P' id RBADL_CVAR_G2.h23 β hβ (1 / 2) RBADL_CVAR_G2.hG
    refine ⟨hfeas, fun y hy => ?_⟩
    rw [CVaR_eq hgood good_w hβ']
    exact hopt.2 y hy
