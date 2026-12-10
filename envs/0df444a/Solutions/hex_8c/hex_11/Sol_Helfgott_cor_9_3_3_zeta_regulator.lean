-- Prove2me | solution 1 for Helfgott.cor_9_3_3_zeta_regulator
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T09:31:34.247412+00:00
-- url     : https://prove2.me/submissions/3b01c19e-e383-407c-b488-3d8b0be2c3ca

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Helfgott_Cor933Final
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification

open MeasureTheory FourierTransform Real
open scoped BigOperators Classical

theorem fourier_e (n : ℕ) (t : ℝ) :
    fourier (n : ℤ) ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.e ((n : ℝ) * t) := by
  rw [fourier_coe_apply, TernaryGoldbach.e]
  congr 1
  push_cast
  ring

theorem Schar_bridge {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (t : ℝ) :
    Helfgott.Schar ψ a ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.Schar ψ a t := by
  unfold Helfgott.Schar TernaryGoldbach.Schar
  congr 1
  ext n
  rw [fourier_e n t]

theorem etaU_bridge (u : ℝ) : Helfgott.etaU u = TernaryGoldbach.MinorArcs.etaU u := by
  unfold Helfgott.etaU TernaryGoldbach.MinorArcs.etaU Helfgott.etaTwo TernaryGoldbach.Helfgott.eta2
  unfold Helfgott.phi TernaryGoldbach.Helfgott.phi
  rfl

theorem err933Z_bridge (T0 δ x : ℝ) :
    TernaryGoldbach.MajorArcs.err933Z T0 δ x = Helfgott.err933Z T0 δ x := rfl

theorem solution {x : ℝ} (hx : (4 : ℝ) ≤ x) {δ : ℝ}
    (hδ : max (10 * π * |δ|) 50 ≤ (1e8 : ℝ)) (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive) :
    ‖Helfgott.Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * Helfgott.etaU (n / x) : ℝ) : ℂ)) ((δ / x : ℝ) : AddCircle (1 : ℝ)) -
        𝓕 (fun u => (Helfgott.etaU u : ℂ)) (-δ) * x‖ ≤ Helfgott.err933Z 1e8 δ x * x := by
  have heta : Helfgott.etaU = TernaryGoldbach.MinorArcs.etaU := funext etaU_bridge
  rw [heta, Schar_bridge]
  have hplatt := WeakGoldbach.platt_grh_verification (q := 1) χ hχ
  have hG : TernaryGoldbach.MajorArcs.GRHUpTo χ (1e8 : ℝ) := by
    have hp := hplatt.1 (⟨0, by norm_num⟩) (by norm_num)
    unfold TernaryGoldbach.MajorArcs.GRHUpTo
    intro ρ h0 h1 h2 h3
    exact hp ρ h0 h1 h2 (by simpa using h3)
  have main := TernaryGoldbach.MajorArcs.cor_9_3_3 (x := x) hx δ (q := 1) χ hχ (T0 := (1e8 : ℝ)) hδ hG
  simpa [TernaryGoldbach.MajorArcs.err933N, err933Z_bridge] using main

