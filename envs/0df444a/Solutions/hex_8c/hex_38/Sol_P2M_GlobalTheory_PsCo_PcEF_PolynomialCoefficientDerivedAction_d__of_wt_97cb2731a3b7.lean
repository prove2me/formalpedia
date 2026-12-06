-- Prove2me | solution 1 for P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:55.171287+00:00
-- url     : https://prove2.me/submissions/a85848a6-e559-4ed0-82c5-7e88de3f4e88

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoefIrrepHasDerivedAction
import Theorems.hex_f0.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_toMK_onepCurve
import Theorems.hex_a2.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_diag_sum
import Theorems.hex_a1.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_exp_diag
import Theorems.hex_c9.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_inK_diag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PolynomialCoefficientDerivedAction
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG ε →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK ε X → ∀ γ : ℝ → KG ε,
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG ε, σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder hσ
theorem solution {μ : Fin n → ℝ} {v : H}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ v) (a : Fin n) :
    dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by
  set d : Fin n → ℂ := fun b => if b = a then Complex.I else 0 with hddef
  have hd : ∀ b, star (d b) = -d b := fun b => by
    simp only [d]; split_ifs <;> simp
  have hX := torep_inK_diag ε d hd
  set γ := onepCurve ε hX with hγdef
  have hD : ∀ t : ℝ, toMK (γ t) =
      Matrix.diagonal (fun b => Complex.exp (((if b = a then t else 0 : ℝ) : ℂ) * Complex.I)) := by
    intro t
    rw [toMK_onepCurve, ← Matrix.diagonal_smul, torep_exp_diag]
    congr 1
    funext b
    simp only [d, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hval : ∀ t : ℝ, ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v =
      Complex.exp (((μ a * t : ℝ) : ℂ) * Complex.I) • v := by
    intro t
    rw [← hσ, hD t, hv _ (by rw [← hD t]; exact (γ t).2)]
    have hs : (∑ b, μ b * (if b = a then t else 0)) = μ a * t := by
      simp [Finset.sum_ite_eq']
    rw [hs]
  have h1 : HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v)
      (dτ (Matrix.diagonal d) v) 0 := by
    have := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hder _ hX γ (toMK_onepCurve _ hX))
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v)
      (((μ a : ℂ) * Complex.I) • v) 0 := by
    rw [show (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v) =
      fun t : ℝ => Complex.exp (((μ a * t : ℝ) : ℂ) * Complex.I) • v from funext hval]
    have h3 : HasDerivAt (fun t : ℝ => (((μ a * t : ℝ) : ℂ) * Complex.I)) ((μ a : ℂ) * Complex.I) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (μ a)).ofReal_comp).mul_const Complex.I
      simpa using this
    have := (h3.cexp).smul_const v
    simpa using this
  have heq := h1.unique h2
  have hdX : dτ (Matrix.diagonal d) = Complex.I • dτ (Matrix.single a a 1) := by
    rw [torep_diag_sum, Finset.sum_eq_single a (fun b _ hb => by simp [d, hb]) (by simp), map_smul]
    simp [d]
  rw [hdX, _root_.smul_apply, mul_comm, mul_smul] at heq
  exact smul_right_injective _ Complex.I_ne_zero heq
