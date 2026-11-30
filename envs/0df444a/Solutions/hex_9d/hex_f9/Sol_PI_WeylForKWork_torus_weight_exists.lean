-- Prove2me | solution 1 for PI.WeylForKWork.torus_weight_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:02:48.90797+00:00
-- url     : https://prove2.me/submissions/8496cb43-d324-4fc5-8bec-19f8cc6569cf

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_f8.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_TrivKtype
import Definitions.hex_44.hex_3c.Def_Lemmata_GeneralBFactLeftVariant_Imports
import Definitions.hex_76.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Weights
import Theorems.hex_cb.hex_54.Thm_PI_WeylForKWork_wt_char_real
import Theorems.hex_ed.hex_e0.Thm_PI_WeylForKWork_wt_common_eigvec
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3a.hex_a3.Thm_PI_WeylForKInhab_diag_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix
open scoped InnerProductSpace
namespace PI.WeylForKWork
theorem _root_.solution : TorusWt := by
  intro N ε H _ _ σ W hσ hWf hW0 hWst
  have := hWf
  have hTK : ∀ θ : Fin N → ℝ, wtTorus θ ∈ Kset ε := fun θ => PI.WeylForKInhab.diag_mem ε θ
  have hTadd : ∀ θ θ' : Fin N → ℝ, wtTorus (θ + θ') = wtTorus θ * wtTorus θ' := by
    intro θ θ'
    simp only [wtTorus, diagonal_mul_diagonal]
    congr 1; funext a
    simp [add_mul, Complex.exp_add]
  have hσadd : ∀ θ θ' : Fin N → ℝ, ∀ v, σ (wtTorus (θ + θ')) v = σ (wtTorus θ) (σ (wtTorus θ') v) := by
    intro θ θ' v; rw [hTadd, hσ.1.2 _ (hTK θ) _ (hTK θ')]; rfl
  have hcomm : ∀ θ θ' : Fin N → ℝ, ∀ v, σ (wtTorus θ) (σ (wtTorus θ') v) = σ (wtTorus θ') (σ (wtTorus θ) v) := by
    intro θ θ' v; rw [← hσadd, ← hσadd, add_comm]
  obtain ⟨w, hwW, hw0, hwe⟩ := wt_common_eigvec (fun θ => σ (wtTorus θ)) W hW0 (fun θ v hv => hWst θ v hv) hcomm
  choose χ hχ using hwe
  have hχ' : ∀ θ, σ (wtTorus θ) w = χ θ • w := hχ
  have hinner : ⟪w, w⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hw0
  have hχeq : ∀ θ, χ θ = ⟪w, σ (wtTorus θ) w⟫_ℂ / ⟪w, w⟫_ℂ := by
    intro θ
    rw [hχ' θ, inner_smul_right, mul_div_assoc, div_self hinner, mul_one]
  have hTc : Continuous (fun θ : Fin N → ℝ => wtTorus θ) := by
    unfold wtTorus
    apply Continuous.matrix_diagonal
    exact continuous_pi fun a => by fun_prop
  have hχc : Continuous χ := by
    have h1 : Continuous (fun θ => σ (wtTorus θ) w) := (hσ.2.2 w).comp_continuous hTc hTK
    have : χ = fun θ => ⟪w, σ (wtTorus θ) w⟫_ℂ / ⟪w, w⟫_ℂ := funext hχeq
    rw [this]; exact (continuous_const.inner h1).div_const _
  have hsm : ∀ c d : ℂ, c • w = d • w → c = d := fun c d h => smul_left_injective ℂ hw0 h
  have hχadd : ∀ θ θ', χ (θ + θ') = χ θ * χ θ' := by
    intro θ θ'; apply hsm
    rw [← hχ', hσadd, hχ' θ', map_smul, hχ' θ, smul_smul, mul_comm]
  have hχ0 : χ 0 = 1 := by
    apply hsm
    rw [← hχ', one_smul]
    have : wtTorus (0 : Fin N → ℝ) = 1 := by simp [wtTorus]
    rw [this, hσ.1.1]; rfl
  have hχn : ∀ θ, ‖χ θ‖ = 1 := by
    intro θ
    have h := hσ.2.1 _ (hTK θ) w
    rw [hχ' θ, norm_smul] at h
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h2 : (‖χ θ‖ - 1) * ‖w‖ = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have hcoord : ∀ a : Fin N, ∃ m : ℝ, ∀ t,
      χ (Pi.single a t) = Complex.exp (((m * t : ℝ) : ℂ) * Complex.I) := by
    intro a
    apply wt_char_real (fun t => χ (Pi.single a t))
    · exact hχc.comp ((LinearMap.single ℝ (fun _ : Fin N => ℝ) a).continuous_of_finiteDimensional)
    · intro s t; simp only [Pi.single_add]; exact hχadd _ _
    · simpa using hχ0
    · intro t; exact hχn _
  choose m hm using hcoord
  refine ⟨m, w, hwW, hw0, fun θ _ => ?_⟩
  show σ (wtTorus θ) w = _
  rw [hχ' θ]
  congr 1
  have hprod : ∀ s : Finset (Fin N),
      χ (∑ a ∈ s, Pi.single a (θ a)) = ∏ a ∈ s, χ (Pi.single a (θ a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hχ0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hχadd, ih]
  calc χ θ = χ (∑ a, Pi.single a (θ a)) := by rw [Finset.univ_sum_single]
    _ = ∏ a, χ (Pi.single a (θ a)) := hprod _
    _ = ∏ a, Complex.exp (((m a * θ a : ℝ) : ℂ) * Complex.I) :=
        Finset.prod_congr rfl fun a _ => hm a (θ a)
    _ = Complex.exp (((∑ a, m a * θ a : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
end PI.WeylForKWork
