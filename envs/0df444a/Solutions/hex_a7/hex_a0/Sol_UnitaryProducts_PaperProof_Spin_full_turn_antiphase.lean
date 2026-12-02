-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_antiphase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:33.850888+00:00
-- url     : https://prove2.me/submissions/40d63e6e-6b5b-4445-afe5-1b3ec158cbeb

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
public import Theorems.hex_fa.hex_8d.Thm_UnitaryProducts_PaperProof_Spin_full_turn_antiphase_closed
public import Theorems.hex_d4.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_evolution_closed
public import Theorems.hex_2e.hex_d3.Thm_UnitaryProducts_PaperProof_Spin_full_turn_error_limit


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (U : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution
      (fun t ↦ family (2 * π) (2 * π) (t / T)) (U T) 0 T) :
    let V := fun T : ℕ ↦ evol (family (2 * π) (2 * π) 1) (1 / 2) *
      (unitProduct (family (2 * π) (2 * π)) T).1 *
      evol (family (2 * π) (2 * π) 0) (-(1 / 2))
    Tendsto (fun T ↦ U T T + V T) atTop (𝓝 0) ∧
      Tendsto (fun T ↦ ‖V T - U T T‖) atTop (𝓝 (2 : ℝ)) := by
  intro V
  constructor
  · apply full_turn_antiphase_closed.congr'
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [evolution_closed (2 * π) (2 * π) (by omega) (hU T (by omega))]
  · have hlim := full_turn_error_limit (2 * π)
    have hangle : 2 * π / 4 = π / 2 := by ring
    rw [hangle, Real.sin_pi_div_two, abs_one, mul_one] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [evolution_closed (2 * π) (2 * π) (by omega) (hU T (by omega))]
end UnitaryProducts.PaperProof.Spin
