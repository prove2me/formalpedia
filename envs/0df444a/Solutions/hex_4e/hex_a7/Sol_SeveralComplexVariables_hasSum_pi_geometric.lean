-- Prove2me | solution 1 for SeveralComplexVariables.hasSum_pi_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:10.06707+00:00
-- url     : https://prove2.me/submissions/d9351c53-9612-447a-b1a2-2a6c3c284b3c

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_f3.hex_0d.Thm_SeveralComplexVariables_summable_norm_pi_geometric
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {K : Type*} [NormedField K] [CompleteSpace K]
    {d : ℕ} (x : Fin d → K) (hx : ∀ i, ‖x i‖ < 1) :
    HasSum (fun m : Fin d → ℕ => ∏ i, x i ^ m i) (∏ i, (1 - x i)⁻¹) := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
      have hhead : HasSum (fun n : ℕ => x 0 ^ n) (1 - x 0)⁻¹ :=
        hasSum_geometric_of_norm_lt_one (hx 0)
      have htail : HasSum (fun m : Fin d → ℕ => ∏ i, x i.succ ^ m i)
          (∏ i : Fin d, (1 - x i.succ)⁻¹) :=
        ih (fun i => x i.succ) (fun i => hx i.succ)
      have hnormHead : Summable (fun n : ℕ => ‖x 0 ^ n‖) :=
        summable_norm_geometric_of_norm_lt_one (hx 0)
      have hnormTail : Summable (fun m : Fin d → ℕ => ‖∏ i, x i.succ ^ m i‖) :=
        summable_norm_pi_geometric _ (fun i => hx i.succ)
      have hsummul : Summable
          (fun p : ℕ × (Fin d → ℕ) => x 0 ^ p.1 * ∏ i, x i.succ ^ p.2 i) :=
        (hnormHead.mul_norm hnormTail).of_norm
      have hprod : HasSum
          (fun p : ℕ × (Fin d → ℕ) => x 0 ^ p.1 * ∏ i, x i.succ ^ p.2 i)
          ((1 - x 0)⁻¹ * ∏ i : Fin d, (1 - x i.succ)⁻¹) := by
        rw [← hhead.tsum_eq, ← htail.tsum_eq,
          tsum_mul_tsum_of_summable_norm hnormHead hnormTail]
        exact hsummul.hasSum
      rw [← e.hasSum_iff]
      convert hprod using 1
      · ext p
        simp [e, Fin.prod_univ_succ]
      · simp [Fin.prod_univ_succ, mul_comm]
end SeveralComplexVariables
