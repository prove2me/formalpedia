-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_faithfulApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:24.073152+00:00
-- url     : https://prove2.me/submissions/1dd44958-024f-443e-be4f-f7b4529a9d63

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦) (X : L ℋ) :
    Filter.Tendsto
      (fun (lam : {l : ℝ // 0 < l ∧ l ≤ 1}) =>
        (faithfulApprox Φ lam.val lam.property.1.le lam.property.2).toFun X)
      (Filter.comap (fun lam : {l : ℝ // 0 < l ∧ l ≤ 1} => lam.val)
        (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (Φ.toFun X)) := by
  -- Extend to all `lam : ℝ`: `g lam = (1-lam) • Φ X + lam • c` where `c = (Tr X /
  -- d_𝒦) • 1_𝒦`.
  let c : L 𝒦 := (Tr X / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)
  let g : ℝ → L 𝒦 :=
    fun lam => ((1 - lam : ℝ) : ℂ) • Φ.toFun X + ((lam : ℝ) : ℂ) • c
  -- The defining formula of `F_λ X` matches `g lam.val` definitionally.
  have h_F_eq : ∀ (lam : {l : ℝ // 0 < l ∧ l ≤ 1}),
      (faithfulApprox Φ lam.val lam.property.1.le lam.property.2).toFun X = g lam.val := by
    intro lam
    rfl
  simp_rw [h_F_eq]
  -- `g` is continuous on ℝ.
  have hg_cont : Continuous g := by
    change Continuous (fun lam : ℝ =>
      ((1 - lam : ℝ) : ℂ) • Φ.toFun X +
        ((lam : ℝ) : ℂ) • c)
    fun_prop
  -- `g 0 = Φ X` after CLM conjugation.
  have hg_zero : g 0 = Φ.toFun X := by
    change ((1 - (0 : ℝ) : ℝ) : ℂ) • Φ.toFun X +
      (((0 : ℝ)) : ℂ) • c = Φ.toFun X
    simp
  -- Tendsto in ℝ at 0 (from the right) follows from continuity at 0.
  have h_real : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Φ.toFun X)) := by
    rw [← hg_zero]
    exact (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  -- Transfer along the subtype projection via `comap`.
  exact h_real.comp Filter.tendsto_comap
end SandwichedRenyiRelativeEntropy
