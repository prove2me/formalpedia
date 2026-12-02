-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:27.061583+00:00
-- url     : https://prove2.me/submissions/2463a006-7084-43e3-b8bc-42a78deaaf25

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations
public import Theorems.hex_1e.hex_e8.Thm_UnitaryProducts_PaperProof_Spin_full_turn_frozen_spectrum
public import Theorems.hex_14.hex_e4.Thm_UnitaryProducts_PaperProof_Spin_phase_distance
public import Theorems.hex_cd.hex_f0.Thm_UnitaryProducts_PaperProof_Spin_integer_phase_sign
public import Theorems.hex_f8.hex_c0.Thm_UnitaryProducts_PaperProof_phase_distance
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (θ : ℝ) (T : ℕ) :
    ‖evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2) - ((-1 : ℂ) ^ T) • 1‖ ≤
      2 * |Real.sin ((Real.sqrt ((2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T) / 2)| := by
  let E := evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)
  let r := Real.sqrt ((2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2
  let c : ℂ := (-1) ^ T
  have hgen : (((2 * π * T : ℝ) • X) - θ • Z).IsHermitian := by
    simpa only [xz, neg_smul, sub_eq_add_neg] using (xz_relations (2 * π * T) (-θ)).1
  have hn : IsStarNormal E := isStarNormal_of_mem_unitary (evol_mem_unitary hgen (1 / 2))
  have hs : spectrum ℂ E = {Complex.exp (-I * (r : ℂ)), Complex.exp (I * (r : ℂ))} := by
    have hrad : 4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2 =
        (2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2 := by ring
    simpa only [hrad] using full_turn_frozen_spectrum θ T
  have hbound : ∀ z ∈ spectrum ℂ E, ‖z - c‖ ≤ 2 * |Real.sin ((r - π * T) / 2)| := by
    intro z hz
    rw [hs] at hz
    rcases hz with hz | hz
    · rw [hz]
      have hneg : -I * (r : ℂ) = I * ((-r : ℝ) : ℂ) := by push_cast; ring
      rw [hneg, show c = Complex.exp (I * ((-(π * T) : ℝ) : ℂ)) from
        (integer_phase_sign T).2.symm, phase_distance]
      have hang : (-r - -(π * (T : ℝ))) / 2 = -((r - π * T) / 2) := by ring
      rw [hang, Real.sin_neg, abs_neg]
    · have hz' : z = Complex.exp (I * (r : ℂ)) := Set.mem_singleton_iff.mp hz
      rw [hz', show c = Complex.exp (I * ((π * T : ℝ) : ℂ)) from
        (integer_phase_sign T).1.symm, phase_distance]
  have hcfc : cfc (fun z : ℂ ↦ z - c) E = E - c • 1 := by
    rw [cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ c)]
    change cfc id E - cfc (fun _ : ℂ ↦ c) E = E - c • 1
    rw [cfc_id ℂ E hn, cfc_const c E hn, Algebra.algebraMap_eq_smul_one]
  have hb := norm_cfc_le (f := fun z : ℂ ↦ z - c) (a := E)
    (show 0 ≤ 2 * |Real.sin ((r - π * T) / 2)| by positivity) hbound
  rw [hcfc] at hb
  exact hb
end UnitaryProducts.PaperProof.Spin
