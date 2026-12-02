-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.solution_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:29.860162+00:00
-- url     : https://prove2.me/submissions/30314f6b-c436-47fc-b445-234ab1730820

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_8a.hex_88.Thm_UnitaryProducts_PaperProof_Spin_pauli_conj
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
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
theorem _root_.solution (ω θ T t : ℝ) :
    HasDerivAt (Spin.solution ω θ T)
      (-I • (family ω θ (t / T) * Spin.solution ω θ T t)) t := by
  let k := θ / (2 * T)
  let R := evol Z (k * t)
  let G := (ω / 2) • X - k • Z
  let E := evol G t
  have hRZ : Z * R = R * Z := (commute_evol_right (Commute.refl Z) (k * t)).eq
  have hcancel : evol Z (-(k * t)) * R = 1 := by
    dsimp [R]
    rw [← evol_add, neg_add_cancel, evol_zero]
  have hHR : family ω θ (t / T) * R = R * ((ω / 2) • X) := by
    have hang : θ * (t / T) / 2 = k * t := by dsimp [k]; ring
    rw [family, ← pauli_conj, hang]
    simp only [smul_mul_assoc, mul_assoc]
    rw [hcancel, mul_one, mul_smul_comm]
  have hRd : HasDerivAt (fun x : ℝ ↦ evol Z (k * x))
      (k • ((-I • Z) * R)) t := by
    simpa only [mul_one, Function.comp_def] using (hasDerivAt_evol Z (k * t)).scomp t
      ((hasDerivAt_id t).const_mul k)
  have hd := hRd.mul (hasDerivAt_evol G t)
  change HasDerivAt (Spin.solution ω θ T)
    (k • ((-I • Z) * R) * E + R * ((-I • G) * E)) t at hd
  refine hd.congr_deriv ?_
  symm
  change -I • (family ω θ (t / T) * (R * E)) =
    k • ((-I • Z) * R) * E + R * ((-I • G) * E)
  rw [← mul_assoc, hHR]
  dsimp only [G]
  simp only [smul_sub, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  rw [hRZ]
  module
end UnitaryProducts.PaperProof.Spin
