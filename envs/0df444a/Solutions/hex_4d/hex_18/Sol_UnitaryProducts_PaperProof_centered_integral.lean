-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:35.628524+00:00
-- url     : https://prove2.me/submissions/baa9cabd-80f2-4982-89d4-74c6d7ec3ba7

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_ac.hex_fa.Thm_UnitaryProducts_PaperProof_walk_log_integral_eigenvalue
public import Theorems.hex_29.hex_6a.Thm_UnitaryProducts_Prose_exp_neg_I_mem_slitPlane
public import Theorems.hex_9c.hex_b7.Thm_UnitaryProducts_Prose_integral_log_chord
public import Theorems.hex_6c.hex_63.Thm_UnitaryProducts_evol_one_eq_cfc_exp
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_70.hex_af.Thm_UnitaryProducts_walkLogIntegral_eq_cfc


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) (hn : ‖H‖ < π)
    (hcut : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane) :
    walkLogIntegral (evol H 1) = (-I) • H := by
  have hsa := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  letI : IsStarNormal H := hsa.isStarNormal
  letI : IsStarNormal (evol H 1) := ⟨by
    change star (evol H 1) * evol H 1 = evol H 1 * star (evol H 1)
    rw [star_evol_mul_self hH 1, mul_eq_one_comm.mpr (star_evol_mul_self hH 1)]⟩
  rw [walkLogIntegral_eq_cfc _ hcut,
    evol_one_eq_cfc_exp H hH]
  have hc : ContinuousOn Complex.log
      ((fun z : ℂ ↦ Complex.exp (-I * z)) '' spectrum ℂ H) := by
    apply (show ContinuousOn Complex.log Complex.slitPlane from
      fun z hz ↦ (continuousAt_clog hz).continuousWithinAt).mono
    rw [← cfc_map_spectrum (fun z : ℂ ↦ Complex.exp (-I * z)) H
      hsa.isStarNormal (by fun_prop), ← evol_one_eq_cfc_exp H hH]
    exact spectrum_evol_one_subset_slitPlane hH hn
  rw [← cfc_comp (R := ℂ) Complex.log (fun z : ℂ ↦ Complex.exp (-I * z)) H
    hsa.isStarNormal hc (by fun_prop)]
  have he : cfc (Complex.log ∘ fun z : ℂ ↦ Complex.exp (-I * z)) H =
      cfc (fun z : ℂ ↦ -I * z) H := by
    refine cfc_congr fun z hz ↦ ?_
    have hzreal : z = (z.re : ℂ) := IsSelfAdjoint.mem_spectrum_eq_re hsa hz
    have hb := (spectrum.norm_le_norm_of_mem hz).trans_lt hn
    rw [hzreal, Complex.norm_real, Real.norm_eq_abs] at hb
    change Complex.log (Complex.exp (-I * z)) = -I * z
    rw [hzreal]
    rw [← integral_log_chord (exp_neg_I_mem_slitPlane (abs_lt.mp hb))]
    exact walk_log_integral_eigenvalue hb
  rw [he, cfc_const_mul_id (-I) H]
end UnitaryProducts.PaperProof
