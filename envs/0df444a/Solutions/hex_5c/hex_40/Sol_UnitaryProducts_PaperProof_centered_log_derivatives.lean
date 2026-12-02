-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_log_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:41.294538+00:00
-- url     : https://prove2.me/submissions/472febfd-2c85-4aab-a336-16a1993af2c4

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_4d.hex_18.Thm_UnitaryProducts_PaperProof_centered_integral
public import Theorems.hex_16.hex_ca.Thm_UnitaryProducts_PaperProof_integral_derivative
public import Theorems.hex_11.hex_b1.Thm_UnitaryProducts_Prose_chord_mem_slitPlane
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_b7.hex_db.Thm_UnitaryProducts_walkLogHessian_identity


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
theorem _root_.solution {H Hd V Vd Vdd : ℝ → 𝕄} {Hdd : 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hH : ∀ x ∈ Icc a b, (H x).IsHermitian)
    (hwindow : ∀ x ∈ Icc a b, ‖H x‖ < π)
    (he : ∀ x ∈ Icc a b, evol (H x) 1 = V x)
    (hHd : ∀ x ∈ Ioo a b, HasDerivAt H (Hd x) x)
    (hHdd : HasDerivAt Hd Hdd s)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ContinuousOn Vd (Icc a b))
    (hVdd : ContinuousOn Vdd (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (Vd x) x)
    (hdd : ∀ x ∈ Ioo a b, HasDerivAt Vd (Vdd x) x) :
    Hd s = I • ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * Vd s * walkLogResolvent (V s) t ∧
      Hdd = I • ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * Vdd s * walkLogResolvent (V s) t -
          (2 * t) • (walkLogResolvent (V s) t * Vd s * walkLogResolvent (V s) t *
            Vd s * walkLogResolvent (V s) t) := by
  have hnormal (x : ℝ) (hx : x ∈ Icc a b) : IsStarNormal (V x) := by
    rw [← he x hx]
    refine ⟨?_⟩
    change star (evol (H x) 1) * evol (H x) 1 = evol (H x) 1 * star (evol (H x) 1)
    rw [star_evol_mul_self (hH x hx) 1,
      mul_eq_one_comm.mpr (star_evol_mul_self (hH x hx) 1)]
  have hcut (x : ℝ) (hx : x ∈ Icc a b) : spectrum ℂ (V x) ⊆ Complex.slitPlane := by
    rw [← he x hx]
    exact spectrum_evol_one_subset_slitPlane (hH x hx) (hwindow x hx)
  have hu : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V x - 1)) := by
    intro x hx u hu
    letI := hnormal x hx
    rw [← cfc_unit_chord (V x) u]
    apply isUnit_cfc (p := IsStarNormal) (fun z : ℂ ↦ 1 + u • (z - 1))
      (V x) (by fun_prop) inferInstance
    exact fun z hz ↦ Complex.slitPlane_ne_zero (chord_mem_slitPlane (hcut x hx hz) hu)
  -- The first line of (A.3) on the window, then its two differentiated integrals.
  have hi (x : ℝ) (hx : x ∈ Icc a b) : walkLogIntegral (V x) = (-I) • H x := by
    rw [← he x hx]
    exact centered_integral (hH x hx) (hwindow x hx)
      (spectrum_evol_one_subset_slitPlane (hH x hx) (hwindow x hx))
  have hder := integral_derivative hs hV hVd hd hu
  have heq : (fun x ↦ (-I) • H x) =ᶠ[𝓝 s] (fun x ↦ walkLogIntegral (V x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx using (hi x ⟨hx.1.le, hx.2.le⟩).symm
  have hfirst := (hder.congr_of_eventuallyEq heq).unique ((hHd s hs).const_smul (-I))
  have hsecond := walkLogHessian_identity hs hH hwindow he hHd hHdd hV hVd hVdd hd hdd
  have hI (M : 𝕄) : I • ((-I) • M) = M := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  constructor
  · rw [← hI (Hd s), ← hfirst]
  · rw [← hI Hdd, hsecond]
end UnitaryProducts.PaperProof
