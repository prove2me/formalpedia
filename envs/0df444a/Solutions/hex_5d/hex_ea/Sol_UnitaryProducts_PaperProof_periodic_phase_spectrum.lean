-- Prove2me | solution 1 for UnitaryProducts.PaperProof.periodic_phase_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:52:05.340521+00:00
-- url     : https://prove2.me/submissions/2049f275-96e0-486f-bfeb-5b9216823bc1

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) (θ : ℝ) :
    Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ (evol H 1) ↔
      ∃ x ∈ spectrum ℝ H, ∃ n : ℤ, θ = x + n * (2 * π) := by
  rw [spectrum_evol_image hH]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hi := congrArg Complex.im hn
    norm_num [Complex.mul_re, Complex.mul_im] at hi
    exact ⟨x, hx, n, by linarith⟩
  · rintro ⟨x, hx, n, rfl⟩
    refine ⟨x, hx, Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, ?_⟩⟩
    push_cast
    ring
end UnitaryProducts.PaperProof
