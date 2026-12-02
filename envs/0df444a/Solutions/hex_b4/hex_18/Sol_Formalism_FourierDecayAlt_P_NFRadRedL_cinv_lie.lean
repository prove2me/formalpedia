-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedL.cinv_lie
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:20:05.905176+00:00
-- url     : https://prove2.me/submissions/cdd6ca31-a2a5-48b9-86dc-1a8645f1e902

import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {g : Q.Mx k r} (hg : g ∈ UWset k r z) (hu : IsUnit (g + 1).det) :
    InLieW k r z (cinv g)  := by
  obtain ⟨hU, hfix, hz⟩ := hg
  have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
  have hdet : IsUnit (g + 1).det := hu
  have hAinv : (g + 1)⁻¹ * (g + 1) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hAinv' : (g + 1) * (g + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hXA : cinv g * (g + 1) = g - 1 := by
    show (g + 1)⁻¹ * (g - 1) * (g + 1) = g - 1
    have h1 : (g - 1) * (g + 1) = (g + 1) * (g - 1) := by noncomm_ring
    rw [mul_assoc, h1, ← mul_assoc, hAinv, one_mul]
  have e1 : (g + 1)ᴴ * (cinv g)ᴴ = (g - 1)ᴴ := by rw [← Matrix.conjTranspose_mul, hXA]
  have hM : (g + 1)ᴴ * ((cinv g)ᴴ * Hpk k r + Hpk k r * cinv g) * (g + 1) = 0 := by
    calc (g + 1)ᴴ * ((cinv g)ᴴ * Hpk k r + Hpk k r * cinv g) * (g + 1)
        = ((g + 1)ᴴ * (cinv g)ᴴ) * Hpk k r * (g + 1) + (g + 1)ᴴ * Hpk k r * (cinv g * (g + 1)) := by noncomm_ring
      _ = (g - 1)ᴴ * Hpk k r * (g + 1) + (g + 1)ᴴ * Hpk k r * (g - 1) := by rw [e1, hXA]
      _ = (gᴴ * Hpk k r * g - Hpk k r) + (gᴴ * Hpk k r * g - Hpk k r) := by
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
          noncomm_ring
      _ = 0 := by rw [hU', sub_self, add_zero]
  have hLie : (cinv g)ᴴ * Hpk k r + Hpk k r * cinv g = 0 := by
    have h1 : ((g + 1)⁻¹)ᴴ * (g + 1)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hAinv', Matrix.conjTranspose_one]
    calc (cinv g)ᴴ * Hpk k r + Hpk k r * cinv g
        = (((g + 1)⁻¹)ᴴ * (g + 1)ᴴ) * ((cinv g)ᴴ * Hpk k r + Hpk k r * cinv g) * ((g + 1) * (g + 1)⁻¹) := by
          rw [h1, hAinv']; simp
      _ = ((g + 1)⁻¹)ᴴ * ((g + 1)ᴴ * ((cinv g)ᴴ * Hpk k r + Hpk k r * cinv g) * (g + 1)) * (g + 1)⁻¹ := by
          noncomm_ring
      _ = 0 := by rw [hM]; simp
  have hvec : ∀ v : Fin (2 * r + k + 1) → ℂ, g *ᵥ v = v → cinv g *ᵥ v = 0 := by
    intro v hv
    show ((g + 1)⁻¹ * (g - 1)) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_self, Matrix.mulVec_zero]
  refine ⟨⟨hLie, fun a _ => ⟨hvec _ (hfix a).1, hvec _ (hfix a).2⟩⟩, hvec _ hz⟩

