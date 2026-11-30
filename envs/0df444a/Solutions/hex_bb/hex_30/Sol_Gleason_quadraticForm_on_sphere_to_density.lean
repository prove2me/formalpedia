-- Prove2me | solution 1 for Gleason.quadraticForm_on_sphere_to_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:12:08.976251+00:00
-- url     : https://prove2.me/submissions/51548deb-6b46-4333-9eb2-2b01b145fd2e

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_83.hex_2e.Thm_Gleason_posSemidef_of_sphere_nonneg
public import Theorems.hex_48.hex_bc.Thm_Gleason_trace_eq_sum_sphere
public import Theorems.hex_d1.hex_fc.Thm_Gleason_ofReal_re_trace
public import Theorems.hex_52.hex_75.Thm_Gleason_eq_of_sphere_quadForm_eq

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {f : EuclideanSpace ℂ (Fin N) → ℝ}
    (hf : ∀ v, ‖v‖ = 1 → f v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re)
    (h0 : ∀ v, ‖v‖ = 1 → 0 ≤ f v) (h1 : ∑ i, f (EuclideanSpace.single i (1 : ℂ)) = 1) :
    A.PosSemidef ∧ A.trace = 1 ∧ ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      (∀ v, ‖v‖ = 1 → f v = (star (⇑v) ⬝ᵥ (B *ᵥ ⇑v)).re) → B = A := by
  have hsingle : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := fun i => by
    rw [PiLp.norm_single]; exact norm_one
  refine ⟨posSemidef_of_sphere_nonneg hA fun v hv => (hf v hv) ▸ h0 v hv, ?_, ?_⟩
  · have hs : ∑ i, (star (⇑(EuclideanSpace.single i (1 : ℂ)))
        ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ)))).re = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => (hf _ (hsingle i)).symm
    rw [← ofReal_re_trace hA, trace_eq_sum_sphere, Complex.re_sum, hs, Complex.ofReal_one]
  · intro B hB hfB
    exact eq_of_sphere_quadForm_eq hB hA fun v hv => by rw [← hfB v hv, hf v hv]
end Gleason
