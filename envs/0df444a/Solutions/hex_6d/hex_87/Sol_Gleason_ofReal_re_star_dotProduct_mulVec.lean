-- Prove2me | solution 1 for Gleason.ofReal_re_star_dotProduct_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:14.9378+00:00
-- url     : https://prove2.me/submissions/4fb05cd6-889d-408e-9889-c7a2a45f2d1f

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_3d.hex_d4.Thm_Gleason_conj_star_dotProduct_mulVec

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : Fin N → ℂ) : (((star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (A *ᵥ x) :=
  Complex.conj_eq_iff_re.mp (conj_star_dotProduct_mulVec hA x)
end Gleason
