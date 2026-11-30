-- Prove2me | solution 1 for Gleason.posSemidef_of_sphere_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:18.592915+00:00
-- url     : https://prove2.me/submissions/1a56b997-f7ab-4318-8e90-c568b3f021ff

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_b9.hex_92.Thm_Gleason_star_smul_dotProduct_mulVec_smul
public import Theorems.hex_3d.hex_d4.Thm_Gleason_conj_star_dotProduct_mulVec
public import Theorems.hex_e3.hex_b4.Thm_Gleason_exists_norm_one_smul_eq
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 → 0 ≤ (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (Complex.conj_eq_iff_im.mp (conj_star_dotProduct_mulVec hA x)).symm⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨r, v, hr, hv, rfl⟩ := exists_norm_one_smul_eq hx
  rw [star_smul_dotProduct_mulVec_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (h v hv)
end Gleason
