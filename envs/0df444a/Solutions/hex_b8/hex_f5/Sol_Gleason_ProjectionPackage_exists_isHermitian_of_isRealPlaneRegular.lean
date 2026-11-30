-- Prove2me | solution 1 for Gleason.ProjectionPackage.exists_isHermitian_of_isRealPlaneRegular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:16:54.917468+00:00
-- url     : https://prove2.me/submissions/33cab068-3337-4174-b2df-f191c198abef

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_9c.hex_5c.Thm_Gleason_ProjectionPackage_ext_of_norm_one
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_99.hex_9d.Thm_Gleason_ProjectionPackage_isQuadraticLike_ext
public import Theorems.hex_57.hex_8d.Thm_Gleason_IsQuadraticLike_eq_dotProduct
public import Theorems.hex_2e.hex_9a.Thm_Gleason_IsQuadraticLike_polarMatrix_isHermitian
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧
      ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re := by
  have hq := OP.isQuadraticLike_ext hreg
  refine ⟨polarMatrix OP.ext, hq.polarMatrix_isHermitian, fun v hv => ?_⟩
  rw [← OP.ext_of_norm_one hv, ← Complex.ofReal_re (OP.ext v), hq.eq_dotProduct v]
end Gleason.ProjectionPackage
