-- Prove2me | solution 1 for GlobalTheory.leading_minor_univGL_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:47.084139+00:00
-- url     : https://prove2.me/submissions/0c11c094-c367-4d80-935c-722a9d6f3795

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_70.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExists
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Theorems.hex_cc.hex_11.Thm_GlobalTheory_rowPermGL_mul_apply
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (σ : Equiv.Perm (Fin N)) (τ : ι) (k : ℕ)
    (hk : k ≤ N) :
    ((rowPermGL _ σ.symm * univGL ι N τ).1.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := fun h => by
  have e := congrArg (evalGL fun _ : ι => rowPermGL ℤ σ) h
  rw [map_zero, RingHom.map_det] at e
  have e' : (evalGL fun _ : ι => rowPermGL ℤ σ).mapMatrix
      ((rowPermGL _ σ.symm * univGL ι N τ).1.submatrix (Fin.castLE hk) (Fin.castLE hk)) = 1 := by
    rw [← submatrix_one (α := ℤ) _ (Fin.castLE_injective hk)]
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, submatrix_apply, submatrix_apply, rowPermGL_mul_apply, univGL_apply,
      evalGL_X]
    change (1 : Matrix (Fin N) (Fin N) ℤ) (σ (σ.symm _)) _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [e', det_one] at e
  exact one_ne_zero e
end GlobalTheory
