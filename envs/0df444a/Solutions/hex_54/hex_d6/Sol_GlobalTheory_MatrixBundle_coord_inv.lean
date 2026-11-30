-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.coord_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:07.996073+00:00
-- url     : https://prove2.me/submissions/f2b2ca39-b193-479b-9240-f09769012bc9

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_34.hex_62.Thm_GlobalTheory_MatrixBundle_coord_mul
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_MatrixBundle_coord_one
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_Diag_coord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (hpr : ∀ u, IsMonHom (pr u)) {T : Over S} (x : T ⟶ G) : coord pr x⁻¹ = (coord pr x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← coord_mul hpr, inv_mul_cancel, coord_one hpr])
end GlobalTheory.MatrixBundle
