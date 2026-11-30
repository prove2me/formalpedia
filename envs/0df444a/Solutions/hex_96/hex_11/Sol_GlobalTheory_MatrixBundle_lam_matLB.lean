-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.lam_matLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:36:08.438323+00:00
-- url     : https://prove2.me/submissions/050c29ae-ce91-46ff-8412-fe7d0c59854e

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_c7.hex_c5.Thm_GlobalTheory_MatrixBundle_form_one_left
import Theorems.hex_d9.hex_f1.Thm_GlobalTheory_MatrixBundle_form_mul_self
import Theorems.hex_42.hex_86.Thm_GlobalTheory_MatrixBundle_pull_matLB
import Theorems.hex_34.hex_62.Thm_GlobalTheory_MatrixBundle_coord_mul
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_MatrixBundle_coord_one
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_Diag_coord_mul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (h : (matLB P pr W).IsLB) {T : Over S} (x y : T ⟶ G) :
    lam (cls _ h) x y = form (pairCls (cls P hP)) (W + W.transpose) (coord pr x) (coord pr y) := by
  rw [lam, pull_matLB hP, pull_matLB hP, pull_matLB hP, pull_matLB hP, coord_mul hpr, coord_one hpr,
    form_mul_self (hb.mul T) (hb.symm T), form_one_left (hb.mul T)]
  abel
end GlobalTheory.MatrixBundle
