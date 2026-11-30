-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.sym_matLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:58.463805+00:00
-- url     : https://prove2.me/submissions/e01c19b2-1dd3-4455-9c1c-199e294507e5

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_3f.hex_13.Thm_GlobalTheory_MatrixBundle_form_inv_self
import Theorems.hex_42.hex_86.Thm_GlobalTheory_MatrixBundle_pull_matLB
import Theorems.hex_54.hex_d6.Thm_GlobalTheory_MatrixBundle_coord_inv
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
theorem _root_.solution : Out.Sym G (matLB P pr W) := by
  have h := LB.isLB_linComb hP (fun uv : Fin n × Fin n => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
  refine fun s => ⟨⊤, trivial, (cls_eq_zero_iff (LB.isLB_linComb h _ _)).1 ?_⟩
  have e : (GrpObj.inv : G ⟶ G) = (𝟙 G)⁻¹ := by rw [Hom.inv_def, Category.id_comp]
  have e₁ : pull (GrpObj.inv : G ⟶ G).left (cls _ h) = cls _ h := by
    rw [e, pull_matLB hP, coord_inv hpr, form_inv_self (hb.mul _) (hb.symm _), ← pull_matLB hP h]
    exact pull_id _
  rw [cls_linComb h, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
  rw [pull_comp, e₁, add_neg_cancel]
end GlobalTheory.MatrixBundle
