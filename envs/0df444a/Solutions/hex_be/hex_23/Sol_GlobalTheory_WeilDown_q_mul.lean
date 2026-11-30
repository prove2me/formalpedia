-- Prove2me | solution 1 for GlobalTheory.WeilDown.q_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:24.336499+00:00
-- url     : https://prove2.me/submissions/bee3c25b-e131-4183-9ba0-9d77b33583f3

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_d7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingDiagonalBundleOfEighthPowerForm
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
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
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.WeilDown
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} {T T' : Over S}
variable [GrpObj A]
namespace GlobalTheory.WeilDown
theorem _root_.solution {P : LB (A ⊗ A).left} (hP : P.IsLB) (a a' b : T ⟶ A)
    (h : ∃ t : (LB.LinComb P (K := Fin 3) ![(lift (a * a') b).left, (lift a b).left, (lift a' b).left]
      ![1, -1, -1]).Gen, t.IsGen) : q (cls P hP) (a * a') b = q (cls P hP) a b + q (cls P hP) a' b := by
  have e := (cls_eq_zero_iff (LB.isLB_linComb hP _ _)).2 h
  rw [cls_linComb hP, Fin.sum_univ_three] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul] at e
  rw [← sub_eq_zero, ← e, q, q, q]
  abel
end GlobalTheory.WeilDown
