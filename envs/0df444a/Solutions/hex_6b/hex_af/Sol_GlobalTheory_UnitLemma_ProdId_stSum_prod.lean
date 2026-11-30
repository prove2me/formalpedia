-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ProdId.stSum_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:44.581503+00:00
-- url     : https://prove2.me/submissions/da07c34e-9769-444c-9849-4cc26a721c92

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Theorems.hex_2c.hex_0c.Thm_GlobalTheory_UnitLemma_ProdId_finsum_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_31.hex_69.Thm_GlobalTheory_T_finite_classes_of_separable_charPoly
import Theorems.hex_fc.hex_7b.Thm_GlobalTheory_T_latticeCount_and_gramDetSign_norm_class
import Theorems.hex_b3.hex_bb.Thm_GlobalTheory_T_latticeCount_prod_of_idempotent_separable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
namespace GlobalTheory.UnitLemma.ProdId
theorem _root_.solution (B C : InvAlg K) (hs : (B.P * C.P).Separable)
    (he : ((1, 0) : B.A × C.A) ∈ Algebra.adjoin K.O ({(B.g, C.g)} : Set (B.A × C.A))) :
    (B.prod C).stSum = B.stSum * C.stSum := by
  haveI := GlobalTheory.T.finite_classes_of_separable_charPoly K B hs.of_mul_left
  haveI := GlobalTheory.T.finite_classes_of_separable_charPoly K C hs.of_mul_right
  exact finsum_prod B C (B.prod C).N B.N C.N (fun x u => (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K B x u).1)
    (fun x u => (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K C x u).1) (GlobalTheory.T.latticeCount_prod_of_idempotent_separable K B C he hs)
end GlobalTheory.UnitLemma.ProdId
