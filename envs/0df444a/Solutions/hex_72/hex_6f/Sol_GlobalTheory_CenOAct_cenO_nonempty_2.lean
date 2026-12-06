-- Prove2me | solution 2 for GlobalTheory.CenOAct.cenO_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:18.585944+00:00
-- url     : https://prove2.me/submissions/6046c7d9-0977-46ab-b87d-aa64ba9edeeb

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraActionStatement
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentreStatement
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegralStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValuationNonnegRingOfIntegersNumberFieldStatement
import Definitions.hex_ee.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIntegralPreservesLocalisedLatticeImageStatement
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
import Theorems.hex_11.hex_d2.Thm_GlobalTheory_CenOAct_zA_comm
import Theorems.hex_8b.hex_8c.Thm_GlobalTheory_CenOAct_zA_act
import Theorems.hex_a2.hex_67.Thm_GlobalTheory_CenOAct_hL_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_a0.Thm_GlobalTheory_T_addValuation_nonneg_ringOfIntegers_numberField
import Theorems.hex_8e.hex_cd.Thm_GlobalTheory_T_center_monoidAlgebra_le_span_centralIntegral
import Theorems.hex_2b.hex_7c.Thm_GlobalTheory_T_centralIntegral_preserves_localisedLatticeImage
import Theorems.hex_c7.hex_29.Thm_GlobalTheory_T_comparisonMap_intertwines_groupAlgebra_action
import Theorems.hex_8d.hex_90.Thm_GlobalTheory_T_mem_heckeEig_of_image_moved_by_centre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOAct
namespace GlobalTheory.CenOAct
theorem _root_.solution : ∀ D : D7, (∀ i, Nonempty (Sec D i)) → ZLStable D → CenInt D → OnMtPreservesTypeV D → Nonempty (CenO D) := by
  intro D hS _ hInt hTy
  haveI : ∀ k : Fin 2, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  haveI : Finite (G0g D.nd) := inferInstance
  have S : ∀ i, Sec D i := fun i => (hS i).some
  have hint : ∀ (i : D.nd.Loc) (a : 𝓞 D.what₂.LL), D.nd.embK i (a : D.what₂.LL) ∈
      (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))).range := fun i a =>
    (D.nd.embK_w i a).1 (GlobalTheory.T.addValuation_nonneg_ringOfIntegers_numberField D.what₂.LL (D.what₂.places.val (D.nd.w i)) a)
  have hL : ∀ i, ∀ z ∈ CenR D i, ∀ m : D.nd.Mt i, ∃ m' : D.nd.Mt i, J (S i) m' = psi D i z (J (S i) m) :=
    fun i => hL_of (S i) (GlobalTheory.T.centralIntegral_preserves_localisedLatticeImage D i (S i) (hint i) (GlobalTheory.T.comparisonMap_intertwines_groupAlgebra_action D i (S i) hTy) hInt)
      (fun z hz => GlobalTheory.T.center_monoidAlgebra_le_span_centralIntegral (D.nd.O i) (G0g D.nd) z hz)
  exact ⟨{ zO := fun i => zA (S i) (hL i)
           zO_comm := fun i z f => zA_comm (S i) (hL i) (GlobalTheory.T.mem_heckeEig_of_image_moved_by_centre D i (S i) hTy) z f
           zO_act := fun i z x y h => zA_act (S i) (hL i) (GlobalTheory.T.comparisonMap_intertwines_groupAlgebra_action D i (S i) hTy) z x y h }⟩
end GlobalTheory.CenOAct
