-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.index_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:21.058132+00:00
-- url     : https://prove2.me/submissions/64af0e2f-7f18-44a5-9516-17fd2bac6484

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_ba.hex_f1.Thm_GlobalTheory_ExportFromInputs_sIdx_map
import Theorems.hex_d7.hex_c0.Thm_GlobalTheory_ExportFromInputs_isLatIn_map
import Theorems.hex_cc.hex_03.Thm_GlobalTheory_ExportFromInputs_span_rTensor
import Theorems.hex_c3.hex_a8.Thm_GlobalTheory_ExportFromInputs_baseChange_tower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_27.Thm_GlobalTheory_isLatIn_baseChange
import Theorems.hex_54.hex_10.Thm_GlobalTheory_sIdx_add_and_mono
import Theorems.hex_aa.hex_f8.Thm_GlobalTheory_sIdx_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution {O R S W : Type} [CommRing O] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O R] [Algebra R S] [Algebra O S]
    [IsScalarTower O R S] [AddCommGroup W] [Module O W] (hinj : Function.Injective (algebraMap R S))
    [Module.Finite R S] (l : ℕ) {V T : Submodule O W} {L : Submodule R (R ⊗[O] W)} {e : ℝ}
    (hT : IsLatIn (T.baseChange R) (V.baseChange R)) (hL : IsLatIn L (V.baseChange R))
    (h : sIdx l (T.baseChange R) L ≤ e) (M : Submodule S (S ⊗[O] W)) (hM : IsLatIn M (V.baseChange S)) :
    sIdx l M (Submodule.span S
      ((LinearMap.rTensor W (IsScalarTower.toAlgHom O R S).toLinearMap) '' (L : Set (R ⊗[O] W)))) ≤
      sIdx l M (T.baseChange S) + e := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsLocalHom (algebraMap R S) := Algebra.IsIntegral.isLocalHom _ _
  rw [span_rTensor]
  have h1 := isLatIn_map (TensorProduct.AlgebraTensorModule.cancelBaseChange O R S S W).toLinearMap
    (isLatIn_baseChange S hinj hT)
  have h2 := isLatIn_map (TensorProduct.AlgebraTensorModule.cancelBaseChange O R S S W).toLinearMap
    (isLatIn_baseChange S hinj hL)
  have h3 := (sIdx_baseChange R S hinj _ l _ _ _ hT hL).2
  rw [← sIdx_map _ (TensorProduct.AlgebraTensorModule.cancelBaseChange O R S S W).injective] at h3
  rw [← baseChange_tower] at h1 h2 h3
  rw [← baseChange_tower] at h1
  rw [(sIdx_add_and_mono S _ l _ _ _ _ hM h1 h2).1]
  linarith
end GlobalTheory.ExportFromInputs
