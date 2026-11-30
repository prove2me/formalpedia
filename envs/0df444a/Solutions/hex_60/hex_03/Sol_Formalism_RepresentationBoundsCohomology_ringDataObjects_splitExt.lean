-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.splitExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:19:58.741133+00:00
-- url     : https://prove2.me/submissions/09f36400-c951-4d22-a2cd-d3a9378c5560

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Theorems.hex_47.hex_e9.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_local_of_complete
import Theorems.hex_54.hex_20.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_exists_ramification
import Theorems.hex_f6.hex_14.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_sep_splitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG
set_option maxHeartbeats 1000000
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : StatSplitExt := by
  intro O _ _ _ _ X _ P hmon hsep
  let K := FractionRing O
  let Q : Polynomial K := ∏ x, (P x).map (algebraMap O K)
  let L := Q.SplittingField
  have hsepL : Algebra.IsSeparable K L := sep_splitting (fun x => (P x).map (algebraMap O K)) hsep L
  let O' := integralClosure O L
  have hfin : Module.Finite O O' := IsIntegralClosure.finite O K L O'
  have htf : Module.IsTorsionFree O L := Module.IsTorsionFree.trans_faithfulSMul O K L
  have hfree : Module.Free O O' := IsIntegralClosure.module_free O K L O'
  have hded : IsDedekindDomain O' := inferInstance
  have hloc : IsLocalRing O' := local_of_complete O O'
  have hinj : Function.Injective (algebraMap O O') := FaithfulSMul.algebraMap_injective O O'
  have hnf : ¬ IsField O' := fun h =>
    IsDiscreteValuationRing.not_isField O (isField_of_isIntegral_of_isField hinj h)
  have hdvr : IsDiscreteValuationRing O' := ((IsDiscreteValuationRing.TFAE O' hnf).out 0 2).mpr hded
  obtain ⟨e, he⟩ := exists_ramification O O' hinj
  refine ⟨O', inferInstance, inferInstance, hdvr, inferInstance, hfree, hfin, e, he, fun x => ?_⟩
  have hfr : IsFractionRing O' L := integralClosure.isFractionRing_of_finite_extension K L
  let σ : L →+* FractionRing O' := (FractionRing.algEquiv O' L).symm.toRingEquiv.toRingHom
  have hσ : (algebraMap O' (FractionRing O')).comp (algebraMap O O') =
      σ.comp ((algebraMap K L).comp (algebraMap O K)) := by
    refine RingHom.ext fun y => ?_
    have h1 : algebraMap K L (algebraMap O K y) = algebraMap O' L (algebraMap O O' y) := by
      rw [← IsScalarTower.algebraMap_apply O K L, ← IsScalarTower.algebraMap_apply O O' L]
    show _ = (FractionRing.algEquiv O' L).symm (algebraMap K L (algebraMap O K y))
    rw [h1, AlgEquiv.commutes]
    rfl
  rw [hσ, ← Polynomial.map_map, ← Polynomial.map_map]
  refine Polynomial.Splits.map ?_ σ
  have hQ : (Q.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits Q
  have hQ0 : Q.map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero (Finset.prod_ne_zero_iff.mpr fun x _ => ((hmon x).map _).ne_zero)
  exact hQ.of_dvd hQ0 (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)))
end Formalism.RepresentationBoundsCohomology.ringDataObjects
