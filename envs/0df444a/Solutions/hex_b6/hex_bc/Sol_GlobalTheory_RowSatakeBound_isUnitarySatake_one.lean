-- Prove2me | solution 1 for GlobalTheory.RowSatakeBound.isUnitarySatake_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:48.653714+00:00
-- url     : https://prove2.me/submissions/ab7ee9b6-fca5-4708-86d3-9c0971b07390

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_4d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeBoundOfIsometricSphericalGLStatement
import Definitions.hex_a0.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SmallRowEigenvalues
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_LatHecke_subElem_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowSatakeBound
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.LatHecke
variable (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]
namespace GlobalTheory.RowSatakeBound
theorem _root_.solution : IsUnitarySatake O K 1 {1} := by
  refine ⟨rfl, ℂ, inferInstance, inferInstance, Representation.trivial ℂ _ ℂ, 1,
    fun g x => by simp, one_ne_zero, fun g _ => by simp, fun k hk s hs => ?_⟩
  have hcard : s.card = 1 := by
    have h1 := hs.ncard_eq
    rw [Set.ncard_coe_finset] at h1
    rw [h1]
    interval_cases k
    · rw [subElem_zero]
      exact (Set.ncard_image_of_injective _ Subtype.val_injective).trans (Set.ncard_singleton _)
    · rw [subElem_top]
      exact (Set.ncard_image_of_injective _ Subtype.val_injective).trans (Set.ncard_singleton _)
  interval_cases k
  · simp [hcard, Multiset.esymm]
  · simp [hcard, Multiset.esymm, Multiset.powersetCard_one]
end GlobalTheory.RowSatakeBound
