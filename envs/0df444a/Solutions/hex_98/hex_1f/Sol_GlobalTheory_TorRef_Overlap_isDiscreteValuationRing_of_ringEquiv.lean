-- Prove2me | solution 1 for GlobalTheory.TorRef.Overlap.isDiscreteValuationRing_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:12.560486+00:00
-- url     : https://prove2.me/submissions/646cabc4-2095-4cc6-b8e4-ac7c35b9f88f

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_cd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizationsStatement
import Definitions.hex_8a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkLocalizationEqGenerizationStatement
import Definitions.hex_50.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionDvrInjectiveStatement
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfInjectiveStatement
import Definitions.hex_20.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatible
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.Overlap
namespace GlobalTheory.TorRef.Overlap
theorem _root_.solution {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (e : A ≃+* B) (h : IsDiscreteValuationRing A) : IsDiscreteValuationRing B := by
  have : IsPrincipalIdealRing B := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : IsLocalRing B := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine { not_a_field' := ?_ }
  rw [Ne, ← IsLocalRing.isField_iff_maximalIdeal_eq]
  intro hF
  exact IsDiscreteValuationRing.not_isField A (MulEquiv.isField hF e.toMulEquiv)
end GlobalTheory.TorRef.Overlap
