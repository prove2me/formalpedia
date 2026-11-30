-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.sec_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:32.571757+00:00
-- url     : https://prove2.me/submissions/49582e52-6b7e-4751-a318-c396ad80f2d2

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_7e.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_sec_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable (Γ : QFGroup R T) {U : Γ.G.left.Opens} (hU : IsAffineOpen U)
variable {Γ hU}
variable [Algebra R Γ(Γ.G.left, U)]
  (hρ : hU.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))))
include hρ
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution (hF : Γ.IsFinOpenSub U) : Module.Projective R Γ(Γ.G.left, U) := by
  have := Γ.flat
  have := Γ.finPres
  have := sec_finite hρ hF
  have h : Flat (hU.fromSpec ≫ Γ.G.hom) := inferInstance
  have h' : LocallyOfFinitePresentation (hU.fromSpec ≫ Γ.G.hom) := inferInstance
  rw [hρ] at h h'
  have : Module.Flat R Γ(Γ.G.left, U) := RingHom.flat_algebraMap_iff.1 (Flat.SpecMap_iff.1 h)
  have : Algebra.FinitePresentation R Γ(Γ.G.left, U) :=
    RingHom.finitePresentation_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 h')
  have := Module.FinitePresentation.of_finite_of_finitePresentation R Γ(Γ.G.left, U)
  exact Module.Flat.projective_of_finitePresentation
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
