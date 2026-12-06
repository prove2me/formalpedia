-- Prove2me | solution 1 for GlobalTheory.CarriedPart.parts_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:27:47.356057+00:00
-- url     : https://prove2.me/submissions/15e96db4-f9c4-4764-9b3a-cb4d358bc16b

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_02.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjointStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodFormsBaseLevelIffGoodProjection
import Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodForms
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_59.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodRationalEigenformHittingCarriedPart
import Theorems.hex_40.hex_5c.Thm_GlobalTheory_CarriedPart_inner_eq_zero_of_eig
import Theorems.hex_95.hex_3a.Thm_GlobalTheory_CarriedPart_evC_single_one
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CarriedPart
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.CarriedPart
theorem _root_.solution (R : RealDat D A Ks) (SF : Finset (HeightOneSpectrum (𝓞 D.host.F))) (i : Fin D.R.m)
    (h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ (R.HW i (sg0 D A)).H) (hNorm : NormalFam (Good R A.μ0) h)
    (heH : ∀ c, ∀ x ∈ Wcc R SF i c, eH R i x = x)
    (hEv : ∀ c P, Good R A.μ0 P → ∀ cc, ∀ x ∈ Wcc R SF i c, h P cc x = evC (Wc D i) P (c P) cc • x)
    (hLast : ∀ (c : Pl D.host.E → List ℤ → ℂ) x, eH R i x = x →
      (∀ P d, Good R A.μ0 P → IsLab (Wc D i) P d → h P (Finsupp.single d 1) x = c P d • x) → x ∈ Wcc R SF i c) :
    ∀ c c', Wcc R SF i c ≠ Wcc R SF i c' → ∀ x ∈ Wcc R SF i c, ∀ x' ∈ Wcc R SF i c', ⟪x, x'⟫_ℂ = 0 := by
  intro c1 c2 hne x1 hx1 x2 hx2
  by_cases hall : ∀ P d, Good R A.μ0 P → IsLab (Wc D i) P d → c1 P d = c2 P d
  · exfalso
    apply hne
    apply le_antisymm
    · intro z hz
      refine hLast c2 z (heH c1 z hz) fun P d hP hd => ?_
      rw [hEv c1 P hP _ z hz, evC_single_one _ _ _ hd, hall P d hP hd]
    · intro z hz
      refine hLast c1 z (heH c2 z hz) fun P d hP hd => ?_
      rw [hEv c2 P hP _ z hz, evC_single_one _ _ _ hd, hall P d hP hd]
  · push_neg at hall
    obtain ⟨P, d, hP, hd, hcd⟩ := hall
    have hν : LinearMap.adjoint (h P (Finsupp.single d 1)) x2 =
        evC (Wc D i) P (c2 P) (dualC (Finsupp.mapRange star (star_zero ℂ) (Finsupp.single d 1))) • x2 := by
      rw [hNorm.2 P hP]
      exact hEv c2 P hP _ x2 hx2
    refine inner_eq_zero_of_eig (h P (Finsupp.single d 1)) (hEv c1 P hP _ x1 hx1) (hEv c2 P hP _ x2 hx2) hν ?_
    rw [evC_single_one _ _ _ hd, evC_single_one _ _ _ hd]
    exact hcd
end GlobalTheory.CarriedPart
