-- Prove2me | solution 1 for GlobalTheory.HeckeEx.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T03:06:34.29682+00:00
-- url     : https://prove2.me/submissions/b6504844-34c5-41f8-9116-e62c5b6cf0d5

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_96.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTraceEqFinsumGeometricPointsEtaleStatement
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_bc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteEtaleAlgebraPullbackAffineStatement
import Definitions.hex_1b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivHeckeKernelSchemePointsHeckeKernelsStatement
import Definitions.hex_d7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLineGeneratorZariskiLocallyStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaleLinearHomFramedPointEigenbasesStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChangeStatement
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValueAtMultipleOfBaseChangedGeneratorStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelValueSumWeightTriangularFrameStatement
import Definitions.hex_29.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramesDifferByIsometryOfTriangularPeriodsStatement
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalIsometryOfTraceSimilitudeSqStatement
import Definitions.hex_68.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement
import Definitions.hex_e4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelSchemeStatement
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCuspSectionsOfDominatedRationalIsometriesStatement
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePointStatement
import Definitions.hex_0c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioLeTraceTermsStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamilyStatement
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeTransformOfPointLaws
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_5f.hex_fa.Thm_GlobalTheory_Frames_ChgBC_spMap_comp_ring
import Theorems.hex_4b.hex_4e.Thm_GlobalTheory_HeckeEx_bc_exists
import Theorems.hex_a9.hex_9a.Thm_GlobalTheory_HeckeEx_bc_unique
import Theorems.hex_a4.hex_08.Thm_GlobalTheory_HeckeEx_exists_term
import Theorems.hex_f0.hex_23.Thm_GlobalTheory_HkFam_heckeInFamilies
import Theorems.hex_da.hex_28.Thm_GlobalTheory_T_exists_equiv_heckeKernelScheme_points_heckeKernels
import Theorems.hex_eb.hex_3a.Thm_GlobalTheory_T_exists_finiteEtale_algebra_pullback_affine
import Theorems.hex_29.hex_fd.Thm_GlobalTheory_T_exists_trace_eq_finsum_geometric_points_etale
import Theorems.hex_0f.hex_c9.Thm_GlobalTheory_isReduced_algebra_of_smooth_of_isReduced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection (TotalAt FunAt)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
theorem solution (hr : 1 ≤ Dw.p + Dw.q) (hA : admitted l P p) (hT : TotalAt Xo c P p i)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {R : Type} [CommRing R] [IsReduced R]
    [Algebra c.F R] (y : FrPt Xo c R) :
    ∃ v : R, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (φ : R →ₐ[c.F] Ω) (z : FrPt Xo c Ω),
      FrMap φ y z → φ v = ∑ᶠ C, term P p i f z C := by
  obtain ⟨⟨Z, -⟩, -⟩ := heckeInFamilies E H Dw l Xo P p i hr hA
  obtain ⟨B, _, _, h, hfin, het, hh, -, hu⟩ := GlobalTheory.T.exists_finiteEtale_algebra_pullback_affine _ _ Z.π₁ Z.fin₁ Z.et₁ R y.x
  letI : Algebra c.F B := ((algebraMap R B).comp (algebraMap c.F R)).toAlgebra
  haveI : IsScalarTower c.F R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hred : IsReduced B := GlobalTheory.isReduced_algebra_of_smooth_of_isReduced R B
  obtain ⟨yB, hyB⟩ := bc_exists (IsScalarTower.toAlgHom c.F R B) y
  obtain ⟨b, hb⟩ := exists_term hA hT Z hf yB h (hh.trans hyB.1.symm)
  obtain ⟨v, hv⟩ := GlobalTheory.T.exists_trace_eq_finsum_geometric_points_etale R B hfin het b
  refine ⟨v, fun Ω _ _ _ φ z hz => ?_⟩
  obtain ⟨e, he⟩ := GlobalTheory.T.exists_equiv_heckeKernelScheme_points_heckeKernels E H Dw l Xo P p i Z.toKerScheme hA Ω z.x
  let k : {χ : B →+* Ω // χ.comp (algebraMap R B) = φ.toRingHom} → {w : Sp Ω ⟶ Z.Hk // w ≫ Z.π₁ = z.x} := fun χ =>
    ⟨spMap χ.1 ≫ h, by rw [Category.assoc, hh, ← Category.assoc, ChgBC.spMap_comp_ring, χ.2, hz.1]⟩
  have hk : Function.Bijective k := by
    rw [Function.bijective_iff_existsUnique]
    intro w
    obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ := hu Ω φ.toRingHom w.1 (w.2.trans hz.1)
    exact ⟨⟨χ, h₁⟩, Subtype.ext h₂, fun χ' h' => Subtype.ext (h₃ _ ⟨χ'.2, congrArg Subtype.val h'⟩)⟩
  refine (hv Ω φ.toRingHom).trans (finsum_eq_of_bijective (e ∘ k) (e.bijective.comp hk) fun χ => ?_)
  let χ' : B →ₐ[c.F] Ω := { χ.1 with commutes' := fun r => (RingHom.congr_fun χ.2 _).trans (φ.commutes r) }
  have hm : FrMap χ' yB z := by
    obtain ⟨w, hw⟩ := bc_exists χ' yB
    have := frMap_trans (Xo := Xo) (c := c) _ _ _ _ χ' y yB w hyB hw
    rw [show χ'.comp (IsScalarTower.toAlgHom c.F R B) = φ from AlgHom.ext (RingHom.congr_fun χ.2)] at this
    rwa [bc_unique hz this]
  exact hb Ω χ' z _ hm ((he (k χ) _).2 rfl)
