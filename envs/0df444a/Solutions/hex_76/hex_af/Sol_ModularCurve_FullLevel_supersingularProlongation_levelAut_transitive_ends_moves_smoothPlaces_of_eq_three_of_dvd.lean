-- Prove2me | solution 1 for ModularCurve.FullLevel.supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:09.976215+00:00
-- url     : https://prove2.me/submissions/90dcaf5e-31fb-539b-bd2b-1c0b6833afcc

import Definitions.hex_18.hex_81.Def_ModularCurve_FullLevelSemistableCovering
import Definitions.hex_65.hex_8f.Def_ModularCurve_SupersingularNodePlaces
import Definitions.hex_34.hex_d1.Def_AlgebraicCurve_ConstantReduction
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_e5.hex_69.Def_AlgebraicCurve_RegularProlongation
import Definitions.hex_4e.hex_fd.Def_AlgebraicCurve_ResidueDiscs
import Definitions.hex_c8.hex_c1.Def_AlgebraicCurve_SemistableCharts
import Definitions.hex_6f.hex_d0.Def_ModularCurve_FullLevelSemistableCoveringW2
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_b5.hex_30.Def_ModularCurve_PlaceWidthChar
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_fb.hex_2e.Def_GaloisRep_TameCharacter
import Definitions.hex_97.hex_cb.Def_ModularCurve_UVCrossingModel
import Definitions.hex_cf.hex_38.Def_AlgebraicCurve_DivisorPushPull
import Definitions.hex_07.hex_39.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.hex_16.hex_f2.Thm_ModularCurve_FullLevel_supersingularProlongation_not_mem_ends_iff_affine_and_exists_levelAut_smul_ne_of_eq_three_of_dvd
import Theorems.hex_1a.hex_68.Thm_DrinfeldCurve_exists_sl_hFunctionFieldAction_smul_eq_of_not_mem
import Theorems.hex_82.hex_47.Thm_CongruenceSubgroup_exists_mem_Gamma_map_eq_of_not_dvd
import Theorems.hex_f6.hex_b4.Thm_AlgebraicCurve_Place_exists_restrict_eq
import Theorems.hex_eb.hex_4c.Thm_ValuationSubring_isAlgClosed_residueField_algebraicClosure_rat
import Theorems.hex_5f.hex_08.Thm_DrinfeldCurve_isDomain_coordRing_of_ne_one
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_FullLevel_supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd
p2m_attr_erase "instance" "AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.kw_ffgc_finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring_definitions AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersIntegersCompletion ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.kw_ffgc_continuousSMul_adicCompletionComap AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersCompletionCompletion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_definitions IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_definitions AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.KwNo6Pin.isLocalRing_completion"
p2m_attr_erase "simp" "AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.kw_ffgc_adicCompletionComapIntegers_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.Lg37.Lg37CompletionSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq"
p2m_attr_erase "simp" "AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq"

set_option autoImplicit false

open AlgebraicCurve ModularCurve ModularCurve.FullLevel IsLocalRing CongruenceSubgroup ModularCurve.UVCrossingModel
open scoped MatrixGroups

attribute [local instance] ModularCurve.instDecidableEqResidueFieldSemistable
  ModularCurve.instAlgebraResidueFieldModularFunctionFieldCSemistable

noncomputable section

namespace C1bKit

open AlgebraicCurve DrinfeldCurve
open scoped Pointwise

section Drinfeld

variable (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [Algebra (GaloisField q 2) k] [IsDomain (CoordRing q k)]

abbrev xL : drinfeldFunctionField q k := algebraMap (CoordRing q k) (drinfeldFunctionField q k) (x q k)
abbrev yL : drinfeldFunctionField q k := algebraMap (CoordRing q k) (drinfeldFunctionField q k) (y q k)

variable (C : Subgroup (rootsOfUnity (q + 1) (GaloisField q 2)))

def gen (ζ : ↥C) : drinfeldFunctionField q k ≃ₐ[k] drinfeldFunctionField q k :=
  hFunctionFieldAction q k ⟨(1, ((ζ : rootsOfUnity (q + 1) (GaloisField q 2)) : (GaloisField q 2)ˣ)),
    one_mem_hSubgroup_of_mem q ζ⟩

def G : Subgroup (drinfeldFunctionField q k ≃ₐ[k] drinfeldFunctionField q k) :=
  Subgroup.closure (Set.range (gen q k C))

theorem quotField_eq : quotField q k C = IntermediateField.fixedField (G q k C) := rfl

theorem gen_one : gen q k C 1 = 1 := by
  have : (⟨(1, (((1 : ↥C) : rootsOfUnity (q + 1) (GaloisField q 2)) : (GaloisField q 2)ˣ)),
      one_mem_hSubgroup_of_mem q _⟩ : ↥(hSubgroup q)) = 1 := rfl
  rw [gen, this, map_one]

theorem gen_mul (ζ η : ↥C) : gen q k C (ζ * η) = gen q k C ζ * gen q k C η := by
  rw [gen, gen, gen, ← map_mul]
  congr 1
  apply Subtype.ext
  change ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)),
      (((ζ * η : ↥C) : rootsOfUnity (q + 1) (GaloisField q 2)) : (GaloisField q 2)ˣ)) =
    ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) * 1,
      ((ζ : rootsOfUnity (q + 1) (GaloisField q 2)) : (GaloisField q 2)ˣ) *
        ((η : rootsOfUnity (q + 1) (GaloisField q 2)) : (GaloisField q 2)ˣ))
  rw [mul_one]
  rfl

def genHom : ↥C →* (drinfeldFunctionField q k ≃ₐ[k] drinfeldFunctionField q k) where
  toFun := gen q k C
  map_one' := gen_one q k C
  map_mul' := gen_mul q k C

theorem G_eq_range : G q k C = (genHom q k C).range := by
  rw [G]
  have : Set.range (gen q k C) = ((genHom q k C).range : Set _) := rfl
  rw [this, Subgroup.closure_eq]

scoped instance finite_G : Finite ↥(G q k C) := by
  rw [G_eq_range]
  exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective (genHom q k C))

scoped instance finiteDimensional_quotField :
    FiniteDimensional ↥(quotField q k C) (drinfeldFunctionField q k) :=
  (inferInstance : FiniteDimensional (FixedPoints.subfield ↥(G q k C) (drinfeldFunctionField q k))
    (drinfeldFunctionField q k))

scoped instance isSeparable_quotField :
    Algebra.IsSeparable ↥(quotField q k C) (drinfeldFunctionField q k) :=
  (inferInstance : Algebra.IsSeparable (FixedPoints.subfield ↥(G q k C) (drinfeldFunctionField q k))
    (drinfeldFunctionField q k))

theorem algebraMap_mem_of (v : Place k (drinfeldFunctionField q k)) (hx : xL q k ∈ v.toValuationSubring)
    (hy : yL q k ∈ v.toValuationSubring) (a : CoordRing q k) :
    algebraMap (CoordRing q k) (drinfeldFunctionField q k) a ∈ v.toValuationSubring := by
  obtain ⟨p, rfl⟩ := mk_surjective q k a
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : mk q k (MvPolynomial.C c) = algebraMap k (CoordRing q k) c := (mk q k).commutes c
    rw [this, ← IsScalarTower.algebraMap_apply]
    exact v.algebraMap_mem' c
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · exact hx
    · exact hy

end Drinfeld

end C1bKit
p2m_reactivate "P2MW.S_ModularCurve_FullLevel_supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd.C1bKit"

end
p2m_reactivate "P2MW.S_ModularCurve_FullLevel_supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd.C1bKit"

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 3200000 in
theorem solution
    (q : ℕ) [Fact q.Prime] (hq3 : q = 3) (M' : ℕ) [NeZero M'] (hqM' : ¬ q ∣ M')
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ12 : ℓ % 12 = 11) (hℓM' : ℓ ∣ M')
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    (W : Finset (Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')))
    (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces q M' (ResidueField A))
    (hle : modularFunctionFieldBar M' ≤ fieldBar q M')
    (R₀ : ConstantReduction A ↥(modularFunctionFieldBar M') (modularFunctionFieldC (ResidueField A) M'))
    (hR₀ : ∀ (y : LaurentSeries ↥A) (hy : coeffMap A.subtype y ∈ modularFunctionFieldBar M'),
      ∃ h : (⟨coeffMap A.subtype y, hy⟩ : ↥(modularFunctionFieldBar M')) ∈ R₀.integers,
        ((R₀.residue ⟨_, h⟩ : modularFunctionFieldC (ResidueField A) M') : LaurentSeries (ResidueField A)) =
          coeffMap (IsLocalRing.residue ↥A) y)
    (s : ↥W)

    (FSS : Type) [Field FSS] [Algebra (ResidueField A) FSS]
    (R : RegularProlongation A (fieldBar q M') FSS)
    (N : Finset (Place (ResidueField ↥A) FSS))
    (Sx : Place (ResidueField ↥A) FSS → Subring ↥(fieldBar q M'))
    (φx : (Q : Place (ResidueField ↥A) FSS) → (Polynomial ↥A →+* ↥(Sx Q)))
    (χ₀x : (Q : Place (ResidueField ↥A) FSS) → (↥(Sx Q) →+* ResidueField ↥A))
    (Dx : Place (ResidueField ↥A) FSS → Set (Place (AlgebraicClosure ℚ) ↥(fieldBar q M')))
    (h0 : (∃ t : FSS, Transcendental (ResidueField A) t))
    (h1 : (∀ (f : ↥(modularFunctionFieldBar M')) (hf : f ∈ R₀.integers),
        (∀ P : Place (AlgebraicClosure ℚ) ↥(modularFunctionFieldBar M'),
          0 ≤ P.ord ((⟨coeffEmb (AlgebraicClosure ℚ) jq,
            coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
            ↥(modularFunctionFieldBar M')) : ↥(modularFunctionFieldBar M')) → 0 ≤ P.ord (f : ↥(modularFunctionFieldBar M'))) →
        (R₀.residue ⟨f, hf⟩ : modularFunctionFieldC (ResidueField A) M') ∈
            (s : Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')).toValuationSubring →
          ∃ hC : (IntermediateField.inclusion hle f : fieldBar q M') ∈ R.integers,
            R.residue ⟨_, hC⟩ = algebraMap (ResidueField A) FSS
              ((s : Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')).evalAt
                (R₀.residue ⟨f, hf⟩))))
    (h2 : (∀ (ζ : Idx q) (γ : SL(2, ℤ)), γ ∈ Gamma0 M' →
        R.integers.comap (levelAutBar q M' ζ γ).toAlgHom.toRingHom = R.integers))
    (hcard : N.card = q + 1)
    (hpkg : (∀ Q : Place (ResidueField ↥A) FSS, Q ∉ N →

          (∀ a : ↥A, algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ)) ∈ Sx Q) ∧
          (φx Q).FormallySmooth ∧ (φx Q).FormallyUnramified ∧
          (∀ a : ↥A, ((φx Q (Polynomial.C a) : ↥(Sx Q)) : ↥(fieldBar q M')) = algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') (a : (AlgebraicClosure ℚ))) ∧
          (∀ a : ↥A, χ₀x Q (φx Q (Polynomial.C a)) = IsLocalRing.residue ↥A a) ∧
          χ₀x Q (φx Q Polynomial.X) = 0 ∧
          (∀ c : ↥A, IsLocalRing.residue ↥A c = 0 →
            ∃! χ : ↥(Sx Q) →+* ↥A, (∀ a : ↥A, χ (φx Q (Polynomial.C a)) = a) ∧
              (∀ f : ↥(Sx Q), IsLocalRing.residue ↥A (χ f) = χ₀x Q f) ∧ χ (φx Q Polynomial.X) = c) ∧
          (∀ f : ↥(Sx Q), ∃ hR : (f : ↥(fieldBar q M')) ∈ R.integers, ∃ hm : R.residue ⟨(f : ↥(fieldBar q M')), hR⟩ ∈ Q.toValuationSubring,
            IsLocalRing.residue ↥Q.toValuationSubring ⟨R.residue ⟨(f : ↥(fieldBar q M')), hR⟩, hm⟩ =
              algebraMap (ResidueField ↥A) Q.ResidueField (χ₀x Q f)) ∧
          (∃ hR : ((φx Q Polynomial.X : ↥(Sx Q)) : ↥(fieldBar q M')) ∈ R.integers,
            Q.ord (R.residue ⟨((φx Q Polynomial.X : ↥(Sx Q)) : ↥(fieldBar q M')), hR⟩) = 1) ∧
          (∀ P, P ∈ Dx Q ↔ (P.IsRational ∧ (∀ f : ↥(Sx Q), (f : ↥(fieldBar q M')) ∈ P.toValuationSubring ∧ P.evalAt (f : ↥(fieldBar q M')) ∈ A) ∧
            (∀ f : ↥(Sx Q), A.valuation (P.evalAt (f : ↥(fieldBar q M'))) < 1 ↔ χ₀x Q f = 0))) ∧
          (∀ χ : ↥(Sx Q) →+* ↥A, (∀ a : ↥A, χ (φx Q (Polynomial.C a)) = a) →
            (∀ f : ↥(Sx Q), IsLocalRing.residue ↥A (χ f) = χ₀x Q f) →
            ∃! P, P ∈ Dx Q ∧ ∀ f : ↥(Sx Q), P.evalAt (f : ↥(fieldBar q M')) = ((χ f : ↥A) : (AlgebraicClosure ℚ))) ∧
          (∀ P ∈ Dx Q, ∀ f : ↥(fieldBar q M'), f ∈ P.toValuationSubring ↔
            ∃ g h : ↥(Sx Q), P.evalAt (h : ↥(fieldBar q M')) ≠ 0 ∧ f * (h : ↥(fieldBar q M')) = (g : ↥(fieldBar q M'))) ∧
          (∀ f : ↥(fieldBar q M'), f ≠ 0 → (∀ P ∈ Dx Q, P.ord f = 0) →
            ∃ (c : (AlgebraicClosure ℚ)) (u : (↥(Sx Q))ˣ), c ≠ 0 ∧ algebraMap (AlgebraicClosure ℚ) ↥(fieldBar q M') c * f = ((u : ↥(Sx Q)) : ↥(fieldBar q M'))) ∧
          (∀ f : ↥(fieldBar q M'), f ∈ R.integers → (∀ P ∈ Dx Q, f ∈ P.toValuationSubring) → f ∈ Sx Q)))
    (hdisj : (∀ Q Q' : Place (ResidueField ↥A) FSS, Q ∉ N → Q' ∉ N → ∀ P, P ∈ Dx Q → P ∈ Dx Q' → Q = Q'))
    (hcusp : (∀ Q : Place (ResidueField ↥A) FSS, Q ∉ N → ∀ P ∈ Dx Q, 0 ≤ P.ord (IntermediateField.inclusion hle (⟨coeffEmb (AlgebraicClosure ℚ) jq,
              coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionField_le_full M' (jq_mem M'))⟩ :
              ↥(modularFunctionFieldBar M')) : fieldBar q M')))
    (heqv : (∀ τ ∈ Subgroup.closure {τ : ↥(fieldBar q M') ≃ₐ[AlgebraicClosure ℚ] ↥(fieldBar q M') |
            ∃ (ζ : Idx q) (γ : SL(2, ℤ)), γ ∈ Gamma0 M' ∧ τ = levelAutBar q M' ζ γ},
          ∀ (hτ : ∀ f : ↥(fieldBar q M'), τ f ∈ R.integers ↔ f ∈ R.integers) (Q : Place (ResidueField ↥A) FSS),
            (R.resAut τ hτ • Q ∈ N ↔ Q ∈ N) ∧
            (Q ∉ N → AlgebraicCurve.RegularProlongation.smulDisc τ (Dx Q) = Dx (R.resAut τ hτ • Q))))

    (hdl : (∀ (inst : Algebra (GaloisField q 2) (ResidueField ↥A)),
          ∀ (_ : IsDomain (DrinfeldCurve.CoordRing q (ResidueField ↥A))),
          ∀ (ζ : Idx q),
          ∃ (Cs : Subgroup (rootsOfUnity (q + 1) (GaloisField q 2)))
            (e : FSS ≃ₐ[ResidueField ↥A] ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)),
            Nat.card Cs = 2 * placeWidthChar q M' (s : Place (ResidueField A) (modularFunctionFieldC (ResidueField A) M')) ∧
            (∀ (γ : SL(2, ℤ)), γ ∈ Gamma0 M' →
              ∀ (hτ : ∀ f : ↥(fieldBar q M'), levelAutBar q M' ζ γ⁻¹ f ∈ R.integers ↔ f ∈ R.integers)
                (hmem : (redQ q γ, (1 : (GaloisField q 2)ˣ)) ∈ DrinfeldCurve.hSubgroup q),
                ∀ x : FSS,
                  ((e (R.resAut (levelAutBar q M' ζ γ⁻¹) hτ x) : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) =
                    DrinfeldCurve.hFunctionFieldAction q (ResidueField ↥A) ⟨_, hmem⟩ ((e x : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A))))) :
        (∀ x x' : Place (ResidueField ↥A) FSS, x ∈ N → x' ∈ N →
          ∃ (ζ : Idx q) (γ : SL(2, ℤ)) (_ : γ ∈ Gamma0 M')
            (hτ : ∀ f : ↥(fieldBar q M'), levelAutBar q M' ζ γ f ∈ R.integers ↔ f ∈ R.integers),
            R.resAut (levelAutBar q M' ζ γ) hτ • x = x') ∧
        (∀ Q : Place (ResidueField ↥A) FSS, Q ∉ N →
          ∃ (ζ : Idx q) (γ : SL(2, ℤ)) (_ : γ ∈ Gamma0 M')
            (hτ : ∀ f : ↥(fieldBar q M'), levelAutBar q M' ζ γ f ∈ R.integers ↔ f ∈ R.integers),
            R.resAut (levelAutBar q M' ζ γ) hτ • Q ≠ Q) := by
  classical
  have hqp : q.Prime := Fact.out

  haveI hκ : IsAlgClosed (ResidueField ↥A) := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  haveI : CharP (ResidueField ↥A) q := by
    have hq' : ((q : ↥A) : AlgebraicClosure ℚ) = (q : AlgebraicClosure ℚ) := by norm_cast
    have hmem : (q : ↥A) ∈ maximalIdeal ↥A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, hq']; exact hA
    have h0 : ((q : ℕ) : ResidueField ↥A) = 0 := by
      rw [← map_natCast (IsLocalRing.residue ↥A), IsLocalRing.residue_eq_zero_iff]; exact hmem
    exact (CharP.charP_iff_prime_eq_zero hqp).mpr h0
  letI : Algebra (ZMod q) (ResidueField ↥A) := ZMod.algebra _ q
  letI inst : Algebra (GaloisField q 2) (ResidueField ↥A) :=
    (IsAlgClosed.lift (M := ResidueField ↥A) (R := ZMod q) (S := GaloisField q 2)).toRingHom.toAlgebra
  haveI hdom : IsDomain (DrinfeldCurve.CoordRing q (ResidueField ↥A)) :=
    DrinfeldCurve.isDomain_coordRing_of_ne_one q hqp.ne_one (ResidueField ↥A)

  haveI : NeZero ((q : ℕ) : AlgebraicClosure ℚ) := ⟨by exact_mod_cast hqp.ne_zero⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) q
  let ζ : Idx q := Idx.mk ζ0 hζ0

  obtain ⟨Cs, e, hCs, hlaw⟩ := hdl inst hdom ζ
  obtain ⟨hNiff, hmove⟩ :=
    ModularCurve.FullLevel.supersingularProlongation_not_mem_ends_iff_affine_and_exists_levelAut_smul_ne_of_eq_three_of_dvd
      q hq3 M' hqM' ℓ hℓ hℓ12 hℓM' A FSS R N h2 hcard (fun τ hτm hτ Q => (heqv τ hτm hτ Q).1) inst hdom ζ Cs e hlaw
  refine ⟨?_, fun Q hQ => ?_⟩
  swap
  · obtain ⟨γ, hγ, hτ, hne⟩ := hmove Q hQ
    exact ⟨ζ, γ, hγ, hτ, hne⟩

  intro x x' hx hx'

  let eR : FSS ≃+* ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs) := e.toRingEquiv
  have heR : ∀ a : ResidueField ↥A, eR (algebraMap (ResidueField ↥A) FSS a) =
      algebraMap (ResidueField ↥A) ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs) a := fun a => e.commutes a
  let Φ : Place (ResidueField ↥A) FSS → Place (ResidueField ↥A) ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs) :=
    fun Q => AlgebraicCurve.Place.congrRingEquiv eR heR Q
  have memΦ : ∀ (Q : Place (ResidueField ↥A) FSS) (z : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)),
      z ∈ (Φ Q).toValuationSubring ↔ e.symm z ∈ Q.toValuationSubring := fun Q z => by
    change z ∈ (AlgebraicCurve.Place.congrRingEquiv eR heR Q).toValuationSubring ↔ _
    rw [AlgebraicCurve.Place.congrRingEquiv_toValuationSubring, ValuationSubring.mem_comap]
    rfl

  have lift : ∀ Q : Place (ResidueField ↥A) FSS, Q ∈ N →
      ∃ v : Place (ResidueField ↥A) (DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)),
        v.restrict ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs) = Φ Q ∧
        (C1bKit.xL q (ResidueField ↥A) ∉ v.toValuationSubring ∨ C1bKit.yL q (ResidueField ↥A) ∉ v.toValuationSubring) := by
    intro Q hQN
    obtain ⟨v, hv⟩ := AlgebraicCurve.Place.exists_restrict_eq
      (M := DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) (Φ Q)
    refine ⟨v, hv, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply (hNiff Q).mpr _ hQN
    intro z hz
    obtain ⟨a, ha⟩ := hz
    rw [← memΦ, ← hv, AlgebraicCurve.Place.mem_restrict_iff]
    change (z : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) ∈ v.toValuationSubring
    rw [← ha]
    exact C1bKit.algebraMap_mem_of q (ResidueField ↥A) v hcon.1 hcon.2 a
  obtain ⟨v, hv, hvinf⟩ := lift x hx
  obtain ⟨v', hv', hv'inf⟩ := lift x' hx'

  obtain ⟨g, hg⟩ := DrinfeldCurve.exists_sl_hFunctionFieldAction_smul_eq_of_not_mem q (ResidueField ↥A) v v' hvinf hv'inf

  obtain ⟨γ₀, hγ₀, hmap⟩ := (CongruenceSubgroup.exists_mem_Gamma_map_eq_of_not_dvd M' q hqM').1 g⁻¹
  have hγ₀' : γ₀ ∈ Gamma0 M' := by
    rw [CongruenceSubgroup.Gamma0_mem]
    exact (CongruenceSubgroup.Gamma_mem.mp hγ₀).2.2.1
  set γ : SL(2, ℤ) := γ₀⁻¹ with hγdef
  have hγ : γ ∈ Gamma0 M' := inv_mem hγ₀'
  have hγinv : γ⁻¹ ∈ Gamma0 M' := inv_mem hγ
  have hτ : ∀ f : ↥(fieldBar q M'), levelAutBar q M' ζ γ⁻¹ f ∈ R.integers ↔ f ∈ R.integers := by
    intro f
    have := SetLike.ext_iff.mp (h2 ζ γ⁻¹ hγinv) f
    rw [ValuationSubring.mem_comap] at this
    exact this
  have hmem : (redQ q γ, (1 : (GaloisField q 2)ˣ)) ∈ DrinfeldCurve.hSubgroup q :=
    DrinfeldCurve.toGL_one_mem_hSubgroup q _
  have hred : redQ q γ = Matrix.SpecialLinearGroup.toGL g := by
    rw [hγdef, map_inv]
    change (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) γ₀))⁻¹ = _
    rw [hmap, map_inv, inv_inv]
  have helt : (⟨(redQ q γ, (1 : (GaloisField q 2)ˣ)), hmem⟩ : ↥(DrinfeldCurve.hSubgroup q)) =
      ⟨(Matrix.SpecialLinearGroup.toGL g, (1 : (GaloisField q 2)ˣ)), DrinfeldCurve.toGL_one_mem_hSubgroup q g⟩ :=
    Subtype.ext (Prod.ext hred rfl)
  set σ := R.resAut (levelAutBar q M' ζ γ⁻¹) hτ with hσ
  set hg_ := DrinfeldCurve.hFunctionFieldAction q (ResidueField ↥A)
      ⟨(Matrix.SpecialLinearGroup.toGL g, (1 : (GaloisField q 2)ˣ)), DrinfeldCurve.toGL_one_mem_hSubgroup q g⟩ with hhg
  have law : ∀ y : FSS, ((e (σ y) : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) :
      DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) =
        hg_ ((e y : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) := by
    intro y
    have := hlaw γ hγ hτ hmem y
    rw [helt] at this
    exact this
  refine ⟨ζ, γ⁻¹, hγinv, hτ, ?_⟩

  apply AlgebraicCurve.Place.ext
  ext y
  rw [AlgebraicCurve.Place.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    AlgEquiv.smul_def, AlgEquiv.aut_inv]

  have hxmem : ∀ y : FSS, y ∈ x.toValuationSubring ↔
      ((e y : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) ∈
        v.toValuationSubring := by
    intro y
    have h1 := memΦ x (e y)
    rw [AlgEquiv.symm_apply_apply, ← hv] at h1
    exact h1.symm.trans (v.mem_restrict_iff (F := ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)))
  have hx'mem : ∀ y : FSS, y ∈ x'.toValuationSubring ↔
      ((e y : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) ∈
        v'.toValuationSubring := by
    intro y
    have h1 := memΦ x' (e y)
    rw [AlgEquiv.symm_apply_apply, ← hv'] at h1
    exact h1.symm.trans (v'.mem_restrict_iff (F := ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)))
  rw [hxmem, hx'mem, ← hg, AlgebraicCurve.Place.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]

  have key : ((e (σ.symm y) : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) :
      DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) =
        hg_.symm ((e y : ↥(DrinfeldCurve.quotField q (ResidueField ↥A) Cs)) : DrinfeldCurve.drinfeldFunctionField q (ResidueField ↥A)) := by
    rw [AlgEquiv.eq_symm_apply, ← law, AlgEquiv.apply_symm_apply]
  rw [key]

end S_ModularCurve_FullLevel_supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd
end P2MW
export P2MW.S_ModularCurve_FullLevel_supersingularProlongation_levelAut_transitive_ends_moves_smoothPlaces_of_eq_three_of_dvd (solution)
