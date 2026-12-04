-- Prove2me | solution 1 for GlobalTheory.KeyKa.GenericZeros.exists_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:59.220133+00:00
-- url     : https://prove2.me/submissions/334e2458-68dd-4977-95fb-4c954309838d

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfGenericLinearFormsVanish
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FiniteOfIsClosedSingleton
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Theorems.hex_5f.hex_39.Thm_GlobalTheory_KeyKa_GenericZeros_exists_field_of_definition
import Theorems.hex_6e.hex_34.Thm_GlobalTheory_KeyKa_GenericZeros_exists_translate
import Theorems.hex_fc.hex_20.Thm_GlobalTheory_KeyKa_GenericZeros_sum_valT_via
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_e1.Thm_GlobalTheory_KeyKa_EtBaseChange_fst_surjective
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_KeyKa_EtBaseChange_fst_valT_translate
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_KeyKa_EtBaseChange_le_inf_pull
import Theorems.hex_fb.hex_53.Thm_GlobalTheory_KeyKa_EtBaseChange_snd_pow_mul
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_KeyKa_EtBaseChange_translate_le
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_spMap
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_isIntegral_left_of_isAbelianScheme_field
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.GenericZeros
open EtBaseChange
namespace GlobalTheory.KeyKa.GenericZeros
theorem _root_.solution {k K : Type} [Field k] [Field K] [Algebra k K] {x : KeyIn k} {x' : KeyIn K}
    {φ : x'.P.A.left ⟶ x.P.A.left} {w : LB.Iso x'.P.L (x.P.L.pull φ)} (H : KeyVia x' x (algebraMap k K) φ w)
    {n N : ℕ} {b : Fin N → RR x n} {b' : Fin N → RR x' n} (hb : ∀ j, SecVia x' x φ w (b' j) (b j))
    (z : Pt x') (c' : x'.P.L.ι) (h' : ⊤ ≤ z.left ⁻¹ᵁ x'.P.L.U c') :
    ∃ (F : IntermediateField k K) (e : Fin N → K) (D : Fin x'.P.g → Fin N → K) (u : K), u ≠ 0 ∧
      Algebra.trdeg k F ≤ x'.P.g ∧ (∀ j, e j ∈ F) ∧ (∀ a j, D a j ∈ F) ∧
      ∀ (t : RR x' n) (m : Fin N → K), Coords x' b' m t.f →
        ∑ j, m j * e j = u * valT (T := K) z.left (x'.P.L.U c') (t.f c') ∧
        (valT (T := K) z.left (x'.P.L.U c') (t.f c') = 0 → ∀ a, ∑ j, m j * D a j = u * TrivSqZeroExt.snd
          (valT (T := DualNumber K) ((toUnit (epsR K) ≫ z) * x'.v a).left (x'.P.L.U c') (t.f c'))) := by
  obtain ⟨-, hg, E, hp, -, -, -, hE₁, hE₂, hv⟩ := H
  have : IsIntegral x.P.A.left := isIntegral_left_of_isAbelianScheme_field x.P.A x.P.isAb
  let z₀ : Sp K ⟶ x'.P.A.left := z.left
  have hz : z₀ ≫ x'.P.A.hom = 𝟙 (Sp K) := Over.w z
  have hz' : z₀ ≫ x'.P.A.hom = spMap (RingHom.id K) := hz.trans (Spec.map_id _).symm
  obtain ⟨F, hF, q, hq, hzq⟩ := exists_field_of_definition x.P.A.hom x.P.g x.P.smoothDim (z₀ ≫ φ) (by
    rw [Category.assoc, hp.1.w, ← Category.assoc, hz, Category.id_comp])
  obtain ⟨c, hc⟩ := exists_chart x.P.isLB (q (IsLocalRing.closedPoint F))
  have hqc : ⊤ ≤ q ⁻¹ᵁ x.P.L.U c := fun p _ => by
    obtain rfl : p = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    exact hc
  have hφ : ⊤ ≤ (z₀ ≫ φ) ⁻¹ᵁ x.P.L.U c := fun p _ => by
    rw [← hzq]
    exact hqc (show spMap (algebraMap F K) p ∈ ⊤ from trivial)
  have hW := le_inf_pull (T := K) z₀ c c' hφ h'
  let p : Fin x'.P.g → (Sp (DualNumber K) ⟶ x'.P.A.left) := fun a => ((toUnit (epsR K) ≫ z) * x'.v a).left
  have hpw : ∀ a, p a ≫ x'.P.A.hom = spMap (algebraMap K (DualNumber K)) := fun a =>
    Over.w ((toUnit (epsR K) ≫ z) * x'.v a)
  have l₂ : ∀ a, ⊤ ≤ p a ⁻¹ᵁ x'.P.L.U c' := fun a => translate_le z (x'.v a) (x'.basis.1 _) h'
  have l₃ : ∀ a, ⊤ ≤ (p a ≫ φ) ⁻¹ᵁ x.P.L.U c := fun a =>
    translate_le z (x'.v a) (x'.basis.1 _) (U := φ ⁻¹ᵁ x.P.L.U c) hφ
  let u := valT (T := K) z₀ ((x.P.L.pull φ).U (fun _ => c) ⊓ x'.P.L.U c') (w.s (fun _ => c, c')).val
  have hu : IsUnit u := by
    have := (w.s (fun _ => c, c')).isUnit.map (valH (T := K) z₀ _ hW)
    exact (congrArg IsUnit (valT_eq (T := K) z₀ _ hW _)).mpr this
  refine ⟨F, fun j => valT (z₀ ≫ φ) (x.P.L.U c) ((b j).f c),
    fun a j => (valT (p a ≫ φ) (x.P.L.U c) ((b j).f c)).snd, u ^ n, pow_ne_zero _ hu.ne_zero, hg ▸ hF,
    fun j => ?_, fun a j => ?_, fun t m ht => ⟨?_, fun h0 a => ?_⟩⟩
  · show valT (z₀ ≫ φ) _ _ ∈ F
    rw [← hzq]
    exact (congrArg (· ∈ F) (valT_spMap _ q hqc _)).mpr (Subtype.property _)
  · have hp' : IsGrpPullback x'.P.A x.P.A (spMap ((algebraMap F K).comp (algebraMap k F))) φ := by
      rw [← IsScalarTower.algebraMap_eq]; exact hp
    obtain ⟨r, hr⟩ := exists_translate (algebraMap k F) (algebraMap F K) hp' E hE₁ hE₂ z q hq hzq _ _ (hv a)
    have hr' : p a ≫ φ = spMap (Chart.dualMapR (algebraMap F K)) ≫ r := hr
    have hrc : ⊤ ≤ r ⁻¹ᵁ x.P.L.U c := fun y _ => by
      have h₁ := l₃ a (show IsLocalRing.closedPoint (DualNumber K) ∈ ⊤ from trivial)
      rw [hr'] at h₁
      have hsub : ∀ y y' : Sp (DualNumber F), y = y' := fun y y' => by
        obtain ⟨y, rfl⟩ := fst_surjective F y
        obtain ⟨y', rfl⟩ := fst_surjective F y'
        rw [Subsingleton.elim y y']
      rw [hsub y (spMap (Chart.dualMapR (algebraMap F K)) (IsLocalRing.closedPoint (DualNumber K)))]
      exact h₁
    show (valT (p a ≫ φ) _ _).snd ∈ F
    rw [hr']
    refine (congrArg (fun y : DualNumber K => y.snd ∈ F) (valT_spMap _ r hrc _)).mpr ?_
    simp [Chart.dualMapR]
  · exact sum_valT_via hb z₀ (RingHom.id K) hz' c c' hφ h' t m ht
  · have e := congrArg TrivSqZeroExt.snd (sum_valT_via hb (p a) _ (hpw a) c c' (l₃ a) (l₂ a) t m ht)
    rw [snd_pow_mul _ _ _ ((fst_valT_translate z (x'.v a) (x'.basis.1 _) h' _).trans h0)] at e
    refine Eq.trans ?_ (e.trans (congrArg (· ^ n * _) (fst_valT_translate z (x'.v a) (x'.basis.1 _) hW _)))
    rw [TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [TrivSqZeroExt.algebraMap_eq_inl]
end GlobalTheory.KeyKa.GenericZeros
