-- Prove2me | solution 1 for GlobalTheory.GenericKTriv.kTriv_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:30.053653+00:00
-- url     : https://prove2.me/submissions/2e73fdd8-8cf7-4d41-b4a2-c3bd7800be65

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_d2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBaseStatement
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_c2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteFlatSurjectiveMulByNAbelianSchemeStatement
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RatioTranslate
import Definitions.hex_b1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubWeilPerfectOfGenericStatement
import Definitions.hex_1c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSections
import Definitions.hex_81.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KTrivOfGeometricPointsAndTangentsStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_KrullDimLEAndIsLocalRingQuotientPow
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_GenericKTriv_eq_one_of_factor
import Theorems.hex_5b.hex_73.Thm_GlobalTheory_GenericKTriv_card_torsion
import Theorems.hex_7d.hex_96.Thm_GlobalTheory_GenericKTriv_field_torsion
import Theorems.hex_ad.hex_d5.Thm_GlobalTheory_GenericKTriv_eq_one_of_generic
import Theorems.hex_62.hex_1f.Thm_GlobalTheory_GenericKTriv_tangent_pow
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_89.hex_11.Thm_GlobalTheory_ArtinReduction_exists_isGen_translDiff_comp
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_b8.hex_3d.Thm_GlobalTheory_Moduli_cubicalStr_of_triv_theta
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_c9.hex_66.Thm_GlobalTheory_T_eq_one_of_cubWeil_trivial_of_generic
import Theorems.hex_e2.hex_0c.Thm_GlobalTheory_T_finite_flat_surjective_mul_by_n_abelianScheme
import Theorems.hex_b0.hex_3d.Thm_GlobalTheory_T_kTriv_of_geometric_points_and_tangents
import Theorems.hex_ad.hex_05.Thm_GlobalTheory_T_theorem_of_cube_projective_abelianScheme_affineBase
import Theorems.hex_c9.hex_67.Thm_GlobalTheory_UU_KerPair_cubWeil_of_gen
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_5b.hex_83.Thm_GlobalTheory_exists_isGen_translDiff_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericKTriv
namespace GlobalTheory.GenericKTriv
theorem _root_.solution : Out.Laws → ∀ (O K : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [Field K] [IsAlgClosed K] [CharZero K] [Algebra O K], Function.Injective (algebraMap O K) → (∀ q : Ideal O, q.IsPrime → q ≠ ⊥ → ∃ p : ℕ, p.Prime ∧ (p : O) ∈ q) → ∀ (A : Over (Sp O)) [GrpObj A], IsAbelianScheme A → ∀ (g : ℕ), SmoothOfRelativeDimension g A.hom → ∀ M : LB A.left, M.IsLB → Out.Rigidified A M → Out.RelAmple A M → ∀ (P : Out.PolAV (Sp K)) (φ : P.A.left ⟶ A.left), IsGrpPullback P.A A (spMap (algebraMap O K)) φ → LBIso P.L (M.pull φ) → Out.KTriv A M := by
  intro hL O K _ _ _ _ _ _ _ hi hq A _ hA g hg M hM hrig hamp P φ h e
  have := hA.comm
  obtain ⟨d, -, m, s, hs⟩ := (Unif.relAmple_iff_veryAmpleBy O A M hM).1 hamp
  have hproj : IsProjBy A.hom := ⟨_, isLB_pw hM d, m, s, hs⟩
  obtain ⟨L, rfl, ⟨c⟩⟩ := Moduli.cubicalStr_of_triv_theta hL _ A hA M hM hrig (GlobalTheory.T.theorem_of_cube_projective_abelianScheme_affineBase hL O A hA hproj M hM)
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} g
  have hgP : P.g = g := H1.dim_unique P.A.hom P.smoothDim
    (MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension g) h.1 hg)
    ((η[P.A]).left (Nonempty.some (inferInstanceAs (Nonempty (Sp K)))))
  have tors : ∀ (n : ℕ), 1 ≤ n → ∀ (T : Over (Sp O)) (x : T ⟶ A), x ^ n = 1 → Triv (Out.translDiff A L.L x) →
      x = 1 := by
    intro n hn T x hxn hx
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨f₁, f₂, f₃⟩ := GlobalTheory.T.finite_flat_surjective_mul_by_n_abelianScheme hL O A hA L.L hM hamp n hn
    refine GlobalTheory.T.eq_one_of_cubWeil_trivial_of_generic O K hi A g hg L c n hn f₁ f₂ ?_ ?_ T x hxn fun T' ρ y hy => ?_
    · rw [← hgP, ← (hL.mulN _ P n hn).2.2.2.2 K (𝟙 _) hnK]
      exact card_torsion h (𝟙 _) (Category.id_comp _).symm n
    · intro y hy hp
      exact eq_one_of_factor h hM P.isLB e P.ktriv (𝟙 _) (Category.id_comp _).symm y
        (CubNondeg.main hL _ A hA L c K _ n hnK f₁ f₂ f₃ y hy hp)
    · refine UU.KerPair.cubWeil_of_gen hL.globalFns _ A hA L c n T' _ y ?_ hy
        (ArtinReduction.exists_isGen_translDiff_comp A L.L ρ x hx)
      rw [← MonObj.comp_pow, hxn, MonObj.comp_one]
  refine GlobalTheory.T.kTriv_of_geometric_points_and_tangents hL O A hA hproj L.L hM fun k _ _ _ => ⟨fun x hx => ?_, fun x hx₀ hx => ?_⟩
  · obtain ⟨n, hn, hxn⟩ := field_torsion hL A hA hM hamp _ (Category.id_comp _).symm x hx
    exact tors n hn _ x hxn hx
  · by_cases hk : RingHom.ker (algebraMap O k) = ⊥
    · refine eq_one_of_generic hi (fun a ha => ?_) hM P h e x hx
      have ha' : algebraMap O k a ≠ 0 := fun h0 => ha (by
        have : a ∈ RingHom.ker (algebraMap O k) := h0
        rwa [hk] at this)
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      exact (congrArg IsUnit ((TrivSqZeroExt.fstHom O k k).commutes a)).mpr ha'.isUnit
    · obtain ⟨p, hp, hpq⟩ := hq _ (RingHom.ker_isPrime _) hk
      have hp0 : (p : k) = 0 := by rw [← map_natCast (algebraMap O k)]; exact hpq
      exact tors p hp.one_le _ x (tangent_pow A hp0 x hx₀) hx
end GlobalTheory.GenericKTriv
