-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.QuotLoc.Pair.cubWeil_eq_exp_riemann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:36.535237+00:00
-- url     : https://prove2.me/submissions/f5dcbefb-6aca-447f-b26e-9b4646e30832

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalBundlePairingCompatiblePullback
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegAtOfSabMap
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_69.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CubicalWeilPairingIsoInvariantStatement
import Definitions.hex_48.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixMiddle
import Theorems.hex_9f.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_Pair_cubWeil_fibre
import Theorems.hex_3b.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_Pair_cubWeil_quot
import Theorems.hex_90.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_Pair_ex_nsmul
import Theorems.hex_07.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_Pair_weil_value
import Theorems.hex_e1.hex_5d.Thm_GlobalTheory_AlphaPair_exists_ptEquiv
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc GlobalTheory.CompanionTheory.Ar.QuotLoc.Pair
open GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.UU
namespace GlobalTheory.CompanionTheory.Ar.QuotLoc.Pair
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] (t : SAB H (Sp R)) (g n : ℕ) (M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e : Flat.FamExp t.G M B ψ) (b : Fin n → ℂ) (P : AbPart t (spMap (ψ b))) (A : Over (Sp ℂ)) (_ : GrpObj A) (φ : A.left ⟶ P.tB.G.left) (g' : ℕ) (u : HolUnif A (P.tB.PP.L.pull φ) g') (Hm : Matrix (Fin g') (Fin g') ℂ) (χ : u.Λ → ℂ) (ℓ : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), b ∈ B → IsGrpPullback A P.tB.G (𝟙 _) φ → u.IsAH Hm χ → IsPrincipal P.tB → GlobalTheory.CompanionTheory.Ar.QuotLoc.IsAbLift e b P φ u ℓ → ∀ (N : ℕ) (ζ : ℂˣ) (y y' : Fin g → ℂ), 0 < N → y ∈ e.per b → y' ∈ e.per b → CubWeil t.cub N (e.ex b ((N : ℂ)⁻¹ • y)) (e.ex b ((N : ℂ)⁻¹ • y')) (unitOn ζ) → (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (((ℓ y ⬝ᵥ Hm *ᵥ star (ℓ y')).im : ℝ) : ℂ) / N) := by
  intro E _ _ _ H R _ t g n M B ψ e b P A _ φ g' u Hm χ ℓ hb hpb hAH hP hLift N ζ y y' hN hy hy' hW
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨ρ, hρ⟩ := GlobalTheory.AlphaPair.exists_ptEquiv P.m.cart (𝟙 (Sp ℂ)) (spMap (ψ b)) (Category.id_comp _).symm
  obtain ⟨ρ', hρ'⟩ := GlobalTheory.AlphaPair.exists_ptEquiv hpb (𝟙 (Sp ℂ)) (𝟙 (Sp ℂ)) (Category.id_comp _).symm
  letI := P.τ.grpB
  have := P.τ.q_hom
  have := P.e_hom
  have tors : ∀ w : Fin g → ℂ, w ∈ e.per b → e.ex b ((N : ℂ)⁻¹ • w) ^ N = 1 := fun w hw => by
    rw [← ex_nsmul e hb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hN0, one_smul]
    exact hw
  let s : 𝟙_ (Over (Sp ℂ)) ⟶ P.tK.G := ρ.symm (e.ex b ((N : ℂ)⁻¹ • y))
  let s' : 𝟙_ (Over (Sp ℂ)) ⟶ P.tK.G := ρ.symm (e.ex b ((N : ℂ)⁻¹ • y'))
  have hs : s.left ≫ P.m.φ = (e.ex b ((N : ℂ)⁻¹ • y)).left :=
    (hρ s).symm.trans (congrArg (fun q => q.left) (ρ.apply_symm_apply _))
  have hs' : s'.left ≫ P.m.φ = (e.ex b ((N : ℂ)⁻¹ • y')).left :=
    (hρ s').symm.trans (congrArg (fun q => q.left) (ρ.apply_symm_apply _))
  have ts : s ^ N = 1 := ρ.injective (by
    show ρ (ρ.symm _ ^ N) = ρ 1
    rw [map_pow, ρ.apply_symm_apply, tors y hy, map_one])
  have ts' : s' ^ N = 1 := ρ.injective (by
    show ρ (ρ.symm _ ^ N) = ρ 1
    rw [map_pow, ρ.apply_symm_apply, tors y' hy', map_one])
  have W₁ : CubWeil P.tK.cub N s s' (unitOn ζ) :=
    cubWeil_fibre P.m (𝟙 (Sp ℂ)) (spMap (ψ b)) (Category.id_comp _).symm hs.symm hs'.symm ts ts' hW
  have W₂ := cubWeil_quot P.tK.semi P.τ (P.τ.q ≫ P.e.hom) P.tK.PP P.tK.cub P.tB.PP P.tB.cub P.pp N s s' _ W₁
  have lat : ∀ w : Fin g → ℂ, w ∈ e.per b → ℓ w ∈ u.Λ := fun w hw => by
    have h1 : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ P.tK.G).left ≫ P.m.φ = (e.ex b w).left := by
      have := hρ (1 : 𝟙_ (Over (Sp ℂ)) ⟶ P.tK.G)
      rw [map_one] at this
      rw [← this]
      exact congrArg (fun q => q.left) (Eq.symm hw)
    have h2 := hLift w 1 h1
    refine (u.ker _).1 (ρ'.injective ?_)
    apply Over.OverMorphism.ext
    rw [map_one, hρ', h2, MonObj.one_comp]
  have hl : ∀ w : Fin g → ℂ, ℓ ((N : ℂ)⁻¹ • w) = (N : ℂ)⁻¹ • ℓ w := fun w => map_smul _ _ _
  exact weil_value P.tB A φ g' u Hm χ hpb hAH hP N ζ (ℓ y) (ℓ y') hN (lat y hy) (lat y' hy') _ _
    ((hl y) ▸ (hLift _ s hs).symm) ((hl y') ▸ (hLift _ s' hs').symm) W₂
end GlobalTheory.CompanionTheory.Ar.QuotLoc.Pair
