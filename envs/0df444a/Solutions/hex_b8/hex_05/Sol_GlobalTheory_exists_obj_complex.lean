-- Prove2me | solution 1 for GlobalTheory.exists_obj_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:40:17.719564+00:00
-- url     : https://prove2.me/submissions/22faa560-351e-47bd-8ef0-c9b72de8e0ab

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_1d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPointOfPeriod
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LambdaBundleAdjointOfWeilPairingAdjointStatement
import Definitions.hex_ff.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianSchemeStatement
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalTorusAlgebraic
import Definitions.hex_9c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfMapLattice
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FamilyUnifOfParts
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ThetaUnifAVOfLaws
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Theorems.hex_83.hex_e4.Thm_GlobalTheory_AbLaw_CechOne_exists_triple
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_97.hex_1f.Thm_GlobalTheory_AbLaw_FromCube_weilNondeg
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_CechPic_sym_of_isSymmetric
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_c7.hex_4d.Thm_GlobalTheory_PeriodExists_exists_typeFn_period
import Theorems.hex_e5.hex_75.Thm_GlobalTheory_PeriodPoint_detCond_of_eigenbasis
import Theorems.hex_25.hex_7f.Thm_GlobalTheory_PeriodPoint_exists_halfLevel
import Theorems.hex_05.hex_56.Thm_GlobalTheory_PeriodPoint_exists_triple
import Theorems.hex_57.hex_d3.Thm_GlobalTheory_PeriodTate_exists_pairing_one
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_PrimNorm_exists_primitive_normalisation
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_SimMult_exists_sim_trivial_of_mult
import Theorems.hex_61.hex_99.Thm_GlobalTheory_T_abelianScheme_laws_unconditional
import Theorems.hex_32.hex_40.Thm_GlobalTheory_T_lambdaBundle_adjoint_of_weilPairing_adjoint
import Theorems.hex_15.hex_65.Thm_GlobalTheory_T_theorem_of_cube_polAbelianScheme
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_UnifParts_exists_inGenus
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_exists_isMonHom_of_map_lattice
import Theorems.hex_51.hex_0b.Thm_GlobalTheory_exists_lieBasis_of_holUnif
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_exists_sim_lift
import Theorems.hex_7a.hex_48.Thm_GlobalTheory_exists_tateIso_of_periods
import Theorems.hex_6d.hex_db.Thm_GlobalTheory_kTriv_of_descent
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_lieMult_of_eigenbasis
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_principalTorus_algebraic
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
import Theorems.hex_c9.hex_67.Thm_GlobalTheory_thetaUnifAV_of_laws
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open PeriodPoint
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), 1 ≤ D.p + D.q → ∀ l : Level H, ∃ (b : Base l ℂ) (o : Obj D l b (𝟙 (Sp ℂ))), b.ρ = H.rt0 ∧ b.ζ = zeta l.A ∧ SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (D.p + D.q)) o.t.G.hom ∧ ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ o.t.G, x ≠ 1 := by
  intro E _ _ _ H D hpq l
  have laws : Out.Laws := GlobalTheory.T.abelianScheme_laws_unconditional.1
  obtain ⟨g, ty, hty, hg, P, hP⟩ := PeriodExists.exists_typeFn_period H D
  obtain ⟨t, -, -, f, ν, htow, hiso, hsim, hζ, -⟩ := UnifParts.exists_inGenus D l (KA l).val.toRingHom
    fun l' N ν a b c =>
      (SimMult.exists_sim_trivial_of_mult SimAlg.sim_group exists_sim_lift E H D l' N ν a b c).imp fun _ h => h.1
  replace hζ : zeta l.A = _ := hζ
  obtain ⟨T, L, u, hA, hdim, hamp, hK, ht₁, ht₂, hker, hact, hW⟩ :=
    exists_triple laws GlobalTheory.T.theorem_of_cube_polAbelianScheme principalTorus_algebraic
      (exists_isMonHom_of_map_lattice (thetaUnifAV_of_laws laws.cube laws.mulN laws.weil laws.weilNondeg laws.globalSectionsRank)
        laws) (GlobalTheory.T.lambdaBundle_adjoint_of_weilPairing_adjoint laws) (PrimNorm.exists_primitive_normalisation laws.globalFns) (kTriv_of_descent laws)
      relAmple_finite_pow_iso D ty P hP
  let Q : Out.PolAV (Sp ℂ) :=
    { A := T.G, isAb := hA, g := g, smoothDim := hdim, L := T.PP.L, isLB := T.PP.isLB,
      rigid := ⟨T.PP.rig, T.PP.rigGen⟩, sym := CechPic.sym_of_isSymmetric T.PP T.sym, ample := hamp, ktriv := hK }
  obtain ⟨v, hv, heig⟩ := exists_lieBasis_of_holUnif T.G L g u hA.smooth ht₁ ht₂
  have hmul : ∀ (n : ℕ) a, 0 < n → u.ex ((n : ℂ)⁻¹ • P (n • a)) = 1 := fun n a hn => by
    rw [hker, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn.ne')]
    exact ⟨a, rfl⟩
  have hadd : ∀ (n : ℕ) a b, u.ex ((n : ℂ)⁻¹ • P (f n (a + b))) =
      u.ex ((n : ℂ)⁻¹ • P (f n a)) * u.ex ((n : ℂ)⁻¹ • P (f n b)) := fun n a b => by
    rw [map_add, map_add, smul_add, u.ex_add]
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨κ, hκ₁, hκ₂, hκ₃⟩ := exists_halfLevel (D := D) l (fun a => u.ex ((l.M : ℂ)⁻¹ • P (f l.M a))) (hadd l.M)
    fun b => by rw [map_nsmul, hmul _ _ hM]
  let b : Base l ℂ :=
    { unit := fun n hn => IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne')
      ρ := H.rt0
      ρ_sq := H.sqrt_neg_disc_sq
      ζ := zeta l.A
      ζ_prim := Complex.isPrimitiveRoot_exp l.A l.A_pos.ne' }
  let o : Obj D l b (𝟙 (Sp ℂ)) :=
    { t := T, proper := hA.proper, ample := hamp, ktriv := hK
      eta := κ, eta_add := hκ₁, eta_ker := hκ₂
      etaA := fun a => u.ex ((l.A : ℂ)⁻¹ • P (f l.A a))
      etaA_add := hadd l.A
      etaA_ker := fun a => by rw [map_nsmul, hmul _ _ l.A_pos]
      geom := fun k _ _ x β hx => by
        obtain rfl : x = spMap β := (Category.comp_id x).symm.trans hx
        refine ⟨?_, ?_⟩
        · exact detCond_of_eigenbasis lieMult_of_eigenbasis D T ty hty v hv
            (fun i a => heig _ _ (T.act.hom a) (hact a) i) β
        · obtain ⟨I, hI₁, hI₂⟩ := exists_tateIso_of_periods laws E H D D g ty P Q T.act u.ex f ν hpq hP u.ex_add
            u.ex_onto hker hact hW htow hiso hsim k β
          exact ⟨I, (hI₁ _).trans (congrArg β hζ.symm), fun a => (hI₂ _ a).symm,
            fun a ha => by rw [hκ₃ a ha]; exact (hI₂ _ a).symm⟩ }
  have : Nontrivial D.La := Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [D.rank]; omega)
  obtain ⟨a₀, b₀, h₀⟩ := PeriodTate.exists_pairing_one D
  refine ⟨b, o, rfl, rfl, hg ▸ hdim, u.ex ((2 : ℂ)⁻¹ • P a₀), fun h => ?_⟩
  obtain ⟨c, hc⟩ := (hker _).1 h
  have e : a₀ = 2 • c := hP.2.1 (by
    rw [map_nsmul, hc, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero])
  rw [e, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h₀
  omega
end GlobalTheory
