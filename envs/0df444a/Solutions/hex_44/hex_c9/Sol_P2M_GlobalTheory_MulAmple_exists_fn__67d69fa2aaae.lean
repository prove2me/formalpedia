-- Prove2me | solution 1 for P2M_GlobalTheory_MulAmple_exists_fn__67d69fa2aaae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:26.925823+00:00
-- url     : https://prove2.me/submissions/f9858c07-91fe-4f3b-bec5-aafbb9bf8145

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_29.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatOfIsFiniteOfFinitePresentationOfFlatGeometri
import Definitions.hex_31.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBase
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteFlatSurjectiveMulByNAbelianScheme
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulAmple_gs_sec_trans
import Theorems.hex_de.hex_57.Thm_GlobalTheory_MulAmple_isUnit_gs_sec
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_MulAmple_units_mul_pow_mul_inv_cancel
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_MulFinite_gs_pow
import Theorems.hex_d4.hex_e2.Thm_GlobalTheory_MulFinite_isUnit_gs
import Theorems.hex_86.hex_a7.Thm_GlobalTheory_SecPullIso_gs_sec_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.MulAmple
open GlobalTheory.MulPull GlobalTheory.MulFinite TopologicalSpace
namespace GlobalTheory.MulAmple
theorem _root_.solution {X Z : Scheme.{0}} {H : LB X} (hH : H.IsLB) (p q : Z ⟶ X) (a b : ℕ) (ha : a ≠ 0)
    (hb : b ≠ 0) (h : HasGen H (K := Fin 2) ![p, q] ![(a : ℤ), (b : ℤ)]) (s s' : LB.Sec H) :
    ∃ c : Γ(Z, ⊤), Z.basicOpen c = p ⁻¹ᵁ Out.nonzeroLocus s ⊓ q ⁻¹ᵁ Out.nonzeroLocus s' := by
  obtain ⟨α, hα⟩ := h
  let V : (Fin 2 → H.ι) → Z.Opens := fun j => LB.wchart H (K := Fin 2) ![p, q] j
  have l₁ : ∀ j, V j ≤ p ⁻¹ᵁ H.U (j 0) := fun j z hz => Set.mem_iInter.1 hz 0
  have l₂ : ∀ j, V j ≤ q ⁻¹ᵁ H.U (j 1) := fun j z hz => Set.mem_iInter.1 hz 1
  obtain ⟨u, hu⟩ : ∃ u : ∀ j, Γ(Z, V j), ∀ j z, z ∈ V j → gs (𝟙 Z) z (V j) (u j) =
      gs p z (H.U (j 0)) (s.f (j 0)) ^ a * gs q z (H.U (j 1)) (s'.f (j 1)) ^ b *
        ((gm (𝟙 Z) z (V j) (α.s j))⁻¹).val := by
    refine ⟨fun j => (p.appLE _ _ (l₁ j)).hom (s.f (j 0)) ^ a *
      (q.appLE _ _ (l₂ j)).hom (s'.f (j 1)) ^ b * (show Γ(Z, V j) from ((α.s j)⁻¹).val), fun j z hz => ?_⟩
    refine (gs_mul (𝟙 Z) z (V j) hz _ _).trans (congrArg₂ (· * ·)
      ((gs_mul (𝟙 Z) z (V j) hz _ _).trans (congrArg₂ (· * ·) ((gs_pow (𝟙 Z) z (V j) hz _ _).trans ?_)
      ((gs_pow (𝟙 Z) z (V j) hz _ _).trans ?_))) ?_)
    · exact congrArg (· ^ a) (gs_appLE p z _ _ _ hz _)
    · exact congrArg (· ^ b) (gs_appLE q z _ _ _ hz _)
    · exact (gs_unit (𝟙 Z) z _ hz _).trans (congrArg Units.val (map_inv _ _))
  have hex : ∀ z : Z, ∃ j, z ∈ V j := fun z => by
    obtain ⟨k, hk⟩ := exists_chart hH (p z)
    obtain ⟨l, hl⟩ := exists_chart hH (q z)
    refine ⟨![k, l], Set.mem_iInter.2 fun i => ?_⟩
    fin_cases i
    · exact hk
    · exact hl
  have hcov : (⊤ : Z.Opens) ≤ iSup V := fun z _ => Opens.mem_iSup.2 (hex z)
  obtain ⟨c, hc, -⟩ := Z.sheaf.existsUnique_gluing' V ⊤ (fun j => homOfLE le_top) hcov u
    (fun j j' => fn_ext (V := V j ⊓ V j') fun z hz => by
      refine (gs_res (𝟙 Z) z inf_le_left hz _).trans
        (Eq.trans ?_ (gs_res (𝟙 Z) z inf_le_right hz _).symm)
      have e := gen_trans hα (𝟙 Z) z (j := j) (j' := j') hz.1 hz.2
      have t : trF (L := H) (K := Fin 2) ![p, q] ![(a : ℤ), (b : ℤ)] (𝟙 Z) z j j' =
          gm p z (H.U (j 0) ⊓ H.U (j' 0)) (H.g (j 0) (j' 0)) ^ a *
            gm q z (H.U (j 1) ⊓ H.U (j' 1)) (H.g (j 1) (j' 1)) ^ b := by
        rw [trF, Fin.prod_univ_two, ← zpow_natCast, ← zpow_natCast]
        rfl
      rw [t] at e
      rw [hu j z hz.1, hu j' z hz.2, gs_sec_trans s p z (l₁ j hz.1) (l₁ j' hz.2),
        gs_sec_trans s' q z (l₂ j hz.1) (l₂ j' hz.2)]
      exact (congrArg (fun w : (Z.presheaf.stalk z)ˣ => _ * (w⁻¹).val) e).trans
        (units_mul_pow_mul_inv_cancel _ _ _ _ _ a b))
  refine ⟨c, ?_⟩
  ext z
  obtain ⟨j, hj⟩ := hex z
  have k₁ : gs (𝟙 Z) z ⊤ c = gs (𝟙 Z) z (V j) (u j) :=
    (gs_res (𝟙 Z) z le_top hj c).symm.trans (congrArg (gs (𝟙 Z) z (V j)) (hc j))
  refine (isUnit_gs (𝟙 Z) z ⊤ trivial c).symm.trans ?_
  rw [k₁, hu j z hj, Units.isUnit_mul_units, IsUnit.mul_iff, isUnit_pow_iff ha, isUnit_pow_iff hb,
    isUnit_gs_sec s p z (l₁ j hj), isUnit_gs_sec s' q z (l₂ j hj)]
  rfl
end GlobalTheory.MulAmple
