-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.exists_cubTriv_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:43.488126+00:00
-- url     : https://prove2.me/submissions/0005be67-1650-429c-ae06-48d62d3cc0e6

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_6a.hex_d2.Thm_GlobalTheory_TrivDescentCompare_cube_vals
import Theorems.hex_93.hex_56.Thm_GlobalTheory_CubTransport_exists_pmaps
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_UU_BiTransport_toBase_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_UU_one_left_comp
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] {G' H' : Over S'}
  [GrpObj G'] [IsCommMonObj G'] [GrpObj H'] {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {E : H'.left ⟶ H.left} {P : CP G} {P' : CP G'} {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G} {i' : H' ⟶ G'}
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution [IsMonHom i'] (hP : IsCPMap P' P f F hw w) (hE : E ≫ H.hom = H'.hom ≫ f)
    (mul : ∀ (T : Over S') (x y : T ⟶ H'), toBase hE (x * y) = toBase hE x * toBase hE y)
    (hi : E ≫ i.left = i'.left ≫ F) (σ : CubTriv P.c i) :
    ∃ σ' : CubTriv P'.c i', (σ.Even → σ'.Even) ∧ ∀ (Z : Over S') (t : Z ⟶ H') (z : Z.left) (J) (J'), Good P.L.L z J →
      Good P'.L.L z J' → val σ.s (t.left ≫ E) z J =
        isoV w z J J' (t ≫ i').left * (isoV w z J J' (1 : Z ⟶ G').left)⁻¹ * val σ'.s t.left z J' := by
  have hc : ∀ k : Fin 2, ![i'.left, (1 : H' ⟶ G').left] k ≫ F = E ≫ ![i.left, (1 : H ⟶ G).left] k := fun k => by
    fin_cases k
    · exact hi.symm
    · refine (one_left_comp hP.mul H').trans ?_
      show _ = E ≫ (1 : H ⟶ G).left
      rw [one_left, ← Category.assoc, hE]
  obtain ⟨a, ha, Ha⟩ := CubTransport.exists_pmaps ((isGen_iff w).1 hP.gen) P.L.isLB P'.L.isLB E hc σ.s σ.gen
  have v : ∀ (Z : Over S') (t : Z ⟶ H') (z : Z.left) (J) (J'), Good P.L.L z J →
      Good P'.L.L z J' → val σ.s (t.left ≫ E) z J =
        isoV w z J J' (t ≫ i').left * (isoV w z J J' (1 : Z ⟶ G').left)⁻¹ * val a t.left z J' :=
    fun Z t z J J' hJ hJ' => by
    refine (CubTransport.val_pmaps hc Ha t.left hJ hJ').trans (congrArg (· * _) ?_)
    rw [Fin.prod_univ_two]
    show isoV w z J J' (t ≫ i').left ^ (1 : ℤ) * isoV w z J J' (t ≫ (1 : H' ⟶ G')).left ^ (-1 : ℤ) = _
    rw [MonObj.comp_one, zpow_one, zpow_neg, zpow_one]
  refine ⟨⟨a, ha, fun T x y u z J' hJ' => ?_⟩, fun hσ T x z J' hJ' => ?_, v⟩
  all_goals
    obtain ⟨J, hJ⟩ := exists_good_pt P.L.isLB z
    obtain ⟨W, C, hW, hC, c₁, c⟩ := cube_vals hP hJ hJ'
    have v' := fun t => v T t z J J' hJ hJ'
    simp only [← hW] at v'
  · have l : val σ.s ((x * y * u).left ≫ E) z J * val σ.s (x.left ≫ E) z J * val σ.s (y.left ≫ E) z J *
        val σ.s (u.left ≫ E) z J = C (x ≫ i') (y ≫ i') (u ≫ i') * val σ.s ((x * y).left ≫ E) z J *
        val σ.s ((x * u).left ≫ E) z J * val σ.s ((y * u).left ≫ E) z J := by
      have l := σ.cub (Over.mk (T.hom ≫ f)) (toBase hE x) (toBase hE y) (toBase hE u) z J hJ
      simp only [← mul, BiTransport.toBase_comp (hw := hw) hE hi] at l
      rw [hC]; exact l
    simp only [v', MonObj.mul_comp] at l
    apply Additive.ofMul.injective
    have c'' := congrArg Additive.ofMul (c (x ≫ i') (y ≫ i') (u ≫ i'))
    have l'' := congrArg Additive.ofMul l
    simp only [ofMul_mul, ofMul_inv] at c'' l'' ⊢
    linear_combination (norm := abel) l'' + c''
  · have l := hσ (Over.mk (T.hom ≫ f)) (toBase hE x) z J hJ
    have e : (toBase hE x)⁻¹ = toBase hE x⁻¹ := (map_inv (toBaseHom mul T) x).symm
    rw [e, BiTransport.toBase_comp (hw := hw) hE hi] at l
    change val σ.s ((x⁻¹).left ≫ E) z J = val P.sym ((x ≫ i').left ≫ F) z J * val σ.s (x.left ≫ E) z J at l
    simp only [v', GrpObj.inv_comp] at l
    show val a _ z J' = _ * val a _ z J'
    apply Additive.ofMul.injective
    have c'' := congrArg Additive.ofMul (c₁ (x ≫ i'))
    have l'' := congrArg Additive.ofMul l
    simp only [ofMul_mul, ofMul_inv] at c'' l'' ⊢
    linear_combination (norm := abel) l'' + c''
end GlobalTheory.TrivDescentCompare
