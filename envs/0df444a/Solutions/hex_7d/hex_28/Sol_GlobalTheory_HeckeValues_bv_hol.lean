-- Prove2me | solution 1 for GlobalTheory.HeckeValues.bv_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:46.93066+00:00
-- url     : https://prove2.me/submissions/ae151715-8400-4c74-9354-7b4509c286d2

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
import Definitions.hex_be.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeThetaTraceValuesAtComplexPoints
import Theorems.hex_36.hex_19.Thm_GlobalTheory_HeckeValues_mem_twoPullbackChart_iff
import Theorems.hex_26.hex_f4.Thm_GlobalTheory_HeckeValues_rpt_snd
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_HeckeValues_rpt_mulT
import Theorems.hex_52.hex_6a.Thm_GlobalTheory_HeckeValues_kc_mem
import Theorems.hex_86.hex_49.Thm_GlobalTheory_HeckeValues_fiberComplexPoint_mem_thetaTraceChart_of_mem
import Theorems.hex_16.hex_21.Thm_GlobalTheory_HeckeValues_fiberComplexPoint_mem_thetaTraceIsoChart_of_comp
import Theorems.hex_bd.hex_f9.Thm_GlobalTheory_HeckeValues_W_eq
import Theorems.hex_a8.hex_16.Thm_GlobalTheory_HeckeValues_ev_inv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_MoveValues_mem_iff
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open GlobalTheory.HkFam (admitted)
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.MoveValues
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeValues
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x x' : Sp ℂ ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {p : ℕ}
  {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))} {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
namespace GlobalTheory.HeckeValues
theorem _root_.solution (hβ : β.IsGen) (hβ₀ : β₀.IsGen) (ψp : (Over.mk x ⟶ A) → (Over.mk x' ⟶ A))
    (hΨ : ∀ a, rpt a ≫ Ψ = rpt (ψp a)) {g : ℕ} (e : (Fin g → ℂ) → (Over.mk x ⟶ A))
    (he : IsHolTo Set.univ (fun w => rpt (e w))) (i j : L.L.ι) :
    DifferentiableOn ℂ (fun w => bv L β β₀ i j (e w))
      {w | ⊤ ≤ pl (ψp (e w)) ⁻¹ᵁ L.L.U i ∧ ⊤ ≤ pl (e w ^ p) ⁻¹ᵁ L.L.U j} := by
  intro w₀ hw₀
  obtain ⟨o₀, d₀⟩ := he (LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![kc L (e w₀), j])
    (β₀.s ![kc L (e w₀), j]).val
  obtain ⟨o₁, d₁⟩ := he (LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i]) (β.s ![kc L (e w₀), i]).val
  have hN := o₀.inter o₁
  have key : ∀ w ∈ {b ∈ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ rpt (e b) ⁻¹ᵁ
        LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![kc L (e w₀), j]} ∩
      {b ∈ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ rpt (e b) ⁻¹ᵁ LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i]},
      bv L β β₀ i j (e w) =
        valAt' (rpt (e w)) (LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![kc L (e w₀), j])
            (β₀.s ![kc L (e w₀), j]).val *
          (valAt' (rpt (e w)) (LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i]) (β.s ![kc L (e w₀), i]).val)⁻¹ := by
    rintro w ⟨⟨-, h0⟩, ⟨-, h1⟩⟩
    have m0 : rpt (e w) cpt ∈ LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![kc L (e w₀), j] :=
      (mem_iff _ _).2 h0
    have m1 : rpt (e w) cpt ∈ LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i] := (mem_iff _ _).2 h1
    obtain ⟨a0, a1⟩ := (mem_twoPullbackChart_iff _ _ _ _).1 m0
    obtain ⟨-, b1⟩ := (mem_twoPullbackChart_iff _ _ _ _).1 m1
    have hk : pl (e w) cpt ∈ L.L.U (kc L (e w₀)) := by
      rwa [show rpt (e w) ≫ isoφ A (mulT A (Over.mk x) p).left 0 = pl (e w) from rpt_snd _] at a0
    have hj : pl (e w ^ p) cpt ∈ L.L.U j := by
      rwa [show rpt (e w) ≫ isoφ A (mulT A (Over.mk x) p).left 1 = pl (e w ^ p) by
        show rpt (e w) ≫ (mulT A (Over.mk x) p).left ≫ (snd (Over.mk x) A).left = _
        rw [← Category.assoc, rpt_mulT, rpt_snd]] at a1
    have hi : pl (ψp (e w)) cpt ∈ L.L.U i := by
      rwa [show rpt (e w) ≫ isoφ A Ψ 1 = pl (ψp (e w)) by
        show rpt (e w) ≫ Ψ ≫ (snd (Over.mk x') A).left = _
        rw [← Category.assoc, hΨ, rpt_snd]] at b1
    rw [bv, ← W_eq hβ hβ₀ (e w) (ψp (e w)) (hΨ _) hk hj hi, W, Units.val_mul, map_mul,
      ev_gm _ _ m0 (β₀.s ![kc L (e w₀), j]), ev_inv, ev_gm _ _ m1 (β.s ![kc L (e w₀), i])]
  have hf := (d₀.mono Set.inter_subset_left).mul ((d₁.mono Set.inter_subset_right).inv fun w hw => by
    have m1 : rpt (e w) cpt ∈ LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i] := (mem_iff _ _).2 hw.2.2
    show valAt' (rpt (e w)) _ _ ≠ 0
    rw [← ev_gm _ _ m1 (β.s ![kc L (e w₀), i])]
    exact ((Units.isUnit _).map ev).ne_zero)
  have hw : w₀ ∈ {b ∈ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ rpt (e b) ⁻¹ᵁ
        LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![kc L (e w₀), j]} ∩
      {b ∈ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ rpt (e b) ⁻¹ᵁ LB.wchart L.L (isoφ A Ψ) ![kc L (e w₀), i]} :=
    ⟨⟨trivial, (mem_iff _ _).1 (fiberComplexPoint_mem_thetaTraceChart_of_mem (e w₀) (kc_mem L _) ((mem_iff _ _).2 hw₀.2))⟩,
      ⟨trivial, (mem_iff _ _).1 (fiberComplexPoint_mem_thetaTraceIsoChart_of_comp (e w₀) (ψp (e w₀)) (hΨ _) (kc_mem L _) ((mem_iff _ _).2 hw₀.1))⟩⟩
  exact ((hf.differentiableAt (hN.mem_nhds hw)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hN.mem_nhds hw) key)).differentiableWithinAt
end GlobalTheory.HeckeValues
