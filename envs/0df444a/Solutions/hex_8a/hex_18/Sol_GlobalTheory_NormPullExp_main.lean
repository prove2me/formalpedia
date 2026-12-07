-- Prove2me | solution 1 for GlobalTheory.NormPullExp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:26.900291+00:00
-- url     : https://prove2.me/submissions/34134bea-f8d0-4aac-8797-3e67d46df4ec

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Theorems.hex_28.hex_be.Thm_GlobalTheory_NormPullExp_exists_norm
import Theorems.hex_8e.hex_33.Thm_GlobalTheory_NormPullExp_pgen_cast
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_NormPullExp_pmaps_cast
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_NormPullExp_twist_val
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_NormPullExp_final_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_7b.hex_97.Thm_GlobalTheory_ExpUniq_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_bd.hex_cd.Thm_GlobalTheory_GenericCross_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_MixedCross_main
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_6f.hex_8b.Thm_GlobalTheory_PullBaseChange_main
import Theorems.hex_8f.hex_f0.Thm_GlobalTheory_PullComb_main
import Theorems.hex_a2.hex_f9.Thm_GlobalTheory_PullExpField_main
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_cf.hex_26.Thm_GlobalTheory_PullExpLoc_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_PullLin_exists_pull_linearMap
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.NormPullExp
namespace GlobalTheory.NormPullExp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (α : 𝓞 E) (N k q : ℕ) (e : k * N = q), α * star α = (N : 𝓞 E) → 0 < N → (k = 1 ∨ 4 ≤ k) → ∀ (σ : P.U.toUnifPre.SecGF F k) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo xF))) (θ : Fam P.D.toPre F k) (σ₁ : P.U.toUnifPre.SecGF F q) (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (θα : Fam P.D.toPre F (k * N)), SecTieF I P F xF k σ s → P.U.toUnifPre.ExpandsG F k σ θ → IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) (q : ℤ) (k : ℤ) s s₁ → SecTieF I P F xF q σ₁ s₁ → PullAl P.D F P.oD α k N θ θα → P.U.toUnifPre.ExpandsG F q σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) e θα) := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ xF hx α N k q e hN hN0 hk σ s θ σ₁ s₁ θα ht hθ hn ht₁ hP
  letI := H.starRing
  letI := io.toAlgebra
  subst e
  obtain ⟨α₀, β, hα₀, hc, hβ, htw⟩ := hn
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have c₁ := I.m1.cart.1
  have c₂ := I.m2.cart.1
  obtain ⟨ψ, ψ₁, ψ₂⟩ : ∃ ψ : pullback I.G.G.hom (jK T.V) ⟶ I.t'.G.left, ψ ≫ I.m2.φ = gK ∧
      ψ ≫ I.t'.G.hom = pullback.snd I.G.G.hom (jK T.V) :=
    ⟨c₂.lift _ _ pullback.condition, c₂.lift_fst _ _ _, c₂.lift_snd _ _ _⟩
  have h0 : eSec I.t'.G ≫ (I.t'.act.act α).left = eSec I.t'.G := by
    unfold eSec
    rw [← Over.comp_left, (I.t'.act.hom α).one_hom]
  have g₁ : endK (I.G.act.act α) ≫ gK = gK ≫ (I.G.act.act α).left := pullback.lift_fst _ _ _
  have hg₁ : (ψ ≫ (I.t'.act.act α).left) ≫ I.m2.φ = endK (I.G.act.act α) ≫ gK := by
    rw [g₁, ← ψ₁, Category.assoc, Category.assoc]
    exact congrArg (ψ ≫ ·) (I.m2.act α)
  have ho : unitK ≫ ψ = eSec I.t'.G := by
    refine c₂.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₁).trans ((pullback.lift_fst _ _ _).trans ?_))
      rw [I.m2.cm.e_comm, I.m2.base]
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₂).trans ((pullback.lift_snd _ _ _).trans ?_))
      exact (Over.w η[I.t'.G]).symm
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_norm Xo.univ.t.PP P.U.LG I.t'.PP ((isGen_iff _).1 I.rig1.1)
    (pgen_cast P.bundle ((isGen_iff _).1 I.rig2.1)) I.m1.cm.e_comm I.m2.cm.e_comm
    ((maps_iff I.w1 _ _ _ _ _ _ _ (rigPull_le _ _ I.m1.cm.e_comm _) (fun _ => rfl)).1 I.rig1.2)
    (pmaps_cast P.bundle ((maps_iff I.w2 _ _ _ _ _ _ _ (rigPull_le _ _ I.m2.cm.e_comm _) (fun _ => rfl)).1 I.rig2.2))
    (I.t'.act.act α).left (Xo.univ.t.act.act α).left (I.m1.act α) h0 ψ gK (endK (I.G.act.act α) ≫ gK) ψ₁ hg₁
    unitK ho ((k * N : ℕ) : ℤ) (k : ℤ) α₀ hα₀ hc
  obtain ⟨s'', hs₁, hs₂⟩ := GlobalTheory.PullExpField.main hL T.V E H I.G P α N hN hN0 k hk u hu
    (corr_of_val P.U.LG.isLB fun z J hJ => by
      rw [val_pull hJ, val_pull hJ, hu₀ _ _ z J hJ, I.m2.base]
      refine Eq.trans ?_ (map_pow _ _ _).symm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
      rw [← zpow_natCast, show ((k * n.succ : ℕ) : ℤ) - k = ((k * (n.succ - 1) : ℕ) : ℤ) by
        rw [Nat.succ_sub_one]; push_cast; ring]
      rfl) F σ θ hθ σ₁ (fun z J₂ hJ₂ => by
      choose J₁ hJ₁ using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart Xo.univ.t.PP.isLB (χ z)
      choose J' hJ' using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart I.t'.PP.isLB (χ z)
      have u₁ := hu₁ _ (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left z J₁ J₂ J' hJ₁ hJ₂ hJ'
      have r₂ : ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.m2.φ =
          UnifPre.gFK (G := I.G.G) F := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₁)
      have r₃ : (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ spMap (algebraMap T.Fr F) =
          ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.t'.G.hom :=
        ((Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
          (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₂)).symm
      have b₁ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left =
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
        rw [← Over.comp_left, whiskerLeft_fst]
      have b₂ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫ UnifPre.gFK (G := I.G.G) F =
          (((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ (I.t'.act.act α).left) ≫
            I.m2.φ := by
        rw [UnifPre.gFK, ← Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Category.assoc,
          Category.assoc _ ψ, Category.assoc _ _ I.m2.φ]
        exact congrArg (_ ≫ ·) hg₁.symm
      generalize (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ = r at u₁ r₂ r₃ b₂
      obtain ⟨zU, z₁, z₂⟩ : ∃ zU : (UnifPre.GF (G := I.G.G) F).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
          zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left =
            (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ∧
          zU ≫ (snd (ptO Xo xF) Xo.univ.t.G).left = r ≫ I.m1.φ :=
        ⟨pullback.lift (f := xF) (g := Xo.univ.t.G.hom) _ _ (by
          rw [hx, ← Category.assoc, r₃, Category.assoc, Category.assoc, c₁.w]), pullback.lift_fst _ _ _,
          pullback.lift_snd _ _ _⟩
      have z₃ : zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom := by
        rw [← Category.assoc, z₁, r₃]
      have d₁ : (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left ≫
          (fst (ptO Xo xF) Xo.univ.t.G).left = (fst (ptO Xo xF) Xo.univ.t.G).left := by
        rw [← Over.comp_left, lift_fst]
      have d₂ : (zU ≫ (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left) ≫
          (snd (ptO Xo xF) Xo.univ.t.G).left = (r ≫ (I.t'.act.act α).left) ≫ I.m1.φ := by
        rw [Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, ← Category.assoc, z₂, Category.assoc,
          Category.assoc]
        exact congrArg (r ≫ ·) (I.m1.act α).symm
      have t₁ := ht₁.2 _ r (𝟙 _) zU ((Category.id_comp _).trans r₂.symm) z₂ ((Category.id_comp _).trans z₁.symm) z₃
        z J₁ J₂ (J' r) hJ₁ hJ₂ (hJ' r)
      have t₂ := ht.2 _ (r ≫ (I.t'.act.act α).left) _ _ b₂ d₂ (by rw [b₁, Category.assoc, d₁, z₁])
        (by rw [Category.assoc, ← Category.assoc _ (fst (ptO Xo xF) Xo.univ.t.G).left, d₁, z₃, Category.assoc, Over.w])
        z J₁ J₂ (J' _) hJ₁ hJ₂ (hJ' _)
      have t₃ := twist_val htw zU z hJ₁
      rw [val_corr hJ₁ hβ zU, val_pull hJ₁, z₂] at t₃
      exact final_alg _ _ _ _ _ _ _ _ _ _ _ _ t₁ t₂ t₃ u₁)
  obtain ⟨π, -, hπ⟩ := GlobalTheory.PullLin.exists_pull_linearMap hL T.V P.D F (𝓞 E) P.oD H.w0 P.w0 α N k hN0 (by omega) hN
  rw [(hπ _ _).1 hP, ← (hπ _ _).1 hs₁]
  exact hs₂
end GlobalTheory.NormPullExp
