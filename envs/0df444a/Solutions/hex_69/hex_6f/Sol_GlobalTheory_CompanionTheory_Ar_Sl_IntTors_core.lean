-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.IntTors.core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:23:29.236616+00:00
-- url     : https://prove2.me/submissions/f242d37c-a441-4f89-82ac-95df9bf87310

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Definitions.hex_ed.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLocalExtension
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsClosed
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCompleteDVRCompletionIntegralIff
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIso
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniformisedChartAfterValuationRingExt
import Definitions.hex_5d.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValExt
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Theorems.hex_3e.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_exists_pullAll
import Theorems.hex_a9.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_frame
import Theorems.hex_f2.hex_8f.Thm_GlobalTheory_GBasis_cmb_rel
import Theorems.hex_08.hex_48.Thm_GlobalTheory_GBasis_fnR_surj
import Theorems.hex_d9.hex_77.Thm_GlobalTheory_GBasis_val_nonneg
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_e7.hex_45.Thm_GlobalTheory_OneBasis_Bridge_exists_bridge
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_f9.hex_84.Thm_GlobalTheory_OneBasis_NormsPf_norms_of_adapted
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_b9.hex_ad.Thm_GlobalTheory_TorsionIso_exists_tors_closed
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis
theorem solution {Z : Scheme.{0}} {G₀ : Over Z} [GrpObj G₀] [IsCommMonObj G₀] (P₀ : RigLB G₀) (s₀ : H0 P₀.L 1)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    (hc : IsAdicComplete (maximalIdeal V) V) (ϖ : V) (hϖ : Irreducible ϖ) (D : DegData V (maximalIdeal V))
    (Q : D.toPre.X → ℤ) (hQ : QForm.IsQ D.toPre ϖ Q) (F : Type) [Field F] [IsAlgClosed F]
    [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v)
    (A : PolAV (Sp (FractionRing V))) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (U : Unif (maximalIdeal V) D A G) (χ : Sp V ⟶ Z) (Φ : G.left ⟶ G₀.left) (ω : LB.Iso U.LG.L (P₀.L.pull Φ))
    (hRP : RigPull G G₀ χ Φ ω U.LG.rig P₀.rig) {b : Sp F ⟶ Z} (hb : b = jFK (R := V) F ≫ jK V ≫ χ)
    (y : Over.mk b ⟶ G₀) (N : ℕ) (T : F) (h : TorsVal P₀ s₀ y N T) : 0 ≤ v T := by
  have hLL : LL := GlobalTheory.firstFiveLaws
  have hTB := GlobalTheory.twistBaseChange
  have hT := twistBCSpan_of hTB
  have hVR : TWM.VRatioGtStatement := GlobalTheory.RatioVal.main
  have hTW := (GlobalTheory.twisting_statements_of_laws hLL.1 hTB).1
  have hUU : UUStatement := GlobalTheory.UnitBallFree.main hLL.1.globalFns hTB
  have hB : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨hbij, hlin⟩ := expBijF_and_expandsF_lin hLL V _ hB D A G hG U
  obtain ⟨φ, w, ρ, w₀, hR, hW, hbr⟩ := GlobalTheory.OneBasis.Bridge.exists_bridge Z G₀ P₀.L P₀.isLB P₀.rig V _ D A G U.toUnifPre χ Φ ω hRP
  have cal := GlobalTheory.OneBasis.Calc.main Z G₀ P₀.L P₀.isLB V (jK V ≫ χ) A φ w hR.1 hR.2.1 F
  obtain ⟨r, cls, mu, f, hf, hs⟩ := GlobalTheory.OneBasis.AdaptedFamily.main hLL V ϖ hϖ D Q hQ 1 le_rfl
  choose s hs using hs F
  obtain ⟨σ, hσ, hσb⟩ := GlobalTheory.OneBasis.ModelBasis.main hLL V D Q A G U 1 le_rfl r cls mu f hf
  obtain ⟨bb, hb₁, hb'⟩ := hbr 1 r σ hσb
  choose bF hbF using fun i => ((cal 1).1 (Over.mk χ) (jFK (R := V) F ≫ jK V) (Category.assoc _ _ _) (bb i)).exists
  have hN := GlobalTheory.OneBasis.NormsPf.norms_of_adapted hLL hT hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv 1 le_rfl r cls mu f s hf hs
  have hE := fun i => hb' i F (f i) (s i) (bF i) (hσ i) (hs i) (hbF i)
  obtain ⟨s₁, hs₁⟩ := exists_pullAll (L := P₀.L) (φ := fun _ : Fin 1 => 𝟙 G₀.left) (ε := fun _ => ((1 : ℕ) : ℤ))
    (snd (Over.mk χ) G₀).left (fun _ => (snd (Over.mk χ) G₀).left) (fun _ => (Category.comp_id _).symm) s₀
  obtain ⟨t, ht⟩ := ((cal 1).1 (Over.mk χ) (jFK (R := V) F ≫ jK V) (Category.assoc _ _ _) s₁).exists
  obtain ⟨c, hc'⟩ := (hb₁ s₁).exists
  obtain ⟨c, rfl⟩ := GlobalTheory.GBasis.fnR_surj c
  let ga : V →+* F := (algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V))
  have hga : spMap ga = jFK (R := V) F ≫ jK V := Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)
  have hcm : Cmb bF (fun i => ga (c i)) t := by
    refine (cal 1).2.1 V χ (Over.mk χ) (𝟙 _) ga (by rw [hga, Category.assoc]) r bb c s₁ bF t hc' (fun i => ?_) ?_
    · have e : spMap ga ≫ (𝟙 (Over.mk χ) : _ ⟶ _).left = spMap ga := Category.comp_id _
      rw [e, hga]
      exact hbF i
    · rw [hga]
      exact ht
  have hEt : U.ExpandsF F 1 w₀ t (∑ i, ga (c i) • s i) :=
    GlobalTheory.GBasis.cmb_rel (fun t => ((hbij F 1 le_rfl w₀ hW.1).1 t).exists) (hlin F 1 w₀) bF s _ t hE hcm

  have hν : NuGe D Q F v 1 (∑ i, ga (c i) • s i) 0 := by
    refine ((hN.2 _ 0).1).2 fun i => ?_
    have hq : Q (cls i) ≤ 0 := by
      have h₁ := hf.1.1 i (-(cls i))
      rw [one_smul, add_neg_cancel, QForm.Q_zero hϖ D hQ] at h₁
      exact h₁
    have hq' : (0 + (Q (cls i) : ℚ) / ((1 : ℕ) : ℚ)) ≤ 0 := by
      have : (Q (cls i) : ℚ) ≤ 0 := by exact_mod_cast hq
      simpa using this
    exact le_trans (WithTop.coe_le_coe.2 hq') (GlobalTheory.GBasis.val_nonneg hϖ hv (c i))
  have hw₀ : y.left ≫ G₀.hom = jFK (R := V) F ≫ jK V ≫ χ := by
    have := Over.w y
    simpa [hb] using this
  let xl : (TFK (R := V) F).left ⟶ A.A.left := hR.1.1.lift y.left (jFK (R := V) F) (by rw [hw₀])
  have hxl₁ : xl ≫ φ = y.left := hR.1.1.lift_fst _ _ _
  have hxl₂ : xl ≫ A.A.hom = jFK (R := V) F := hR.1.1.lift_snd _ _ _
  let x : TFK (R := V) F ⟶ A.A := Over.homMk xl hxl₂
  have hxy : x.left ≫ φ = y.left := hxl₁
  have hpt : (ptSecT A.A x).left ≫ (snd (TFK (R := V) F) A.A).left = x.left := by
    rw [← Over.comp_left, ptSecT, lift_snd]
  have hpf : (ptSecT A.A x).left ≫ (fst (TFK (R := V) F) A.A).left = 𝟙 _ := by
    rw [← Over.comp_left, ptSecT, lift_fst]
    rfl
  obtain ⟨H, hH₁, hH₂⟩ := GlobalTheory.OneBasis.Calc.exists_lift (T := Over.mk χ) (G := G₀) (jFK (R := V) F ≫ jK V) (x.left ≫ φ)
    (by rw [hxy, hw₀]; simp)
  have hst : ∀ (z : (TFK (R := V) F).left) (J₀ : ((TFK (R := V) F).left ⟶ G₀.left) → P₀.L.ι)
      (J : ((TFK (R := V) F).left ⟶ A.A.left) → A.L.ι), Good P₀.L z J₀ → Good A.L z J →
      sval s₀ (x.left ≫ φ) z J₀ = (GlobalTheory.TranslMove.wv w z J₀ J x.left).val * sA t (ptSecT A.A x).left z J := by
    intro z J₀ J g₀ g₁
    have e := ht _ (ptSecT A.A x).left H (by rw [hH₁, ← Category.assoc, hpf, Category.id_comp])
      (by rw [hH₂, ← Category.assoc, hpt]) z J₀ J g₀ g₁
    rw [hs₁ H z J₀ g₀, hH₂, pow_one] at e
    rw [e]
    simp only [hpt]
    rfl
  obtain ⟨e, c₁, he, hval, rfl⟩ := frame P₀ s₀ A F (jK V ≫ χ) φ w ρ hR t x hst y hxy N T h
  obtain ⟨ft, hft⟩ := GlobalTheory.TorsionIso.exists_tors_closed V _ hB D A G hG U F N h.1
  obtain ⟨p, hp⟩ := hft.2.1 x he.1
  have hqx : QkToAkU U.toUnifPre F N p x := (hft.1 p x).2 hp.symm
  have h0 := GlobalTheory.ZH.WeightZeroUnit.value_nonneg_all hLL hT hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hW N h.1 p x
    hqx e he t _ c₁ hEt hν hval
  rw [AddValuation.map_pow]
  exact nsmul_nonneg h0 _
