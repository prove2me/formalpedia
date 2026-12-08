-- Prove2me | solution 2 for GlobalTheory.ClsVal.Reach.exists_lift_of_reached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:18:11.923204+00:00
-- url     : https://prove2.me/submissions/f09069d8-8263-400f-aeda-606dd440a744

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumEvalComplexPointEqClassicalStatement
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_ClsVal_Reach_comp_eq_of_marked
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_12.hex_ed.Thm_GlobalTheory_Dict_MarkLift_anFib_lift_ex
import Theorems.hex_12.hex_2c.Thm_GlobalTheory_Dict_MarkLift_exists_aut
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_bar
import Theorems.hex_c8.hex_e6.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_half
import Theorems.hex_58.hex_26.Thm_GlobalTheory_Dict_MarkLift_move_fibre
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_Dict_ZGeo_ex_add
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d7.hex_27.Thm_GlobalTheory_LevelActionLaws_eta_congr
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_fb.hex_d2.Thm_GlobalTheory_LevelCoverCompare_evR_fnRule
import Theorems.hex_11.hex_a6.Thm_GlobalTheory_LevelCoverCompare_fnAt_comp
import Theorems.hex_04.hex_68.Thm_GlobalTheory_LevelCoverCompare_fnRule_mem
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LevelFibre_level_split
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LevelFibre_sec_w
import Theorems.hex_a7.hex_59.Thm_GlobalTheory_LevelFibre_unit_left
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_24.hex_39.Thm_GlobalTheory_Moduli_LevelAction_eta_congr
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_ad.hex_31.Thm_GlobalTheory_OverMove_pow_left_comp
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_ff.hex_18.Thm_GlobalTheory_SW_Vac_ex_add
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_UnifParts_level_pos
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_56.hex_45.Thm_GlobalTheory_frames_lift_to_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.Reach
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient (fnAt basePt)
open GlobalTheory.LevelCoverCompare (fnRule evR_fnRule fnRule_mem fnAt_comp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
namespace GlobalTheory.ClsVal.Reach
theorem _root_.solution {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n) [Algebra c.F ℂ]
    [Algebra d.c₂.F ℂ] (hk : ∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = algebraMap c.F ℂ t)
    (hσ : GoodEmb d.c₂ (algebraMap d.c₂.F ℂ)) (hlev : d.IsLev) (hA : l.A = 1) (hA₂ : d.l₂.A = 1) {r g : ℕ} (hr : 1 ≤ r)
    {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw}
    {x : Frame X.Ψ r} {L : Lt E r} {y : FrPt Xo c ℂ} (A : AnFib X bas idx e x L y) (hsym : IsSympl X bas)
    (hx : x ∈ X.dom) (hL : SelfD X L) {mk mk₂ : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : IsMark l L mk) (hmk : A.Marked mk)
    (hm₂ : IsMark d.l₂ L mk₂) (ho₂ : MarkOver l d.l₂ L mk mk₂) {x₀ : Frame X.Ψ r} (hx₀ : x₀ ∈ X.dom) {y₀ : FrPt Xo c ℂ}
    {z₀ : FrPt d.Xo₂ d.c₂ ℂ} (A₀ : AnFib X bas idx e x₀ L z₀) (h₀ : FrOver d z₀ y₀) (hA₀ : A₀.Marked mk₂) :
    ∃ (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib X bas idx e x L y₂), FrOver d y₂ y ∧ A₂.Marked mk₂ ∧
      ∀ θ, A.Reads 1 y.s θ → A₂.Reads 1 y₂.s θ := by
  obtain ⟨y₃, h₃⟩ := hlev.2.2.2.2.2.2.1 ℂ hk y
  obtain ⟨A₃, ex₃, rd₃, mk₃, hm₃, hmk₃, ho₃⟩ := MarkLift.anFib_lift_ex E H Dw l Xo c n d hk hlev r g X bas idx e x L y A
    hsym hx hL y₃ h₃ mk hmk
  rcases Nat.eq_zero_or_pos (Dw.p + Dw.q) with h0 | hpq
  · haveI := Dw.fin
    haveI := Dw.proj
    haveI : Subsingleton Dw.La := Module.finrank_zero_iff.1 (Dw.rank.trans h0)
    have : mk₂ = mk₃ := LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]
    exact ⟨y₃, A₃, h₃, this ▸ hmk₃, rd₃⟩
  obtain ⟨hd, hM, hc, hI, hI', hE, hlift, hrest⟩ := id hlev
  obtain ⟨k, hk₁, hk₂⟩ := MarkLift.exists_aut hd hm hm₃ hm₂ ho₃ ho₂
  obtain ⟨ρ, ν, iρ, hν⟩ := LevelActionLaws.exists_move hpq (by rw [hA₂]; exact Nat.coprime_one_left _) d.Xo₂ k
  have hpd : d.pd = d.l₂.M / l.M := by
    rw [hM, Nat.mul_div_cancel_left _ (lt_of_lt_of_le (by norm_num) l.three_le)]
  have L₁ : OverMove.Lev d.m := ⟨hpd ▸ hE.1, hE.2⟩
  have hρs : inv ρ ≫ d.Xo₂.s = d.Xo₂.s := by rw [IsIso.inv_comp_eq, hν.1]
  have hM0 : (d.l₂.M : E) ≠ 0 := Nat.cast_ne_zero.2 (LevelFibre.level_pos d.l₂).ne'
  have hper : ∀ u t, t ∈ L → A.ex (pv X idx x ((d.l₂.M : E)⁻¹ • (u + d.l₂.M • t))) =
      A.ex (pv X idx x ((d.l₂.M : E)⁻¹ • u)) := fun u t ht => by
    rw [smul_add, ← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hM0, one_smul, pv, per_add]
    exact (A.ex_add (pv X idx x _) (pv X idx x t)).trans (by rw [(A.ex_ker _).2 ⟨t, ht, rfl⟩, _root_.mul_one])
  have hpres : ∀ (f : Dw.La →ₗ[𝓞 E] Dw.La) a, a ∈ Mfr d.l₂ • (⊤ : Submodule (𝓞 E) Dw.La) →
      f a ∈ Mfr d.l₂ • (⊤ : Submodule (𝓞 E) Dw.La) := fun f a ha => by
    have := Submodule.mem_map_of_mem (f := f) ha
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

  have key : ∀ {ρ' : d.Xo₂.X ⟶ Xo.X} (m' : SABMap d.Xo₂.univ.t Xo.univ.t ρ') (w : FrPt d.Xo₂ d.c₂ ℂ)
      (B : AnFib X bas idx e x L w), (∀ z, (B.ex z).left ≫ m'.φ = (A.ex z).left) →
      (∀ a, (w.x ≫ (d.Xo₂.univ.eta (liftLa k a)).left) ≫ m'.φ = (y₃.x ≫ (d.Xo₂.univ.eta a).left) ≫ d.m.φ) →
      B.Marked mk₂ := by
    intro ρ' m' w B hB hw a' ha'
    have ha := hpres (liftLa k.symm) a' ha'
    have hδ : liftLa k (liftLa k.symm a') - a' ∈ d.l₂.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := by
      rw [← Submodule.Quotient.eq]
      have h1 := liftLa_spec k (liftLa k.symm a')
      rw [liftLa_spec k.symm a', k.apply_symm_apply] at h1
      exact h1
    obtain ⟨u, hu, v, hv, huv⟩ := LevelFibre.level_split d.l₂
    obtain ⟨b, -, hb⟩ := MarkLift.modN_of_mem_half d.l₂ hu (Submodule.sub_mem _ (hpres (liftLa k) _ ha) ha')
    obtain ⟨b', hb'⟩ := MarkLift.modN_of_mem_bar d.l₂ hv hδ
    have e₀ : mk₂ (liftLa k (liftLa k.symm a')) = mk₂ a' + d.l₂.M • mk₂ (b + b') := by
      rw [← map_nsmul, smul_add, ← hb, ← hb', ← add_smul, huv, one_smul, ← map_add, add_sub_cancel]
    obtain ⟨t, ht, e₁⟩ := hk₂ _ ha
    have e₂ := (hper _ t ht).symm.trans ((congrArg (fun q => A.ex (pv X idx x ((d.l₂.M : E)⁻¹ • q))) (e₁.symm.trans e₀)).trans (hper _ _ (hm₂.mem _)))
    apply Over.OverMorphism.ext
    apply m'.cart.1.hom_ext
    · refine Eq.trans ?_ (hB _).symm
      rw [← e₂, ← ex₃, ← hmk₃ _ ha, levPt, levPt, LevelFibre.unit_left, LevelFibre.unit_left,
        ← LevelActionLaws.eta_congr d.Xo₂ hδ]
      exact hw _
    · rw [Over.w, Over.w]

  obtain ⟨m', hm'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ d.m ν
  have hm'' : m'.φ = ν.φ ≫ d.m.φ := hm'
  let d' : DeltaDat Xo c n := { d with r := ρ ≫ d.r, m := m' }
  have hfix : ∀ a, (d.Xo₂.univ.eta (liftLa k a) ^ d.pd).left = (d.Xo₂.univ.eta a ^ d.pd).left := fun a => by
    apply d.m.cart.1.hom_ext
    · rw [hE.1, hE.1, LevelActionLaws.eta_congr Xo (hk₁ a)]
    · rw [LevelFibre.sec_w, LevelFibre.sec_w]
  have hl' : ∀ (K : Type) [Field K] [Algebra c.F K] [Algebra d.c₂.F K],
      (∀ a : c.F, algebraMap d.c₂.F K (d.eF a) = algebraMap c.F K a) → ∀ (y : FrPt Xo c K) (w : FrPt d.Xo₂ d.c₂ K),
      FrOver d w y → ∃ w' : FrPt d.Xo₂ d.c₂ K, w'.x = w.x ≫ inv ρ ∧ FrOver d' w' y := fun K _ _ _ hK y w hw =>
    (frames_lift_to_cover firstFiveLaws.1 E H Dw l Xo c n d').1 K hK y _
      (by change (w.x ≫ inv ρ) ≫ ρ ≫ d.r = _; rw [Category.assoc, IsIso.inv_hom_id_assoc, hw.1])
      (by change (w.x ≫ inv ρ) ≫ d.Xo₂.s = _; rw [Category.assoc, hρs, w.x_over])
  have hlev' : d'.IsLev := by
    refine ⟨hd, hM, hc, hI, hI', ⟨fun a => ?_, fun a => ?_⟩, fun K _ _ _ _ hK y => ?_, hrest⟩
    · change (d.Xo₂.univ.eta a ^ d.pd).left ≫ m'.φ = (ρ ≫ d.r) ≫ _
      rw [hm'', ← hfix, ← Category.assoc, OverMove.pow_left_comp ν (hν.2.1 a), Category.assoc, hE.1, Category.assoc]
    · change (d.Xo₂.univ.etaA a ^ (d.l₂.A / l.A)).left ≫ m'.φ = (ρ ≫ d.r) ≫ _
      rw [hm'', ← Category.assoc, OverMove.pow_left_comp ν (σ := d.Xo₂.univ.etaA a) (hν.2.2 a), Category.assoc, hE.2,
        Category.assoc]
    · obtain ⟨w, hw⟩ := hlift K hK y
      obtain ⟨w', -, hw'⟩ := hl' K hK y w hw
      exact ⟨w', hw'⟩
  obtain ⟨y₄, hy₄, h₄⟩ := hl' ℂ hk y y₃ h₃
  have hyρ : y₄.x ≫ ρ = y₃.x := by rw [hy₄, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨A₄, ex₄, -⟩ := MarkLift.anFib_lift_ex E H Dw l Xo c n d' hk hlev' r g X bas idx e x L y A
    hsym hx hL y₄ h₄ mk hmk
  have hA₄ : A₄.Marked mk₂ := key m' y₄ A₄ ex₄ fun a => by
    rw [hm'', ← Category.assoc, Category.assoc y₄.x, hν.2.1, ← Category.assoc y₄.x, hyρ]
  have hs := comp_eq_of_marked hσ hA hA₂ (d.r ≫ Xo.s) hr hsym hm₂.mem hx hx₀ A₄ A₀ hA₄ hA₀
  rw [← Category.assoc z₀.x, h₀.1, y₀.x_over, ← y.x_over, ← h₃.1, ← hyρ, ← Category.assoc] at hs
  obtain ⟨hb, hη⟩ := MarkLift.move_fibre L₁ hν hk₁ (x := y₄.x) rfl hs.symm
  rw [hyρ] at hb hη
  obtain ⟨y₂, hy₂, h₂⟩ := (frames_lift_to_cover firstFiveLaws.1 E H Dw l Xo c n d).1 ℂ hk y y₄.x
    (hb.symm.trans h₃.1) y₄.x_over
  obtain ⟨A₂, ex₂, rd₂, -⟩ := MarkLift.anFib_lift_ex E H Dw l Xo c n d hk hlev r g X bas idx e x L y A hsym
    hx hL y₂ h₂ mk hmk
  exact ⟨y₂, A₂, h₂, key d.m y₂ A₂ ex₂ fun a => by rw [hy₂, hη], rd₂⟩
end GlobalTheory.ClsVal.Reach
