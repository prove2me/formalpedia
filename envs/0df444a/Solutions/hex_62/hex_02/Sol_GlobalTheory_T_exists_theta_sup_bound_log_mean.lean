-- Prove2me | solution 1 for GlobalTheory.T.exists_theta_sup_bound_log_mean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:27:57.911602+00:00
-- url     : https://prove2.me/submissions/a1ade2de-f0ca-4aed-870a-597f5179dd65

import Mathlib
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMean
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ef.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMeanStatement
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_AbTorsionAnyBase_isFinite_and_flat_torsion
import Theorems.hex_6a.hex_bc.Thm_GlobalTheory_AbelianDim_exists_relDim_of_connected
import Theorems.hex_3e.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_exists_pullAll
import Theorems.hex_a9.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_frame
import Theorems.hex_28.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_injective_of_charZero
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_integral_of_places
import Theorems.hex_12.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_mem_range_of_val
import Theorems.hex_db.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_polAt_generic
import Theorems.hex_f2.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_torsVal_map
import Theorems.hex_75.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_valuation_le_one_of_isIntegral
import Theorems.hex_0e.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_Ef_le
import Theorems.hex_d1.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_Ef_nonneg
import Theorems.hex_a6.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_exists_pt
import Theorems.hex_3b.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_final_bound
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_log_one_add_le
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_add
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_const
import Theorems.hex_fb.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_eq
import Theorems.hex_6b.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_mono
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_mean_mul
import Theorems.hex_18.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_nrm_pos_iff
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pow_eq_one_iff
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pt_eq_iff
import Theorems.hex_fb.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pt_over
import Theorems.hex_9f.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_sum_comp_algebraMap
import Theorems.hex_68.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_sum_log_norm_nonneg
import Theorems.hex_08.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_tors_transport
import Theorems.hex_d5.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_card_points
import Theorems.hex_3b.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_card_torsion_of_lattice
import Theorems.hex_36.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_finite_split
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_DatUniq_polAt_pull
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_Ex_UnifModel_exists_split
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_f2.hex_8f.Thm_GlobalTheory_GBasis_cmb_rel
import Theorems.hex_08.hex_48.Thm_GlobalTheory_GBasis_fnR_surj
import Theorems.hex_d9.hex_77.Thm_GlobalTheory_GBasis_val_nonneg
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_LN_ega_holds
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_LN_isAdmissible_of_complete_DVR_charZero
import Theorems.hex_97.hex_ea.Thm_GlobalTheory_ModelFacts_exists_rigPull
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_e7.hex_45.Thm_GlobalTheory_OneBasis_Bridge_exists_bridge
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_f9.hex_84.Thm_GlobalTheory_OneBasis_NormsPf_norms_of_adapted
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_84.hex_86.Thm_GlobalTheory_T_all_six_abelian_scheme_laws_hold
import Theorems.hex_fa.hex_5a.Thm_GlobalTheory_T_exists_uniformisation_complete_local_normal_prime
import Theorems.hex_ca.hex_02.Thm_GlobalTheory_T_linearUniformisation_triples_torsion
import Theorems.hex_72.hex_53.Thm_GlobalTheory_T_theta_function_archimedean_frame
import Theorems.hex_03.hex_37.Thm_GlobalTheory_T_theta_function_even_bound
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_T_theta_multiplier_quadratic_character
import Theorems.hex_da.hex_66.Thm_GlobalTheory_T_torsion_value_norm_eq_theta_norm
import Theorems.hex_9c.hex_de.Thm_GlobalTheory_T_torsion_value_unique_base_change
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_ThetaDvr_thetaNZ_of_polAt
import Theorems.hex_b9.hex_ad.Thm_GlobalTheory_TorsionIso_exists_tors_closed
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_9a.hex_45.Thm_GlobalTheory_exists_cdvr_completion_integral_iff
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_exists_mulEquiv_of_isGrpPullback
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_uniformisation_dvr_unconditional
import Theorems.hex_22.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_Sup_finrank_pos__b1f47ba76039
import Theorems.hex_43.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsRat_spMap_comp__1c297755c595
import Theorems.hex_fa.hex_37.Thm_P2M_GroundTheory_Heights__Heights_WeakMatrixArithmetic_intersectionNumber_baseChange_49a51a11ea52
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_49.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_valOver
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
variable {L : Type} [Field L]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [NumberField L]
theorem dim_eq (D : PPData H L) (hA : IsAbelianScheme D.tK.G) {g : ℕ}
    (hg : SmoothOfRelativeDimension g D.tK.G.hom) : g = D.g := by
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨a⟩ := (GlobalTheory.T.theta_function_archimedean_frame E H L D σ).1
  have h1 := card_torsion_of_lattice a.u.ex a.u.ex_add a.u.ex_onto a.u.Λ a.u.ker a.u.discrete a.u.full 2
    (by norm_num)
  have h2 := card_points D.tK.G hA hg (spMap σ) 2 (by norm_num)
  obtain ⟨e1, -⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback a.cart (𝟙 _) (emb σ) (Category.id_comp _).symm
  obtain ⟨e2, -⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback D.m.cart (spMap σ) (emb σ) (spMap_comp' _ _)
  have h3 : Nat.card {q : 𝟙_ (Over (Sp ℂ)) ⟶ a.A // q ^ 2 = 1} =
      Nat.card {x : Over.mk (spMap σ) ⟶ D.tK.G // x ^ 2 = 1} :=
    Nat.card_congr ((e1.trans e2.symm).toEquiv.subtypeEquiv fun x => by
      show x ^ 2 = 1 ↔ (e1.trans e2.symm) x ^ 2 = 1
      rw [← map_pow, MulEquiv.map_eq_one_iff])
  rw [h1, h2] at h3
  have := Nat.pow_right_injective le_rfl h3
  omega
end GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
variable {L : Type} [Field L]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [NumberField L]
theorem torsion_rational : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L]
    [NumberField L] (D : PPData H L) (m : ℕ), 1 ≤ m →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
      (x : Fin (m ^ (2 * D.g)) → (Over.mk (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) ⟶ D.t.G)),
      (∀ i, x i ^ m = 1) ∧ ∀ (F : Type) [Field F] (f : K →+* F) (b : Sp F ⟶ Sp (𝓞 L)) (y : Over.mk b ⟶ D.t.G),
        b = spMap f ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) → y ^ m = 1 →
        ∃! i, y.left = spMap f ≫ (x i).left := by
  intro E _ _ _ H L _ _ D m hm
  have hA : IsAbelianScheme D.tK.G :=
    ⟨D.tK.semi.comm, D.tK.semi.smooth, D.princ.1, D.tK.semi.geomConnected⟩
  obtain ⟨g, hg⟩ := GlobalTheory.AbelianDim.exists_relDim_of_connected D.tK.G hA
  obtain rfl : g = D.g := dim_eq D hA hg
  obtain ⟨hfin, -⟩ := GlobalTheory.AbTorsionAnyBase.isFinite_and_flat_torsion _ D.tK.G hA m hm
  have hc : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (io : L →+* Ω),
      Nat.card (Over.mk (spMap io) ⟶ torsion D.tK.G m) = m ^ (2 * D.g) := by
    intro Ω _ _ io
    have : CharZero Ω := charZero_of_injective_ringHom io.injective
    rw [Nat.card_congr (GlobalTheory.TorsionUnram.torsionEquiv _ m _)]
    exact card_points _ hA hg _ m (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨K, _, hK, _, x, hu⟩ := finite_split _ hfin _ (pow_ne_zero _ (by omega)) hc
  obtain ⟨e, he⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback D.m.cart (spMap (algebraMap L K))
    (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) (spMap_comp' _ _)
  have hτ : ∀ (Y : Over (Sp L)) (p : Y ⟶ torsion D.tK.G m),
      ((GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m Y p).1).left = p.left ≫ (torsion.ι D.tK.G m).left := fun _ _ => rfl
  refine ⟨K, inferInstance, hK, inferInstance,
    fun i => e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1, fun i => ?_, ?_⟩
  · rw [← map_pow, (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).2, map_one]
  intro F _ f b y hb hy
  subst hb
  have hb' : spMap f ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) =
      spMap (f.comp (algebraMap L K)) ≫ spMap (algebraMap (𝓞 L) L) := by
    rw [spMap_comp', spMap_comp', Category.assoc]
  obtain ⟨e', he'⟩ := GlobalTheory.exists_mulEquiv_of_isGrpPullback D.m.cart (spMap (f.comp (algebraMap L K))) _ hb'
  have hy₀ : (e'.symm y) ^ m = 1 := by rw [← map_pow, hy, map_one]
  have hyl : (e'.symm y).left ≫ D.m.cm.F = y.left := by
    rw [← he', MulEquiv.apply_symm_apply]
  obtain ⟨w, hw⟩ := (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _).surjective ⟨e'.symm y, hy₀⟩
  have hwl : w.left ≫ (torsion.ι D.tK.G m).left = (e'.symm y).left := by
    rw [← hτ, hw]
  have key : ∀ i, y.left = spMap f ≫ (e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1).left ↔
      w.left = spMap f ≫ (x i).left := by
    intro i
    have h1 : (e (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ (x i)).1).left =
        (x i).left ≫ (torsion.ι D.tK.G m).left ≫ D.m.cm.F := by
      rw [he, hτ, Category.assoc]
    rw [h1]
    constructor
    · intro h
      have hz : (spMap f ≫ (x i).left) ≫ (torsion D.tK.G m).hom = spMap (f.comp (algebraMap L K)) := by
        have := Over.w (x i)
        rw [Category.assoc, spMap_comp']
        exact congrArg (spMap f ≫ ·) this
      let w' : Over.mk (spMap (f.comp (algebraMap L K))) ⟶ torsion D.tK.G m := Over.homMk _ hz
      have h2 : GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ w' = ⟨e'.symm y, hy₀⟩ := by
        refine Subtype.ext (Over.OverMorphism.ext (D.m.cart.1.hom_ext ?_ ?_))
        · show ((GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _ w').1).left ≫ _ = _
          rw [hτ, hyl, h]
          simp [w']
        · exact (Over.w _).trans (Over.w _).symm
      have h3 : w' = w := (GlobalTheory.TorsionUnram.torsionEquiv D.tK.G m _).injective (h2.trans hw.symm)
      rw [← h3]
      rfl
    · intro h
      rw [← hyl, ← hwl, h]
      simp
  obtain ⟨i, hi, hi'⟩ := hu F f w
  exact ⟨i, (key i).2 hi, fun j hj => hi' j ((key j).1 hj)⟩
end GlobalTheory.CompanionTheory.Ar.Sl.TorsRat
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_full_torsion_number_field : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (m : ℕ), 1 ≤ m → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (x : Fin (m ^ (2 * D.g)) → (Over.mk (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) ⟶ D.t.G)), (∀ i, x i ^ m = 1) ∧ ∀ (F : Type) [Field F] (f : K →+* F) (b : Sp F ⟶ Sp (𝓞 L)) (y : Over.mk b ⟶ D.t.G), b = spMap f ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) → y ^ m = 1 → ∃! i, y.left = spMap f ≫ (x i).left := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.TorsRat.torsion_rational | exact GlobalTheory.CompanionTheory.Ar.Sl.TorsRat.torsion_rational | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.TorsRat.torsion_rational <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis
theorem core {Z : Scheme.{0}} {G₀ : Over Z} [GrpObj G₀] [IsCommMonObj G₀] (P₀ : RigLB G₀) (s₀ : H0 P₀.L 1)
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
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.uniformisation_completeDVR : GlobalTheory.LN.USt := by
  first | exact @GlobalTheory.uniformisation_dvr_unconditional | exact GlobalTheory.uniformisation_dvr_unconditional | (intros; apply GlobalTheory.uniformisation_dvr_unconditional <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory
theorem LN.uDvrSt_holds : GlobalTheory.LN.UDvrSt := by
  obtain ⟨L, L2, L3, L4, L5, -⟩ := GlobalTheory.T.all_six_abelian_scheme_laws_hold
  intro E _ _ _ H V _ _ _ hV t hp hs
  have := hV.1
  exact GlobalTheory.T.exists_uniformisation_complete_local_normal_prime L L2 L3 L4 L5 LN.ega_holds GlobalTheory.T.uniformisation_completeDVR GlobalTheory.T.linearUniformisation_triples_torsion E H V _ (LN.isAdmissible_of_complete_DVR_charZero V hV)
    (by letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal V); infer_instance) t hp hs
    (GlobalTheory.ThetaDvr.thetaNZ_of_polAt L L2 E H V t hp)
end GlobalTheory
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_ext {L : Type} [Field L] [NumberField L] (D : PPData H L) (T₀ : CDVR) (κ : 𝓞 L →+* T₀.V) :
    ∃ (T' : CDVR) (φ : T₀.V →+* T'.V) (t' : SAB H (Sp T'.V)), Function.Injective φ ∧ IsLocalHom φ ∧
      Nonempty (SABMap t' D.t (spMap (φ.comp κ))) ∧ Nonempty (PELUnif (maximalIdeal T'.V) t') := by
  obtain ⟨t, ⟨m₁⟩⟩ : ∃ t : SAB H (Sp T₀.V), Nonempty (SABMap t D.t (spMap κ)) := by
    obtain ⟨PP₁, cub₁, sym₁, adj₁, prim₁, m₁, -⟩ := sabPull Out.CubePf.cubePull (spMap κ) D.t
    exact ⟨_, ⟨m₁⟩⟩
  have : CharZero T₀.Fr := charZero_of_injective_algebraMap (IsFractionRing.injective T₀.V T₀.Fr)
  let ψ : 𝓞 L →+* T₀.Fr := (algebraMap T₀.V T₀.Fr).comp κ
  have hψ : Function.Injective ψ := injective_of_charZero ψ
  let ιL : L →+* T₀.Fr := IsFractionRing.lift hψ
  have hιL : ∀ a : 𝓞 L, ιL (algebraMap (𝓞 L) L a) = ψ a := fun a => IsFractionRing.lift_algebraMap hψ a
  have hp : PolAt t (jK T₀.V) := GlobalTheory.DatUniq.polAt_pull m₁ (polAt_generic D) (jK T₀.V) (spMap ιL)
    ((GlobalTheory.Ex.UnifModel.spMap_comp hιL).trans (GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl).symm)
  let F := AlgebraicClosure (FractionRing T₀.V)
  have hF : Function.Injective (algebraMap T₀.V F) := by
    rw [IsScalarTower.algebraMap_eq T₀.V (FractionRing T₀.V) F]
    exact (algebraMap (FractionRing T₀.V) F).injective.comp (IsFractionRing.injective T₀.V _)
  have : FaithfulSMul T₀.V F := (faithfulSMul_iff_algebraMap_injective _ _).2 hF
  have : Algebra.IsAlgebraic T₀.V F := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing T₀.V)).2 inferInstance
  obtain ⟨W, hd, hc, hf, hs⟩ := GlobalTheory.Ex.UnifModel.exists_split T₀.V F t.G t.semi
  have hi : Function.Injective (algebraMap T₀.V W) := fun _ _ h => hF (congrArg (fun z : W => (z : F)) h)
  have hz : CharZero W := charZero_of_injective_ringHom hi
  have : FaithfulSMul T₀.V W := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have hl : IsLocalHom (algebraMap T₀.V W) := inferInstance
  obtain ⟨PP', cub, sym, adj, prim, m, -⟩ := sabPull Out.CubePf.cubePull (spMap (algebraMap T₀.V W)) t
  have j : Function.Injective ((algebraMap W (FractionRing W)).comp (algebraMap T₀.V W)) :=
    (IsFractionRing.injective W _).comp hi
  let g : FractionRing T₀.V →+* FractionRing W := IsFractionRing.lift j
  have hp' := GlobalTheory.DatUniq.polAt_pull m hp (jK W) (spMap g)
    ((GlobalTheory.Ex.UnifModel.spMap_comp (IsFractionRing.lift_algebraMap j)).trans
      (GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl).symm)
  obtain ⟨P, -⟩ := GlobalTheory.LN.uDvrSt_holds E H W ⟨hd, hc, hz⟩ _ hp' hs
  obtain ⟨n, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₁ m
  have e : spMap (algebraMap T₀.V W) ≫ spMap κ = spMap ((algebraMap T₀.V W).comp κ) :=
    GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
  exact ⟨{ V := W }, algebraMap T₀.V W, _, hi, hl, ⟨e ▸ n⟩, ⟨P⟩⟩
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem local_step {L : Type} [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) {K : Type} [Field K]
    (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K) (hT : TorsVal D.t.PP th y N T)
    (T₀ : CDVR) (io : K →+* T₀.Fr) (hio : ∀ a, io (c a) ∈ Set.range (algebraMap T₀.V T₀.Fr)) :
    io T ∈ Set.range (algebraMap T₀.V T₀.Fr) := by
  have hinj : Function.Injective (algebraMap T₀.V T₀.Fr) := IsFractionRing.injective _ _
  choose κf hκf using hio
  let κ : 𝓞 L →+* T₀.V :=
    { toFun := κf
      map_one' := hinj (by rw [hκf, map_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hκf, map_mul, map_mul, map_mul, hκf, hκf])
      map_zero' := hinj (by rw [hκf, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hκf, map_add, map_add, map_add, hκf, hκf]) }
  have hκ : ∀ a, algebraMap T₀.V T₀.Fr (κ a) = io (c a) := hκf
  obtain ⟨T', φ, t', hφ, hloc, ⟨m⟩, ⟨P⟩⟩ := exists_ext D T₀ κ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T'.V
  let F := AlgebraicClosure T'.Fr
  obtain ⟨v, hv⟩ := exists_valOver hϖ F
  choose Q hQ using QForm.exists_QVal hϖ P.D
  have hj : Function.Injective ((algebraMap T'.V T'.Fr).comp φ) := (IsFractionRing.injective _ _).comp hφ
  let g : T₀.Fr →+* T'.Fr := IsFractionRing.lift hj
  have hg : ∀ a, g (algebraMap T₀.V T₀.Fr a) = algebraMap T'.V T'.Fr (φ a) := fun a => IsFractionRing.lift_algebraMap hj a
  let f : K →+* F := (algebraMap T'.Fr F).comp (g.comp io)
  let y₁ : Over.mk (spMap f ≫ spMap c) ⟶ D.t.G := Over.homMk (spMap f ≫ y.left) (by
    have := Over.w y
    simp only [Over.mk_left, Over.mk_hom, Category.assoc] at this ⊢
    rw [this])
  have hT₁ := torsVal_map D.t.PP th f y y₁ rfl N T hT
  obtain ⟨ω, hω⟩ := GlobalTheory.ModelFacts.exists_rigPull m
  obtain ⟨ω', hω'⟩ : ∃ ω' : LB.Iso P.U.LG.L (D.t.PP.L.pull m.φ),
      RigPull t'.G D.t.G (spMap (φ.comp κ)) m.φ ω' P.U.LG.rig D.t.PP.rig := by
    rw [P.bundle]
    exact ⟨ω, hω⟩
  have hb : spMap f ≫ spMap c = jFK (R := T'.V) F ≫ jK T'.V ≫ spMap (φ.comp κ) := by
    have e₁ : spMap f ≫ spMap c = spMap (f.comp c) := GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    have e₂ : jK T'.V ≫ spMap (φ.comp κ) = spMap ((algebraMap T'.V T'.Fr).comp (φ.comp κ)) :=
      GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    have e₃ : jFK (R := T'.V) F ≫ spMap ((algebraMap T'.V T'.Fr).comp (φ.comp κ)) =
        spMap ((algebraMap T'.Fr F).comp ((algebraMap T'.V T'.Fr).comp (φ.comp κ))) :=
      GlobalTheory.Ex.UnifModel.spMap_comp fun _ => rfl
    rw [e₂, e₃, e₁]
    congr 1
    ext a
    show algebraMap T'.Fr F (g (io (c a))) = algebraMap T'.Fr F (algebraMap T'.V T'.Fr (φ (κ a)))
    rw [← hκ, hg]
  have h0 := core D.t.PP th T'.V inferInstance ϖ hϖ P.D Q hQ F v hv P.A t'.G t'.semi P.U (spMap (φ.comp κ)) m.φ ω' hω'
    hb y₁ N (f T) hT₁
  exact RingHom.mem_range.1 (mem_range_of_val φ g hg hϖ hv (io T) h0)
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem integral_torsVal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP th y N T → IsIntegral ℤ T := by
  intro E _ _ _ H L _ _ D th K _ _ c y N T hT
  refine integral_of_places T fun w => ?_
  obtain ⟨T₀, iK, -, hiK⟩ := GlobalTheory.exists_cdvr_completion_integral_iff K w
  refine (hiK T).1 (local_step D th c y N T hT T₀ iK fun a => (hiK _).2 (valuation_le_one_of_isIntegral w ?_))
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) a).map c.toIntAlgHom
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torsion_value_integral : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP th y N T → IsIntegral ℤ T := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | exact GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Sup
section Mean
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
theorem tors_mean (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (f : ∀ σ, D.Frame σ)
    (θ : (L →+* ℂ) → (Fin D.g → ℂ) → ℂ) (hθ : ∀ σ, (f σ).IsFn th (θ σ)) (b c : (L →+* ℂ) → ℝ)
    (hb : ∀ σ, 0 < b σ)
    (h : ∀ σ, ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin D.g → ℂ),
      (∀ i, (m : ℂ) • r i ∈ (f σ).u.Λ ∧ θ σ (r i) ≠ 0) →
      (∀ w : Fin D.g → ℂ, (m : ℂ) • w ∈ (f σ).u.Λ → θ σ w ≠ 0 → ∃! i, w - r i ∈ (f σ).u.Λ) →
      Nonempty Ix ∧ (Fintype.card Ix : ℝ) * c σ ≤ ∑ i, -Real.log ((f σ).nrm 1 (θ σ) (r i) / b σ)) :
    ∑ σ, c σ ≤ ∑ σ, Real.log (b σ) := by
  obtain ⟨m, hmall, hm1⟩ := ((Filter.eventually_all.2 h).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨K, _, _, _, x, hx, hu⟩ := GlobalTheory.T.exists_full_torsion_number_field E H L D m hm1
  have hT0 := fun i => (GlobalTheory.T.torsion_value_unique_base_change E H L D 1 th K _ (x i) m hm1 (hx i))
  choose T hT using fun i => (hT0 i).1.exists
  have hTint := fun i => GlobalTheory.T.torsion_value_integral E H L D th K _ (x i) m (T i) (hT i)
  let res : (K →+* ℂ) → (L →+* ℂ) := fun τ => τ.comp (algebraMap L K)
  have hemb : ∀ τ : K →+* ℂ, spMap τ ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) = emb (res τ) := by
    intro τ
    simp only [emb, res, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hpt : ∀ (τ : K →+* ℂ) i, ∃ y : Over.mk (emb (res τ)) ⟶ D.t.G, y.left = spMap τ ≫ (x i).left ∧ y ^ m = 1 ∧
      TorsVal D.t.PP th y m (τ (T i)) := by
    intro τ i
    let p : Over.mk (spMap τ ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) ⟶
        Over.mk (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) := Over.homMk (spMap τ) rfl
    have h1 : TorsVal D.t.PP th (p ≫ x i) m (τ (T i)) := (hT0 i).2 ℂ τ _ (T i) rfl (hT i)
    have h2 : (p ≫ x i) ^ m = 1 := by
      rw [← comp_pow, hx i, comp_one]
    obtain ⟨y, hl, hv, hp⟩ := tors_transport th (hemb τ) (p ≫ x i)
    exact ⟨y, hl, hp m h2, hv _ _ h1⟩
  choose y hyl hy1 hyT using hpt
  have hex := fun τ i => exists_pt (f (res τ)) (y τ i)
  choose r hr using hex
  have hnorm : ∀ (τ : K →+* ℂ) (i) (w : Fin D.g → ℂ), (y τ i).left = (f (res τ)).pt w →
      ‖τ (T i)‖ = (f (res τ)).nrm 1 (θ (res τ)) w ^ (m ^ 2) := fun τ i w hw =>
    GlobalTheory.T.torsion_value_norm_eq_theta_norm E H L D (res τ) (f _) 1 th (θ _) (y τ i) w m (τ (T i)) (hθ _) hw (hyT τ i)
  have hm2 : m ^ 2 ≠ 0 := by positivity
  have hne : ∀ (τ : K →+* ℂ) (i) (w : Fin D.g → ℂ), (y τ i).left = (f (res τ)).pt w →
      (T i ≠ 0 ↔ θ (res τ) w ≠ 0) := by
    intro τ i w hw
    have h1 := hnorm τ i w hw
    rw [← nrm_pos_iff (f (res τ)) 1]
    have h0 : 0 ≤ (f (res τ)).nrm 1 (θ (res τ)) w :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    constructor
    · intro hT
      have : 0 < ‖τ (T i)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hT)
      rw [h1] at this
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow hm2] at this
        exact absurd this (lt_irrefl _)
    · intro hp hT
      rw [hT, map_zero, norm_zero] at h1
      exact absurd h1.symm (pow_pos hp _).ne'
  classical
  let Ix : Type := {i // T i ≠ 0}
  letI : Fintype Ix := (inferInstance : Fintype {i // T i ≠ 0})
  have hkey : ∀ τ : K →+* ℂ, Nonempty Ix ∧ (Fintype.card Ix : ℝ) * c (res τ) ≤
      ∑ i : Ix, -Real.log ((f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) / b (res τ)) := by
    intro τ
    refine hmall (res τ) Ix (fun i => r τ i.1) (fun i => ⟨?_, ?_⟩) ?_
    · exact (pow_eq_one_iff (f (res τ)) (y τ i.1) (r τ i.1) (hr τ i.1) m).1 (hy1 τ i.1)
    · exact (hne τ i.1 _ (hr τ i.1)).1 i.2
    · intro w hw hθw
      let yw : Over.mk (emb (res τ)) ⟶ D.t.G := Over.homMk ((f (res τ)).pt w) (pt_over (f (res τ)) w)
      have hyw : yw ^ m = 1 := (pow_eq_one_iff (f (res τ)) yw w rfl m).2 hw
      obtain ⟨i, hi, huniq⟩ := hu ℂ τ (emb (res τ)) yw (hemb τ).symm hyw
      have hi' : (y τ i).left = (f (res τ)).pt w := by rw [hyl]; exact hi.symm
      refine ⟨⟨i, (hne τ i w hi').2 hθw⟩, ?_, ?_⟩
      · exact (pt_eq_iff (f (res τ)) w (r τ i)).1 (hi'.symm.trans (hr τ i))
      · intro j hj
        have h3 := (pt_eq_iff (f (res τ)) w (r τ j.1)).2 hj
        apply Subtype.ext
        apply huniq
        change (f (res τ)).pt w = _
        rw [h3, ← hr τ j.1, hyl]
  have hτ : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.1 (by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
  obtain ⟨τ₀⟩ := hτ
  haveI hIx : Nonempty Ix := (hkey τ₀).1
  have hcard : (0 : ℝ) < Fintype.card Ix := by exact_mod_cast Fintype.card_pos
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity

  have hlog : ∀ (τ : K →+* ℂ) (i : Ix),
      (m : ℝ) ^ 2 * -Real.log ((f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) / b (res τ)) =
        -Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ)) := by
    intro τ i
    have hp : 0 < (f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) :=
      (nrm_pos_iff _ 1 _ _).2 ((hne τ i.1 _ (hr τ i.1)).1 i.2)
    rw [hnorm τ i.1 _ (hr τ i.1), Real.log_div hp.ne' (hb _).ne', Real.log_pow]
    push_cast
    ring
  have hsum : ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * c (res τ)) ≤
      ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) := by
    refine Finset.sum_le_sum fun τ _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hkey τ).2 hmr.le
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hlog τ i)] at h1
    calc _ = (m : ℝ) ^ 2 * ((Fintype.card Ix : ℝ) * c (res τ)) := by ring
      _ ≤ _ := h1
  have hprod : ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) ≤
      ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * Real.log (b (res τ))) := by
    have h1 : ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) =
        -∑ i : Ix, ∑ τ : K →+* ℂ, Real.log ‖τ (T i.1)‖ +
          ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * Real.log (b (res τ))) := by
      rw [Finset.sum_comm (f := fun (i : Ix) (τ : K →+* ℂ) => Real.log ‖τ (T i.1)‖), ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [h1]
    have h2 : 0 ≤ ∑ i : Ix, ∑ τ : K →+* ℂ, Real.log ‖τ (T i.1)‖ :=
      Finset.sum_nonneg fun i _ => sum_log_norm_nonneg K (T i.1) (hTint i.1) i.2
    linarith
  have hfin := hsum.trans hprod
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hfin
  have hfin2 := le_of_mul_le_mul_left (le_of_mul_le_mul_left hfin hcard) hmr
  have e1 := sum_comp_algebraMap L K c
  have e2 := sum_comp_algebraMap L K (fun σ => Real.log (b σ))
  have hfin3 : (Module.finrank L K : ℝ) * ∑ σ, c σ ≤ (Module.finrank L K : ℝ) * ∑ σ, Real.log (b σ) := by
    rw [← e1, ← e2]; exact hfin2
  haveI : FiniteDimensional L K := Module.Finite.of_restrictScalars_finite ℚ L K
  have hd : (0 : ℝ) < Module.finrank L K := by exact_mod_cast Module.finrank_pos
  exact le_of_mul_le_mul_left hfin3 hd
end Mean
end GlobalTheory.CompanionTheory.Ar.Sl.Sup
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Sup
theorem mean_log_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type)
    [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (Φ : ℝ), 1 ≤ D.g → 0 ≤ Φ → D.HasTheta th Φ →
    ∃ M : (L →+* ℂ) → ℝ, (∀ σ, 0 < M σ) ∧ D.SupLe th M ∧
      mean L (fun σ => Real.log (M σ)) ≤ Φ + C * D.g * Real.log (2 + D.g + Φ) := by
  obtain ⟨C₀, hC₀, hN⟩ := GlobalTheory.T.theta_function_even_bound
  obtain ⟨C, hC, hW⟩ := WeakMatrixArithmetic.intersectionNumber_baseChange C₀ hC₀
  obtain ⟨C', hC', hF⟩ := final_bound C₀ C hC₀ hC
  refine ⟨C', hC', ?_⟩
  intro E _ _ _ H L _ _ D th Φ hg hΦ hth
  obtain ⟨b, hb, hmean⟩ := hth
  have hfr := GlobalTheory.T.theta_function_archimedean_frame E H L D
  have hun := GlobalTheory.T.theta_multiplier_quadratic_character E H L D
  have hdata : ∀ (σ : L →+* ℂ) (a : D.Frame σ), ∃ (θ : (Fin D.g → ℂ) → ℂ) (ρ : ℝ), a.IsFn th θ ∧ 0 < ρ ∧
      ρ ≤ √(2 * D.g) ∧ 0 < b σ ∧ (∀ w, a.nrm 1 θ w ≤ b σ * Real.exp (Ef D.g C₀ ρ)) ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin D.g → ℂ),
        (∀ i, (m : ℂ) • r i ∈ a.u.Λ ∧ θ (r i) ≠ 0) →
        (∀ w : Fin D.g → ℂ, (m : ℂ) • w ∈ a.u.Λ → θ w ≠ 0 → ∃! i, w - r i ∈ a.u.Λ) →
        Nonempty Ix ∧ (Fintype.card Ix : ℝ) * (Real.pi / 96 * (ρ ^ 2)⁻¹ - Ef D.g C₀ ρ) ≤
          ∑ i, -Real.log (a.nrm 1 θ (r i) / b σ) := by
    intro σ a
    obtain ⟨θ, hθ, -⟩ := ((hfr σ).2 a).1 1 th
    have hT := ((hfr σ).2 a).2.1 1 th θ hθ
    have hL := hb σ a θ hθ
    obtain ⟨u1, u2, u3, u4⟩ := hun σ a
    obtain ⟨ρ, h0, h1, h2, h3⟩ := hN a hg u1 u2 u3 u4 θ (b σ) hT hL
    exact ⟨θ, ρ, hθ, h0, h1, hL.1, h2, h3⟩
  choose θ ρ hfn hρ0 hρ1 hbp hsup hev using hdata
  have hfr0 : ∀ σ, Nonempty (D.Frame σ) := fun σ => (hfr σ).1
  let f₀ : ∀ σ, D.Frame σ := fun σ => (hfr0 σ).some
  have hbpos : ∀ σ, 0 < b σ := fun σ => hbp σ (f₀ σ)
  let φ : ℝ → ℝ := fun r => Real.pi / 96 * (r ^ 2)⁻¹ - Ef D.g C₀ r
  have hQ : ∀ f : ∀ σ, D.Frame σ, ∑ σ, φ (ρ σ (f σ)) ≤ ∑ σ, Real.log (b σ) := fun f =>
    tors_mean D th f (fun σ => θ σ (f σ)) (fun σ => hfn σ (f σ)) b (fun σ => φ (ρ σ (f σ))) hbpos
      (fun σ => hev σ (f σ))
  let K₁ : ℝ := 2 * (C₀ * D.g * Real.log (2 * D.g)) + 96 / Real.pi * (D.g : ℝ) ^ 2
  have hφ : ∀ r, 0 < r → Ef D.g C₀ r ≤ φ r + K₁ := fun r hr => Ef_le C₀ hr
  have hφ0 : ∀ r, 0 < r → 0 ≤ φ r + K₁ := fun r hr => (Ef_nonneg hg hC₀ hr).trans (hφ r hr)
  have hbdd : ∀ σ₀, BddAbove (Set.range fun a : D.Frame σ₀ => Ef D.g C₀ (ρ σ₀ a)) := by
    intro σ₀
    classical
    refine ⟨∑ σ, Real.log (b σ) + ∑ _σ : L →+* ℂ, K₁, ?_⟩
    rintro _ ⟨a, rfl⟩
    let f : ∀ σ, D.Frame σ := Function.update f₀ σ₀ a
    have h1 := hQ f
    have h2 : φ (ρ σ₀ (f σ₀)) + K₁ ≤ ∑ σ, (φ (ρ σ (f σ)) + K₁) :=
      Finset.single_le_sum (f := fun σ => φ (ρ σ (f σ)) + K₁) (fun σ _ => hφ0 _ (hρ0 σ (f σ))) (Finset.mem_univ σ₀)
    rw [Finset.sum_add_distrib] at h2
    have h3 : f σ₀ = a := Function.update_self ..
    rw [h3] at h2
    have h4 := hφ _ (hρ0 σ₀ a)
    simp only at h4 ⊢
    linarith
  let e : (L →+* ℂ) → ℝ := fun σ => sSup (Set.range fun a : D.Frame σ => Ef D.g C₀ (ρ σ a))
  have hle : ∀ σ (a : D.Frame σ), Ef D.g C₀ (ρ σ a) ≤ e σ := fun σ a => le_csSup (hbdd σ) ⟨a, rfl⟩
  have hnear : ∀ σ, ∃ a : D.Frame σ, e σ - 1 < Ef D.g C₀ (ρ σ a) := by
    intro σ
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (show e σ - 1 < e σ by linarith)
    exact ⟨a, h⟩
  choose f hf using hnear
  let r : (L →+* ℂ) → ℝ := fun σ => ρ σ (f σ)
  have hr0 : ∀ σ, 0 < r σ := fun σ => hρ0 σ (f σ)
  refine ⟨fun σ => b σ * Real.exp (e σ), fun σ => mul_pos (hbpos σ) (Real.exp_pos _), ?_, ?_⟩
  · intro σ a θ' hθ' w
    obtain ⟨_, -, hu⟩ := ((hfr σ).2 a).1 1 th
    have hth' : θ' = θ σ a := by
      rw [hu θ' hθ', hu _ (hfn σ a)]
    rw [hth']
    refine (hsup σ a w).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle σ a)) (hbpos σ).le
  · haveI : NeZero D.g := ⟨by omega⟩
    haveI : Nonempty (L →+* ℂ) := Fintype.card_pos_iff.1 (by
      rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
    have hm1 : finMean (fun σ => Real.pi / 96 * (r σ ^ 2)⁻¹ -
        ((D.g : ℝ) * Real.log (1 + 1 / r σ) + C₀ * D.g * Real.log (2 * D.g))) ≤ Φ := by
      rw [← mean_eq]
      refine le_trans ?_ hmean
      exact div_le_div_of_nonneg_right (hQ f) (finrank_pos' (L := L)).le
    obtain ⟨w1, -, w3⟩ := hW D.g (L →+* ℂ) r Φ (fun σ => ⟨hr0 σ, hρ1 σ (f σ)⟩) hΦ hm1
    have hnn : 0 ≤ finMean (fun σ => (r σ ^ 2)⁻¹) := by
      rw [← mean_eq]
      exact div_nonneg (Finset.sum_nonneg fun σ _ => by have := hr0 σ; positivity) (finrank_pos' (L := L)).le
    have hA : mean L (fun σ => Real.log (1 + 1 / r σ)) ≤
        Real.log 2 + 1 / 2 * Real.log (1 + C * (Φ + (D.g : ℝ) ^ 2 * Real.log (2 * D.g))) := by
      have h1 : mean L (fun σ => Real.log (1 + 1 / r σ)) ≤ mean L (fun σ => Real.log 2 + Real.posLog (1 / r σ)) :=
        mean_mono fun σ => log_one_add_le _ (by have := hr0 σ; positivity)
      rw [mean_add, mean_const, mean_eq (fun σ => Real.posLog (1 / r σ))] at h1
      have h2 : Real.log (1 + finMean (fun σ => (r σ ^ 2)⁻¹)) ≤
          Real.log (1 + C * (Φ + (D.g : ℝ) ^ 2 * Real.log (2 * D.g))) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlogM : ∀ σ, Real.log (b σ * Real.exp (e σ)) ≤ Real.log (b σ) +
        ((D.g : ℝ) * Real.log (1 + 1 / r σ) + (C₀ * D.g * Real.log (2 * D.g) + 1)) := by
      intro σ
      rw [Real.log_mul (hbpos σ).ne' (Real.exp_pos _).ne', Real.log_exp]
      have := hf σ
      simp only [Ef] at this
      change _ < (D.g : ℝ) * Real.log (1 + 1 / r σ) + _ at this
      linarith
    have hfin := mean_mono hlogM
    rw [mean_add, mean_add, mean_const, mean_mul] at hfin
    have hg0 : (0 : ℝ) ≤ D.g := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hA hg0
    have hbm : mean L (fun σ => Real.log (b σ)) ≤ Φ := hmean
    have := hF D.g Φ hg hΦ
    linarith
end GlobalTheory.CompanionTheory.Ar.Sl.Sup
end
end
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
set_option maxHeartbeats 1000000
theorem solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (Φ : ℝ), 1 ≤ D.g → 0 ≤ Φ → D.HasTheta th Φ → ∃ M : (L →+* ℂ) → ℝ, (∀ σ, 0 < M σ) ∧ D.SupLe th M ∧ mean L (fun σ => Real.log (M σ)) ≤ Φ + C * D.g * Real.log (2 + D.g + Φ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.Sup.mean_log_sup | exact GlobalTheory.CompanionTheory.Ar.Sl.Sup.mean_log_sup | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.Sup.mean_log_sup <;> assumption)
