-- Prove2me | solution 1 for GlobalTheory.T.torsion_value_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:31:45.666521+00:00
-- url     : https://prove2.me/submissions/7a6ba307-0233-4e0a-8dc9-6cd48e49ec87

import Mathlib
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Theorems.hex_3e.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_exists_pullAll
import Theorems.hex_a9.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_frame
import Theorems.hex_28.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_injective_of_charZero
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_integral_of_places
import Theorems.hex_12.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_mem_range_of_val
import Theorems.hex_db.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_polAt_generic
import Theorems.hex_f2.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_torsVal_map
import Theorems.hex_75.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_valuation_le_one_of_isIntegral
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
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_ThetaDvr_thetaNZ_of_polAt
import Theorems.hex_b9.hex_ad.Thm_GlobalTheory_TorsionIso_exists_tors_closed
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_9a.hex_45.Thm_GlobalTheory_exists_cdvr_completion_integral_iff
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_uniformisation_dvr_unconditional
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
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP th y N T → IsIntegral ℤ T := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | exact GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.IntTors.integral_torsVal <;> assumption)
