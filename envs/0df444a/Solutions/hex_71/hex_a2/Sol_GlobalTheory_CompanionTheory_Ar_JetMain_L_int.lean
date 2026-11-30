-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.JetMain.L_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:03:56.838786+00:00
-- url     : https://prove2.me/submissions/1d69bd78-ee6e-4eec-83c7-bc5a1e85df36

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_29.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationHolUnifTangentStatement
import Definitions.hex_69.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IteratedDerivativeFactorStatement
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlapStatement
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasis
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_ev_resU
import Theorems.hex_09.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_ev_g
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_res_res
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_25.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_res_res
import Theorems.hex_de.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_bmap_spMap
import Theorems.hex_d6.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_comp
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_congr
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_top_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b6.hex_64.Thm_GlobalTheory_T_section_ratio_overlap
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b9.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_ev_congr
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.JetMain
open Filter
namespace GlobalTheory.CompanionTheory.Ar.JetMain
theorem _root_.solution : ∀ (R K A : Type) [CommRing R] [Field K] [CommRing A] [IsLocalRing A] [Algebra R K] [Algebra R A] [Algebra A K] [IsScalarTower R A K] (G : Over (Sp R)) [GrpObj G] (P : RigLB G) (v₀ : epsAt (𝟙 (Sp R)) ⟶ G) (hv₀ : IsTanAt G (𝟙 (Sp R)) v₀) (n r : ℕ) (s : Fin r → Out.H0 P.L n) (i₀ : P.L.ι) (V : G.left.Opens) (hV : IsAffineOpen V) (hle : V ≤ LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₀)) (h₀ : ⊤ ≤ (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) ⁻¹ᵁ V) (hr : ⊤ ≤ (spMap (algebraMap R K)) ⁻¹ᵁ (P.L.pull (eSec G)).U (fun _ => i₀)) (i : ℕ) (c : Fin r → R), (∀ k < i, ∑ j, algebraMap R K (c j) * ev (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) V h₀ ((der v₀ hv₀ hV)^[k] ((G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) = 0) → ∃ b : A, algebraMap A K b * ev (spMap (algebraMap R K)) _ hr (P.rig.s fun _ => i₀).val ^ n = ∑ j, algebraMap R K (c j) * ev (spMap (algebraMap R K) ≫ (eSec G : Sp R ⟶ G.left)) V h₀ ((der v₀ hv₀ hV)^[i] ((G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) := by
  intro R K A _ _ _ _ _ _ _ _ G _ P v₀ hv₀ n r s i₀ V hV hle h₀ hr i c hvan
  have hfac : spMap (algebraMap R K) = spMap (algebraMap A K) ≫ spMap (algebraMap R A) := by
    simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact IsScalarTower.algebraMap_eq R A K
  let e : Sp R ⟶ G.left := eSec G
  let ym : Sp A ⟶ G.left := spMap (algebraMap R A) ≫ e
  let y : Sp K ⟶ G.left := spMap (algebraMap R K) ≫ e
  have hy : y = spMap (algebraMap A K) ≫ ym := by
    show spMap (algebraMap R K) ≫ e = _
    rw [hfac, Category.assoc]
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, ym (IsLocalRing.closedPoint A) ∈ P.L.U i₁ := by
    have h : ym (IsLocalRing.closedPoint A) ∈ (⨆ i, P.L.U i) := by rw [P.isLB.cover]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 h
  have hm1 : ym (IsLocalRing.closedPoint A) ∈ LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₁) :=
    Set.mem_iInter.2 fun _ => hi₁
  obtain ⟨V₁, hV₁, hmV₁, hsub⟩ := exists_isAffineOpen_mem_and_subset hm1
  have hle1 : V₁ ≤ LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₁) := hsub
  have t1A : ⊤ ≤ ym ⁻¹ᵁ V₁ := fun p _ =>
    ((IsLocalRing.specializes_closedPoint p).map ym.continuous).mem_open V₁.isOpen hmV₁
  have t₁ : ⊤ ≤ y ⁻¹ᵁ V₁ := by
    rw [hy]; exact top_comp _ _ _ t1A
  have t : ⊤ ≤ y ⁻¹ᵁ (V ⊓ V₁) := fun p hp => ⟨h₀ hp, t₁ hp⟩
  have leW : V ⊓ V₁ ≤ LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₀) ⊓
      LB.wchart P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => i₁) := inf_le_inf hle hle1
  let gL := (LB.LinComb P.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => (n : ℤ))).g (fun _ => i₀) (fun _ => i₁)
  let uu : Γ(G.left, V ⊓ V₁) := (res leW gL).val
  have huu : ev y _ t uu ≠ 0 := ((Units.isUnit (res leW gL)).map (ev y _ t)).ne_zero
  have hcompat : ∀ j, (G.left.presheaf.map (homOfLE (inf_le_left : V ⊓ V₁ ≤ V)).op).hom
      ((G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀)) =
      uu * (G.left.presheaf.map (homOfLE (inf_le_right : V ⊓ V₁ ≤ V₁)).op).hom
        ((G.left.presheaf.map (homOfLE hle1).op).hom ((s j).f fun _ => i₁)) := by
    intro j
    have h := congrArg (G.left.presheaf.map (homOfLE leW).op).hom ((s j).compat (fun _ => i₀) (fun _ => i₁))
    refine (res_res (X := G.left) (inf_le_left : V ⊓ V₁ ≤ V) hle ((s j).f fun _ => i₀)).trans ?_
    refine Eq.trans ?_ (congrArg (uu * ·)
      (res_res (X := G.left) (inf_le_right : V ⊓ V₁ ≤ V₁) hle1 ((s j).f fun _ => i₁)).symm)
    refine (res_res leW inf_le_left _).symm.trans (h.trans ?_)
    refine (map_mul (G.left.presheaf.map (homOfLE leW).op).hom _ _).trans ?_
    exact congrArg (uu * ·) (res_res leW inf_le_right _)
  have hb : bmap (y ≫ G.hom) = algebraMap R K := by
    have h1 : y ≫ G.hom = spMap (algebraMap R K) := by
      show (spMap (algebraMap R K) ≫ e) ≫ G.hom = _
      have : e ≫ G.hom = 𝟙 _ := Over.w η[G]
      rw [Category.assoc, this, Category.comp_id]
    rw [h1, bmap_spMap]
  have key := GlobalTheory.T.section_ratio_overlap R K G v₀ hv₀ y V V₁ hV hV₁ h₀ t₁ t r _ _ uu huu hcompat i c (by
    simpa only [hb] using hvan)
  simp only [hb] at key

  have hr1 : ⊤ ≤ (spMap (algebraMap R K)) ⁻¹ᵁ (P.L.pull (eSec G)).U (fun _ => i₁) := fun p hp =>
    Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (hle1 (t₁ hp)) 0
  have hr1A : ⊤ ≤ (spMap (algebraMap R A)) ⁻¹ᵁ (P.L.pull (eSec G)).U (fun _ => i₁) := fun p hp =>
    Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (hle1 (t1A hp)) 0
  have hU : ⊤ ≤ y ⁻¹ᵁ (P.L.U i₀ ⊓ P.L.U i₁) := fun p hp =>
    ⟨Set.mem_iInter.1 (hle (h₀ hp)) 0, Set.mem_iInter.1 (hle1 (t₁ hp)) 0⟩
  have hover : ⊤ ≤ (spMap (algebraMap R K)) ⁻¹ᵁ
      ((P.L.pull (eSec G)).U (fun _ => i₀) ⊓ (P.L.pull (eSec G)).U (fun _ => i₁)) := fun p hp => ⟨hr hp, hr1 hp⟩
  have hgen := congrArg Units.val (P.rigGen (fun _ => i₀) (fun _ => i₁))
  have hγ := congrArg Units.val (ev_g P.L (fun _ : PUnit => eSec G) (fun _ => 1) (fun _ => i₀) (fun _ => i₁)
    (spMap (algebraMap R K)) hover (fun _ => hU))
  have hu := congrArg Units.val (ev_g P.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (n : ℤ)) (fun _ => i₀) (fun _ => i₁)
    y (fun p hp => leW (t hp)) (fun _ => by rw [Category.comp_id]; exact hU))
  have hr0 : ev (spMap (algebraMap R K)) _ hr (P.rig.s fun _ => i₀).val =
      ev (spMap (algebraMap R K)) _ hover ((P.L.pull (eSec G)).g (fun _ => i₀) (fun _ => i₁)).val *
        ev (spMap (algebraMap R K)) _ hr1 (P.rig.s fun _ => i₁).val := by
    refine (ev_resU _ inf_le_left hr hover _).symm.trans ?_
    refine (congrArg (ev _ _ hover) hgen).trans ?_
    refine (map_mul (ev _ _ hover) _ _).trans ?_
    exact congrArg (_ * ·) (ev_resU _ inf_le_right hr1 hover _)
  simp only [Fintype.prod_unique, zpow_one, zpow_natCast, Units.val_pow_eq_pow_val] at hγ hu
  have hγ' : ev (spMap (algebraMap R K)) _ hover ((P.L.pull (eSec G)).g (fun _ => i₀) (fun _ => i₁)).val =
      ev y _ hU (P.L.g i₀ i₁).val := hγ
  have huu' : ev y _ t uu = ev y _ hU (P.L.g i₀ i₁).val ^ n := by
    refine (ev_resU y leW (fun p hp => leW (t hp)) t gL).trans ?_
    refine Eq.trans hu ?_
    exact congrArg (· ^ n) (congrFun (congrArg DFunLike.coe (ev_congr (Category.comp_id y) _ _ hU)) _)
  let a : A := ∑ j, algebraMap R A (c j) * ev ym V₁ t1A ((der v₀ hv₀ hV₁)^[i]
    ((G.left.presheaf.map (homOfLE hle1).op).hom ((s j).f fun _ => i₁)))
  have ha : algebraMap A K a = ∑ j, algebraMap R K (c j) * ev y V₁ t₁ ((der v₀ hv₀ hV₁)^[i]
      ((G.left.presheaf.map (homOfLE hle1).op).hom ((s j).f fun _ => i₁))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply R A K]
    congr 1
    have hcomp : ⊤ ≤ (spMap (algebraMap A K) ≫ ym) ⁻¹ᵁ V₁ := top_comp _ _ _ t1A
    exact (ev_comp (algebraMap A K) ym V₁ t1A hcomp _).symm.trans
      (congrFun (congrArg DFunLike.coe (ev_congr hy.symm V₁ hcomp t₁)) _)
  obtain ⟨ru, hru⟩ : IsUnit (ev (spMap (algebraMap R A)) _ hr1A (P.rig.s fun _ => i₁).val) :=
    (Units.isUnit _).map (ev (spMap (algebraMap R A)) _ hr1A)
  have hr1K : ev (spMap (algebraMap R K)) _ hr1 (P.rig.s fun _ => i₁).val = algebraMap A K ru := by
    rw [hru]
    have hcomp : ⊤ ≤ (spMap (algebraMap A K) ≫ spMap (algebraMap R A)) ⁻¹ᵁ (P.L.pull (eSec G)).U (fun _ => i₁) :=
      top_comp _ _ _ hr1A
    exact (congrFun (congrArg DFunLike.coe (ev_congr hfac _ hr1 hcomp)) _).trans (ev_comp _ _ _ hr1A hcomp _)
  refine ⟨a * ((ru⁻¹ : Aˣ) : A) ^ n, ?_⟩
  have hxw : algebraMap A K ((ru⁻¹ : Aˣ) : A) * algebraMap A K ru = 1 := by
    rw [← map_mul]; simp
  have hxw' : algebraMap A K ((ru⁻¹ : Aˣ) : A) ^ n * algebraMap A K ru ^ n = 1 := by
    rw [← mul_pow, hxw, one_pow]
  refine Eq.trans ?_ key.symm
  rw [hr0, hγ', hr1K, huu', ← ha, map_mul, map_pow, mul_pow]
  linear_combination (algebraMap A K a * ev y _ hU (P.L.g i₀ i₁).val ^ n) * hxw'
end GlobalTheory.CompanionTheory.Ar.JetMain
