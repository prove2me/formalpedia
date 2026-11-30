-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.JetMain.jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:57.383735+00:00
-- url     : https://prove2.me/submissions/a8eda28c-58f1-4c5f-b35b-b04644069297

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
import Theorems.hex_fd.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_L_an
import Theorems.hex_71.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_L_int
import Theorems.hex_aa.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_int_of_loc
import Theorems.hex_ae.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_top_of_closed
import Theorems.hex_8f.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_pt_zero
import Theorems.hex_09.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_JetMain_valF_eq
import Theorems.hex_9e.hex_0c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_JetMain_valAt__eq_c659965a9590
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_de.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_bmap_spMap
import Theorems.hex_d6.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_comp
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_congr
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_res
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_top_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fa.hex_d1.Thm_GlobalTheory_T_iterated_derivative_factor
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b9.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_ev_congr
import Theorems.hex_17.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ev_res
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (x : D.B.carrier) (n r : ℕ) (s : Fin r → Out.H0 D.t.PP.L n), ∃ J : ℕ → Fin r → L, (∀ (i : ℕ) (c : Fin r → 𝓞 L), (∀ k < i, ∑ j, (c j : L) * J k j = 0) → IsIntegral ℤ (∑ j, (c j : L) * J i j)) ∧ ∀ (σ : L →+* ℂ) (a : D.Frame σ) (f : Fin r → (Fin D.g → ℂ) → ℂ) (v : Fin D.g → ℂ), (∀ j, a.IsFn (s j) (f j)) → D.IsVec a x v → ∀ (i : ℕ) (c : Fin r → ℂ), ((∀ k < i, ∑ j, c j * σ (J k j) = 0) ↔ ∀ k < i, iteratedDeriv k (fun τ : ℂ => ∑ j, c j * f j (τ • v)) 0 = 0) ∧ ((∀ k < i, ∑ j, c j * σ (J k j) = 0) → ∑ j, c j * σ (J i j) = iteratedDeriv i (fun τ : ℂ => ∑ j, c j * f j (τ • v)) 0) := by
  intro E _ _ _ H L _ _ D x n r s
  have hv₀ : IsTanAt D.t.G (𝟙 (Sp (𝓞 L))) (D.MB.pt x) := D.MB.tan x
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left))
      (IsLocalRing.closedPoint L) ∈ D.t.PP.L.U i₀ := by
    have h : (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) (IsLocalRing.closedPoint L) ∈
        (⨆ i, D.t.PP.L.U i) := by rw [D.t.PP.isLB.cover]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 h
  have hm : (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) (IsLocalRing.closedPoint L) ∈
      LB.wchart D.t.PP.L (fun _ : Fin 1 => 𝟙 D.t.G.left) (fun _ => i₀) := Set.mem_iInter.2 fun _ => hi₀
  obtain ⟨V, hV, hmV, hsub⟩ := exists_isAffineOpen_mem_and_subset hm
  have hle : V ≤ LB.wchart D.t.PP.L (fun _ : Fin 1 => 𝟙 D.t.G.left) (fun _ => i₀) := hsub
  have h₀ : ⊤ ≤ (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) ⁻¹ᵁ V := top_of_closed _ _ hmV
  have hr : ⊤ ≤ (spMap (algebraMap (𝓞 L) L)) ⁻¹ᵁ (D.t.PP.L.pull (eSec D.t.G)).U (fun _ => i₀) := fun p hp =>
    Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (hle (h₀ hp)) 0
  have hr0 : ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val ≠ 0 :=
    ((Units.isUnit _).map (ev (spMap (algebraMap (𝓞 L) L)) _ hr)).ne_zero
  refine ⟨fun k j => ev (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) V h₀
      ((der (D.MB.pt x) hv₀ hV)^[k] ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) /
      ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val ^ n, ?_, ?_⟩
  · intro i c hvan
    refine int_of_loc L _ fun v => ?_
    haveI : IsLocalRing (Localization.subalgebra.ofField L v.asIdeal.primeCompl
        v.asIdeal.primeCompl_le_nonZeroDivisors) :=
      IsLocalization.AtPrime.isLocalRing _ v.asIdeal
    obtain ⟨b, hb⟩ := L_int (𝓞 L) L (Localization.subalgebra.ofField L v.asIdeal.primeCompl
        v.asIdeal.primeCompl_le_nonZeroDivisors) D.t.G D.t.PP (D.MB.pt x) hv₀ n r s i₀ V hV hle h₀ hr i c (fun k hk => by
      have h := hvan k hk
      simp only [mul_div_assoc', ← Finset.sum_div] at h
      exact (div_eq_zero_iff.1 h).resolve_right (pow_ne_zero _ hr0))
    have hx : ∑ j, ((c j : 𝓞 L) : L) * (ev (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) V h₀
        ((der (D.MB.pt x) hv₀ hV)^[i] ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) /
        ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val ^ n) = (b : L) := by
      simp only [mul_div_assoc', ← Finset.sum_div]
      rw [div_eq_iff (pow_ne_zero _ hr0)]
      exact hb.symm
    rw [hx]
    exact b.2
  · intro σ a f v hf hvec i c
    obtain ⟨vv, hlift, v', hv'1, hv'2⟩ := hvec
    have hl : v'.left ≫ a.φ = spMap (dualMap (bmap (emb σ))) ≫ (D.MB.pt x).left := by
      have h1 : vv.left ≫ 𝟙 D.t.G.left = _ := hlift
      rw [Category.comp_id] at h1
      rw [hv'1, h1, bmap_spMap]
    have hemb : emb σ = spMap σ ≫ spMap (algebraMap (𝓞 L) L) := by
      simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have pt0 : (a.u.ex 0).left ≫ a.φ =
        spMap σ ≫ spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left) := by
      refine (pt_zero a).trans ?_
      rw [hemb, Category.assoc]
    have h0 : ⊤ ≤ ((a.u.ex 0).left ≫ a.φ) ⁻¹ᵁ V := by
      rw [pt0]; exact top_comp σ _ V h₀
    have AN := fun j => L_an (𝓞 L) D.t.G a.A (emb σ) a.φ a.cart D.g _ a.u (D.MB.pt x) hv₀ v v' hl hv'2 V hV
      ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀)) h0
    have hval : ∀ (k : ℕ) (j : Fin r), iteratedDeriv k (fun τ : ℂ => valAt' ((a.u.ex (τ • v)).left ≫ a.φ) V
        ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) 0 =
        σ (ev (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) V h₀
          ((der (D.MB.pt x) hv₀ hV)^[k] ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀)))) := by
      intro k j
      rw [(AN j).2 k, valAt'_eq _ _ h0]
      have hc : ⊤ ≤ (spMap σ ≫ spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) ⁻¹ᵁ V :=
        top_comp σ _ V h₀
      exact (congrFun (congrArg DFunLike.coe (ev_congr pt0 V h0 hc)) _).trans (ev_comp σ _ V h₀ hc _)
    let Z : Set (Fin D.g → ℂ) := {w | ⊤ ≤ ((a.u.ex w).left ≫ a.φ) ⁻¹ᵁ V}
    have hZo : IsOpen Z := (a.u.hol (a.φ ⁻¹ᵁ V) (a.φ.app V 0)).1
    have hcont : Continuous (fun τ : ℂ => τ • v) := continuous_id.smul continuous_const
    have hZ' : IsOpen ((fun τ : ℂ => τ • v) ⁻¹' Z) := hZo.preimage hcont
    have h00 : (0 : ℂ) ∈ (fun τ : ℂ => τ • v) ⁻¹' Z := by
      show (0 : ℂ) • v ∈ Z
      rw [zero_smul]; exact h0
    have hZU : ∀ w ∈ Z, ⊤ ≤ (a.u.ex w).left ⁻¹ᵁ (D.t.PP.L.pull a.φ).U (fun _ => i₀) := fun w hw p hp =>
      Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (hle (hw hp)) 0
    have hfrd : DifferentiableOn ℂ (fun τ : ℂ => a.u.fr (fun _ => i₀) (τ • v)) ((fun τ : ℂ => τ • v) ⁻¹' Z) := by
      refine DifferentiableOn.comp (t := {w | ⊤ ≤ (a.u.ex w).left ⁻¹ᵁ (D.t.PP.L.pull a.φ).U (fun _ => i₀)})
        (a.u.fr_hol _) ?_ (fun τ hτ => hZU _ hτ)
      exact (differentiable_id.smul_const v).differentiableOn
    have hFan : AnalyticAt ℂ (fun τ : ℂ => a.u.fr (fun _ => i₀) (τ • v) ^ n) 0 :=
      DifferentiableOn.analyticAt (s := (fun τ : ℂ => τ • v) ⁻¹' Z) (hfrd.pow n) (hZ'.mem_nhds h00)
    have hF0 : a.u.fr (fun _ => i₀) ((0 : ℂ) • v) ^ n =
        σ (ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val) ^ n := by
      have hU0 : ⊤ ≤ ((a.u.ex 0).left ≫ a.φ) ⁻¹ᵁ D.t.PP.L.U i₀ := fun p hp =>
        Set.mem_iInter.1 (hle (h0 hp)) 0
      have hrig := a.rig i₀ hU0
      have hc : ⊤ ≤ (spMap σ ≫ spMap (algebraMap (𝓞 L) L)) ⁻¹ᵁ (D.t.PP.L.pull (eSec D.t.G)).U (fun _ => i₀) :=
        top_comp σ _ _ hr
      have hc' : ⊤ ≤ (emb σ) ⁻¹ᵁ (D.t.PP.L.pull (eSec D.t.G)).U (fun _ => i₀) := by
        rw [hemb]; exact hc
      rw [valF_eq _ _ hc'] at hrig
      rw [zero_smul, hrig]
      exact congrArg (· ^ n) ((congrFun (congrArg DFunLike.coe (ev_congr hemb _ hc' hc)) _).trans
        (ev_comp σ _ _ hr hc _))
    have hσr : σ (ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val) ^ n ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero σ).2 hr0)
    have hev : ∀ᶠ τ in 𝓝 (0 : ℂ), ∑ j, c j * (fun τ : ℂ => valAt' ((a.u.ex (τ • v)).left ≫ a.φ) V
        ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) τ =
        (fun τ : ℂ => ∑ j, c j * f j (τ • v)) τ * (fun τ : ℂ => a.u.fr (fun _ => i₀) (τ • v) ^ n) τ := by
      filter_upwards [hZ'.mem_nhds h00] with τ hτ
      have hτ' : ⊤ ≤ ((a.u.ex (τ • v)).left ≫ a.φ) ⁻¹ᵁ V := hτ
      simp only [Finset.sum_mul, _root_.mul_assoc]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hW : ⊤ ≤ ((a.u.ex (τ • v)).left ≫ a.φ) ⁻¹ᵁ
          LB.wchart D.t.PP.L (fun _ : Fin 1 => 𝟙 D.t.G.left) (fun _ => i₀) := fun p hp => hle (hτ' hp)
      have hU : ⊤ ≤ a.pt (τ • v) ⁻¹ᵁ D.t.PP.L.U i₀ := fun p hp => Set.mem_iInter.1 (hW hp) 0
      rw [valAt'_eq _ _ hτ']
      refine (ev_res _ hle hW hτ' _).trans ?_
      refine (valF_eq _ _ hW _).symm.trans ?_
      exact hf j i₀ (τ • v) hU
    have key := GlobalTheory.T.iterated_derivative_factor r _ c _ _ (fun j => (AN j).1) hFan (by rw [hF0]; exact hσr) hev i
    have hJ : ∀ k : ℕ, ∑ j, c j * σ (ev (spMap (algebraMap (𝓞 L) L) ≫ (eSec D.t.G : Sp (𝓞 L) ⟶ D.t.G.left)) V h₀
        ((der (D.MB.pt x) hv₀ hV)^[k] ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) /
        ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val ^ n) =
        (∑ j, c j * iteratedDeriv k (fun τ : ℂ => valAt' ((a.u.ex (τ • v)).left ≫ a.φ) V
          ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) 0) /
          σ (ev (spMap (algebraMap (𝓞 L) L)) _ hr (D.t.PP.rig.s fun _ => i₀).val) ^ n := by
      intro k
      simp only [hval, map_div₀, map_pow, mul_div_assoc', Finset.sum_div]
    simp only [hJ]
    rw [hF0] at key
    constructor
    · rw [← key.1]
      refine forall₂_congr fun k _ => ?_
      rw [div_eq_zero_iff, or_iff_left hσr]
    · intro h
      have h' : ∀ k < i, ∑ j, c j * iteratedDeriv k (fun τ : ℂ => valAt' ((a.u.ex (τ • v)).left ≫ a.φ) V
          ((D.t.G.left.presheaf.map (homOfLE hle).op).hom ((s j).f fun _ => i₀))) 0 = 0 := fun k hk =>
        (div_eq_zero_iff.1 (h k hk)).resolve_right hσr
      rw [key.2 h', mul_div_cancel_left₀ _ hσr]
end GlobalTheory.CompanionTheory.Ar.JetMain
