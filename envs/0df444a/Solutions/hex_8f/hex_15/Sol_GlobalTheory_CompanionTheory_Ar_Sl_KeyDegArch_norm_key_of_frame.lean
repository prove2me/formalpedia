-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyDegArch.norm_key_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:38.38922+00:00
-- url     : https://prove2.me/submissions/d3272832-0f00-4a69-9ab2-3cfa001cc975

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_d2.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreePpData
import Theorems.hex_53.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_isAb_of_isGrpPullback
import Theorems.hex_e4.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_sym_of_cancel
import Theorems.hex_aa.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_exists_pgen_cancel
import Theorems.hex_5e.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_isLieBasis_cast
import Theorems.hex_0e.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valF_eq_valAt__23a11d8ef15f
import Theorems.hex_a9.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_spMap_dualMap_comp
import Theorems.hex_07.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_keyPB_of_keyOver
import Theorems.hex_18.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valAt__appLE_2c87a37a52b8
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_KeyCancel_appLE_eq_iff_stalk
import Theorems.hex_94.hex_2f.Thm_GlobalTheory_KeyPow_appLE_eq_of_stalk
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_7c.hex_a5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__comp_88757af08841
import Theorems.hex_41.hex_2a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_ValAt_valAt__res_9bf5469fe96a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyDegArch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyDegArch
theorem _root_.solution : ∀ κ : GlobalTheory.KeyCl.Rule, GlobalTheory.KeyCl.Funct κ → GlobalTheory.KeyCl.ArchNorm (fun _ => 1) κ → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (x : KeyIn L) (th : D.t.PP.L.Sec) (s : Out.H0 D.t.PP.L 1) (hg : x.P.g = D.g) (v : Fin x.P.g → (epsR (𝓞 L) ⟶ D.t.G)) (e : Fin D.g → D.B.carrier), KeyDeg.SameSec s th → KeyOver (algebraMap (𝓞 L) L) D.t th x v → IsLieBasis v → (∀ i, (v i).left = (D.MB.pt (e (i.cast hg))).left) → ∀ (σ : L →+* ℂ) (a : D.Frame σ) (θ : (Fin D.g → ℂ) → ℂ) (W : Matrix (Fin D.g) (Fin D.g) ℂ) (Fd : Set (Fin D.g → ℂ)), a.IsFn s θ → (∀ i, D.IsVec a (e i) (W i)) → IsAddFundamentalDomain a.u.Λ Fd volume → ‖σ (κ L x : L)‖ * ((∫ w in Fd, a.nrm 1 θ w ^ 2) / (volume Fd).toReal) ^ 4 * ((volume Fd).toReal / (Real.pi ^ D.g * ‖W.det‖ ^ 2)) ^ 2 = (2 * Real.pi) ^ (2 * D.g) := by
  intro κ hF hA E _ _ _ H L _ _ D x th s hg v e hss hov hb hve σ a θ W Fd hθ hW hFd
  obtain ⟨φ₁, he₁, w₁, hc₁, hw₁, hr₁, hs₁, hv₁⟩ := id hov
  have hsp : emb σ = spMap σ ≫ spMap (algebraMap (𝓞 L) L) := by
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hp := hc₁.1
  obtain ⟨ψ, hψ, hψ0⟩ : ∃ ψ : a.A.left ⟶ x.P.A.left, ψ ≫ φ₁ = a.φ ∧ ψ ≫ x.P.A.hom = a.A.hom ≫ spMap σ :=
    ⟨hp.lift a.φ (a.A.hom ≫ spMap σ) (by rw [Category.assoc]; exact a.cart.1.w.trans (congrArg (a.A.hom ≫ ·) hsp)), hp.lift_fst _ _ _, hp.lift_snd _ _ _⟩
  have hc : IsGrpPullback a.A x.P.A (spMap σ) ψ := hc₁.cancel (a.cart.congr hsp hψ.symm) hψ0
  have hM := D.t.PP.isLB
  have hL₂ := pull_isLB hM a.φ
  have g₁ := (isGen_iff w₁).1 hw₁
  obtain ⟨w', gw'⟩ := exists_pgen_cancel hψ hM x.P.isLB w₁ g₁
  have hab := isAb_of_isGrpPullback hc x.P.isAb
  haveI : IsCommMonObj a.A := hab.comm
  have hsm : SmoothOfRelativeDimension D.g a.A.hom := by
    have h₀ := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hc.1 x.P.smoothDim
    rwa [hg] at h₀
  have he₂ : eSec a.A ≫ a.φ = emb σ ≫ eSec D.t.G := GlobalTheory.PolBaseChange.eSec_comm a.cart
  let r₂ := rigPullOf a.φ (emb σ) he₂ D.t.PP.L D.t.PP.rig
  have hr₂ : r₂.IsGen := Out.LBxP.isGen_pullAlong D.t.PP.L a.φ (emb σ) (fun _ : PUnit => eSec D.t.G) (fun _ => 1)
    (fun _ => eSec a.A) (fun _ => he₂) D.t.PP.rig D.t.PP.rigGen
  have hsym := sym_of_cancel hc hψ hM x.P.isLB g₁ x.P.sym
  have hamp := relAmple_pull hc.1 x.P.isLB hL₂ gw' ⊤ (isAffineOpen_top _) (fun _ => trivial) x.P.ample
  have hk := kTriv_pull hc x.P.isLB hL₂ gw' x.P.ktriv
  let P' : Out.PolAV (Sp ℂ) :=
    { A := a.A, isAb := hab, g := D.g, smoothDim := hsm, L := D.t.PP.L.pull a.φ, isLB := hL₂, rigid := ⟨r₂, hr₂⟩,
      sym := hsym, ample := hamp, ktriv := hk }
  have gid := (isGen_iff _).1 (idIso_isGen hL₂)
  obtain ⟨th', hth'⟩ := sec_pull_down (L := D.t.PP.L) (F := a.φ) (w := idIso _) gid hM hL₂ th
  have hthe : ∀ (j : D.t.PP.L.ι) (y : a.A.left), a.φ y ∈ D.t.PP.L.U j →
      gs a.φ y _ (th.f j) = gs (𝟙 _) y _ (th'.f fun _ => j) := fun j y hj => by
    have h := hth' _ (𝟙 _) y j (fun _ => j) hj (mem_pull.2 hj)
    rw [Category.id_comp] at h
    refine h.trans ?_
    have : gw (idIso (D.t.PP.L.pull a.φ)) (𝟙 _) y j (fun _ => j) = 1 := gm_self hL₂ (𝟙 _) y (mem_pull.2 hj)
    rw [this, Units.val_one, _root_.one_mul]
  have hne : ∀ p : Sp ℂ, ∃ y : P'.A.left, P'.A.hom y = p ∧ y ∈ Out.nonzeroLocus th' := by
    intro p
    obtain ⟨z, hz, hz'⟩ := x.th_ne (spMap σ p)
    obtain ⟨y, rfl, hy⟩ := Scheme.exists_preimage_of_isPullback hc.1 z p hz
    obtain ⟨k, hk', u⟩ := (mem_nonzeroLocus _ _).1 hz'
    obtain ⟨j, hj⟩ := exists_chart hM (a.φ y)
    have hj' : φ₁ (ψ y) ∈ D.t.PP.L.U j := by
      rw [← hψ] at hj
      exact hj
    have a₁ := (KeyCancel.appLE_eq_iff_stalk w₁ th x.th).1 hs₁ _ ψ y j k hj' hk'
    have u₁ : IsUnit (gs ψ y _ (x.th.f k)) := by rw [gs_stalkMap ψ y _ hk']; exact u.map _
    have u₂ : IsUnit (gs a.φ y _ (th.f j)) := by rw [← hψ, a₁]; exact (Units.isUnit _).mul u₁
    refine ⟨y, hy, (mem_nonzeroLocus _ _).2 ⟨fun _ => j, mem_pull.2 hj, ?_⟩⟩
    rw [← hthe j y hj]
    exact u₂
  have hvv : ∀ i : Fin D.g, ∃ v' : epsR ℂ ⟶ a.A,
      v'.left ≫ a.φ = spMap (dualMap (σ.comp (algebraMap (𝓞 L) L))) ≫ (D.MB.pt (e i)).left ∧ a.u.IsDiff (W i) v' := by
    intro i
    obtain ⟨v₀, hl, v', h1, h2⟩ := hW i
    refine ⟨v', h1.trans ?_, h2⟩
    rw [LieModel.Lifts, Category.comp_id] at hl
    exact hl
  choose v' hv'1 hv'2 using hvv
  have hv' : ∀ j : Fin x.P.g, (v' (j.cast hg)).left ≫ ψ = spMap (Chart.dualMapR σ) ≫ (x.v j).left := by
    intro j
    apply hp.hom_ext
    · rw [Category.assoc, hψ, hv'1, Category.assoc, hv₁, hve j, spMap_dualMap_comp, Category.assoc]
    · rw [Category.assoc, hψ0, ← Category.assoc, Over.w, Category.assoc, Over.w]
      show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext a <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  have := x.P.isAb.smooth
  have hbasis : IsLieBasis v' := isLieBasis_cast hg v' (Chart.isLieBasis_baseChange σ hc x.basis hv')
  have hpos : 1 ≤ D.g := hg ▸ x.g_pos
  let x' : KeyIn ℂ := ⟨P', hpos, r₂, hr₂, th', hne, v', hbasis⟩
  have hg' : x'.P.g = x.P.g := hg.symm
  have hO : KeyOver (σ.comp (algebraMap (𝓞 L) L)) D.t th x' (fun i => v (i.cast hg')) := by
    refine ⟨a.φ, he₂, idIso _, a.cart, idIso_isGen hL₂, fun p => hr₂ p.1 p.2,
      KeyPow.appLE_eq_of_stalk _ th th' (hth' _ (𝟙 _)), fun i => (hv'1 i).trans ?_⟩
    rw [hve]
    rfl
  have hPB : KeyPB x' x σ := keyPB_of_keyOver _ σ D.t th x x' v _ hg' (fun _ => rfl) hov hO
  have hκ : (κ ℂ x' : ℂ) = σ (κ L x : L) := hF L ℂ σ x x' hPB
  have ex0 : (a.u.ex 0).left = eSec a.A := by
    have h₀ : a.u.ex 0 = 1 := by
      have h := a.u.ex_add 0 0
      rw [add_zero] at h
      exact mul_eq_left.1 h.symm
    have e₁ : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ a.A) = η[a.A] := by rw [Hom.one_def]; simp
    rw [h₀, e₁]
    rfl
  have hRig : a.u.IsRig x'.rig := by
    intro j hj
    have hle := rigPull_le a.φ (emb σ) he₂ D.t.PP.L j
    have h₀ : ⊤ ≤ ((a.u.ex 0).left ≫ a.φ) ⁻¹ᵁ D.t.PP.L.U (j PUnit.unit PUnit.unit) := by
      rw [ex0]
      intro p hp
      exact Set.mem_iInter.1 (Set.mem_iInter.1 (hj hp) PUnit.unit) PUnit.unit
    refine (a.rig (j PUnit.unit PUnit.unit) h₀).trans ?_
    have h₁ : ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ ((D.t.PP.L.pull a.φ).pull (eSec a.A)).U j := hj
    rw [valF_eq_valAt']
    refine Eq.trans ?_ (TB.ValAt.valAt'_res (𝟙 (Sp ℂ)) hle h₁ _).symm
    refine Eq.trans ?_ (PullbackSections.valAt'_comp (𝟙 (Sp ℂ)) (emb σ) _ _).symm
    rw [Category.id_comp]
    rfl
  have hFn : a.u.IsFn x'.th θ := by
    intro i z hz
    have hz' : ⊤ ≤ a.pt z ⁻¹ᵁ D.t.PP.L.U (i PUnit.unit) := fun p hp =>
      (mem_pull (F := a.φ) (x := (a.u.ex z).left p)).1 (hz hp)
    have h := hθ (i PUnit.unit) z hz'
    rw [pow_one] at h
    refine Eq.trans ?_ h
    have hle : (D.t.PP.L.pull a.φ).U i ≤ a.φ ⁻¹ᵁ D.t.PP.L.U (i PUnit.unit) := fun y hy => mem_pull.1 hy
    have e₁ : th'.f i = (a.φ.appLE _ _ hle).hom (th.f (i PUnit.unit)) := fn_ext fun y hy => by
      refine ((hthe _ y (hle hy)).symm).trans ?_
      have h₂ := gs_appLE a.φ _ _ hle (𝟙 _) y hy (th.f (i PUnit.unit))
      rw [Category.id_comp] at h₂
      exact h₂.symm
    show valAt' (a.u.ex z).left _ (th'.f i) = _
    rw [e₁, valAt'_appLE _ _ _ _ hle hz, valF_eq_valAt', hss (i PUnit.unit)]
    exact TB.ValAt.valAt'_res _ _ hz' _
  have key := hA x' a.u a.Hm W a.χ θ Fd _ _ a.ah hRig hFn hv'2 hFd rfl rfl
  have hint : (∫ w in Fd, a.nrm 1 θ w ^ 2) =
      ∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (z ⬝ᵥ a.Hm.mulVec (star z)).re) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show (‖θ w‖ * Real.exp (-(Real.pi * ((1 : ℕ) : ℝ) / 2) * (a.herm w w).re)) ^ 2 = _
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    simp only [ArchFrame.herm]
    push_cast
    ring
  beta_reduce at key
  simp only [_root_.mul_one] at key
  rw [hκ] at key
  rw [hint]
  exact key
end GlobalTheory.CompanionTheory.Ar.Sl.KeyDegArch
