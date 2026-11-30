-- Prove2me | solution 1 for GlobalTheory.ZH.FrameNorm.exists_pos_isGreatest_norm_mulVec_on_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:05.038505+00:00
-- url     : https://prove2.me/submissions/8edc4fb1-0abf-435a-9641-9a388430a30f

import Mathlib
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
import Definitions.hex_b3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitWeightZeroIntegralCoordsStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fe.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPosIsGreatestNormMulVecOnKer
import Theorems.hex_99.hex_ea.Thm_GlobalTheory_ZH_FrameNorm_pow_comm
import Theorems.hex_f1.hex_62.Thm_GlobalTheory_ZH_FrameNorm_eSec_comm
import Theorems.hex_37.hex_fa.Thm_GlobalTheory_ZH_FrameNorm_comp_pow_left
import Theorems.hex_84.hex_59.Thm_GlobalTheory_ZH_FrameNorm_eSec_pow
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_ZH_FrameNorm_exists_chart_pt
import Theorems.hex_45.hex_ca.Thm_GlobalTheory_ZH_FrameNorm_torsFrame_val
import Theorems.hex_cb.hex_6f.Thm_GlobalTheory_ZH_FrameNorm_isLocalHom_j
import Theorems.hex_1b.hex_e7.Thm_GlobalTheory_ZH_FrameNorm_gPt_j
import Theorems.hex_03.hex_f0.Thm_GlobalTheory_ZH_FrameNorm_spMap_y
import Theorems.hex_30.hex_87.Thm_GlobalTheory_ZH_FrameNorm_four_le
import Theorems.hex_62.hex_6e.Thm_GlobalTheory_ZH_FrameNorm_ev_val
import Theorems.hex_aa.hex_24.Thm_P2M_GlobalTheory_ZH_FrameNorm_alg__d2768437cb9b
import Theorems.hex_de.hex_bd.Thm_P2M_GlobalTheory_ZH_FrameNorm_alg__1096490c8003
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_59.hex_70.Thm_GlobalTheory_GenSpread_lbIso_pull_of_lbIso
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_03.hex_27.Thm_GlobalTheory_T_exists_unit_weightZero_integral_coords
import Theorems.hex_15.hex_1b.Thm_GlobalTheory_ZH_FrameNorm_exists_isoVal
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_ZH_FrameNorm_gen_val
import Theorems.hex_ef.hex_cf.Thm_GlobalTheory_ZH_FrameNorm_le_wchart
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_ZH_FrameNorm_norm_const_gen
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_ZH_FrameNorm_norm_const_sec
import Theorems.hex_e5.hex_70.Thm_GlobalTheory_ZH_FrameNorm_tv_linComb
import Theorems.hex_0f.hex_16.Thm_GlobalTheory_ZH_FrameNorm_val_unit_ne_zero
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_3b.hex_d1.Thm_GlobalTheory_geometricallyIntegral_of_isSemiAbelian
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
open CrdCalc
namespace GlobalTheory.ZH.FrameNorm
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (σ : S.J → (u.H S.N).Sec) (cls : S.J → u.D.toPre.X) (md : Mod p u.j u.G S.g S.N l.q (u.H S.N) σ cls) (b : Matrix S.J S.J (FractionRing u.V)), S.Big → (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → u.Link σ b → ∃ κ : ℝ, 0 < κ ∧ ∀ a ∈ l.yy.ker, IsGreatest (Set.range fun i => ‖(b.map (algebraMap _ (PadicAlgCl p))).mulVec (fun i => y₀ ⟨S.ev a i, S.ev_mem a i⟩) i‖) κ := by
  intro hLL o Ω _ _ _ _ S ρ p _ y₀ u l σ cls md b hbig _ hlink
  have hsm : Smooth u.G.hom := u.U.smooth
  have hsep : IsSeparated u.G.hom := u.U.separated
  have hgi : GeometricallyIntegral u.G.hom :=
    haveI := u.semi
    GlobalTheory.geometricallyIntegral_of_isSemiAbelian u.G
  have hmon := u.U.gen_hom
  let GK := (Over.pullback (jK u.V)).obj u.G
  let τ := algebraMap (FractionRing u.V) (PadicAlgCl p)
  let j : GK.left ⟶ u.G.left := pullback.fst u.G.hom (jK u.V)
  let ψ : GK.left ⟶ ρ.P.A.left := u.U.gen.hom.left ≫ u.φ
  have gj : IsGrpPullback GK u.G (jK u.V) j := isGrpPullback_pullback u.G (jK u.V)
  have gψ : IsGrpPullback GK ρ.P.A (spMap u.yK) ψ :=
    ((isGrpPullback_of_iso u.U.gen).comp u.cart).congr (Category.id_comp _) rfl
  have iso : LBIso (ρ.P.L.pull ψ) (u.U.LG.L.pull j) :=
    (GlobalTheory.GenSpread.lbIso_pull_of_lbIso u.lb u.U.gen.hom.left rfl).symm.trans (pull_isLB ρ.P.isLB _)
      (pull_isLB u.A.isLB _) (pull_isLB u.U.LG.isLB _) u.U.ext
  obtain ⟨ω, hω⟩ := exists_isoVal GK.hom τ ρ.P.isLB u.U.LG.isLB iso
  let ψ' : GK.left ⟶ (baseOver (Sp S.R) ⊗ ρ.P.A).left :=
    (lift (Over.homMk (GK.hom ≫ spMap u.yK) (Category.comp_id _) : Over.mk (GK.hom ≫ spMap u.yK) ⟶ baseOver _)
      (Over.homMk ψ gψ.1.w)).left
  have hψ' : ψ' ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left = ψ := congrArg Over.Hom.left (lift_snd _ _)
  have hψ'' : ψ' ≫ (fst (baseOver (Sp S.R)) ρ.P.A).left = GK.hom ≫ spMap u.yK := congrArg Over.Hom.left (lift_fst _ _)
  obtain ⟨κ, hκ, hS⟩ := norm_const_sec p u.V (FractionRing u.V) τ u.j (fun _ => rfl) (isLocalHom_j u) _ _ u.G.hom j GK.hom
    hsm hgi gj.1 _ _ _ ψ ω ρ.P.isLB u.U.LG.isLB hω _ _ ψ' hψ' S.N S.J ρ.s σ b
    (fun x v hx hv => hlink (Over.homMk x hx) v ⟨x ≫ ψ', by rw [Category.assoc, hψ']; rfl, hv⟩)
    (fun c w hc hw => by
      obtain ⟨⟨i, -, hi⟩, -⟩ := GlobalTheory.T.exists_unit_weightZero_integral_coords hLL.1 hLL.2.1 p u.V u.j u.G S.g S.N (S.r * S.N) _ l.q _ _ σ cls md
        ⟨four_le ρ, hbig.1, hbig.2.1⟩ c w hc hw
      exact ⟨i, hi⟩)

  let c₀ : Sp (OO p) ⟶ u.G.left := spMap u.j ≫ eSec u.G
  let x₀ : Sp (PadicAlgCl p) ⟶ GK.left := spMap τ ≫ eSec GK
  have hc₀ : c₀ ≫ u.G.hom = spMap u.j := by
    rw [Category.assoc]
    exact (congrArg _ (Over.w η[u.G])).trans (Category.comp_id _)
  have hx₀q : x₀ ≫ GK.hom = spMap τ := by
    rw [Category.assoc]
    exact (congrArg _ (Over.w η[GK])).trans (Category.comp_id _)
  have hx₀j : x₀ ≫ j = gPt p ≫ c₀ := by
    rw [Category.assoc, eSec_comm gj, ← Category.assoc, ← gPt_j, Category.assoc]
  have hx₀ψ : x₀ ≫ ψ = spMap y₀ ≫ eSec ρ.P.A := by
    rw [Category.assoc, eSec_comm gψ, ← Category.assoc, spMap_y]
  obtain ⟨l₀, hl₀⟩ := exists_chart_pt u.U.LG.isLB c₀
  have hl₀' : ⊤ ≤ (x₀ ≫ j) ⁻¹ᵁ u.U.LG.L.U l₀ := by
    rw [hx₀j]
    exact fun _ _ => hl₀ trivial
  obtain ⟨m₀, hm₀⟩ := exists_chart_pt ρ.P.isLB (spMap y₀ ≫ eSec ρ.P.A)
  have hrig : ∀ m, ⊤ ≤ (spMap y₀ ≫ eSec ρ.P.A) ⁻¹ᵁ ρ.P.L.U m →
      ω x₀ l₀ m * rigVal ρ.P ρ.rig (spMap y₀) m = ω x₀ l₀ m₀ * rigVal ρ.P ρ.rig (spMap y₀) m₀ := fun m hm => by
    have e := (gen_val ρ.rig_gen (x := spMap y₀) (i := fun _ => m) (j := fun _ => m₀) (le_wchart fun _ => hm)
      (le_wchart fun _ => hm₀)).trans (congrArg (· * _) (tv_linComb _ _ _ (fun _ => hm) fun _ => hm₀))
    rw [← hω.right x₀ l₀ m m₀ hl₀' (hx₀ψ ▸ hm) (hx₀ψ ▸ hm₀), _root_.mul_assoc, hx₀ψ]
    refine congrArg _ (e.trans ?_)
    exact congrArg₂ (· * ·) (by simp) rfl
  have hω₀ : ω x₀ l₀ m₀ ≠ 0 := hω.ne _ _ _ hl₀' (hx₀ψ ▸ hm₀)
  have hr₀ : rigVal ρ.P ρ.rig (spMap y₀) m₀ ≠ 0 := val_unit_ne_zero _ (le_wchart fun _ => hm₀) _
  set κ₁ := ‖ω x₀ l₀ m₀ * rigVal ρ.P ρ.rig (spMap y₀) m₀‖ with hκ₁
  have hκ₁0 : 0 < κ₁ := norm_pos_iff.2 (mul_ne_zero hω₀ hr₀)
  refine ⟨κ / κ₁ ^ S.N, div_pos hκ (pow_pos hκ₁0 _), fun a ha => ?_⟩
  obtain ⟨h, z, hh, hzj, hzq, hzψ⟩ := (l.ker_iff a).1 ha
  let n := S.r * S.N
  have hn : n ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by have := S.r_pos; omega) (by have := S.N_ge; omega))
  let c : Sp (OO p) ⟶ u.G.left := spMap u.j ≫ h
  let x : Sp (PadicAlgCl p) ⟶ GK.left := spMap τ ≫ z
  have hc : c ≫ u.G.hom = spMap u.j := by rw [Category.assoc, hh, Category.comp_id]
  have hxq : x ≫ GK.hom = spMap τ := (Category.assoc _ _ _).trans ((congrArg _ hzq).trans (Category.comp_id _))
  have hxj : x ≫ j = gPt p ≫ c := by
    rw [Category.assoc, hzj, ← Category.assoc, ← gPt_j, Category.assoc]
  have hxψ : x ≫ ψ = spMap y₀ ≫ (ρ.pt a).left := by
    rw [Category.assoc, hzψ, ← Category.assoc, spMap_y]
  have hxψn : x ≫ ψ ≫ (𝟙 ρ.P.A ^ n).left = spMap y₀ ≫ eSec ρ.P.A := by
    rw [← Category.assoc, hxψ, Category.assoc, comp_pow_left _ _ (ρ.fr_tors a).1]
    rfl
  have hxn : x ≫ (𝟙 GK ^ n).left = x₀ := by
    apply gψ.1.hom_ext
    · rw [Category.assoc, pow_comm gψ, hxψn, hx₀ψ]
    · rw [Category.assoc, Over.w, hxq, hx₀q]
  have hcn : c ≫ (𝟙 u.G ^ n).left = c₀ := by
    have : IsDominant (gPt p) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]
      exact bot_le)⟩
    refine ext_of_isDominant_of_isSeparated u.G.hom ?_ (gPt p) ?_
    · rw [Category.assoc, Over.w, hc, hc₀]
    · rw [← Category.assoc, ← hxj, Category.assoc, ← pow_comm gj, ← Category.assoc, hxn, hx₀j]
  have hxψ' : x ≫ ψ' = spMap y₀ ≫ (ptSecT ρ.P.A (ρ.pt a)).left := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg _ hψ'').trans ?_)
      rw [← Category.assoc, hxq, spMap_y, Category.assoc]
      exact ((congrArg (fun z => spMap y₀ ≫ Over.Hom.left z) (lift_fst (𝟙 _) (ρ.pt a))).trans (Category.comp_id _)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg _ hψ').trans (hxψ.trans ?_))
      rw [Category.assoc]
      exact (congrArg (fun z => spMap y₀ ≫ Over.Hom.left z) (lift_snd (𝟙 _) (ρ.pt a))).symm
  obtain ⟨α, hα, hα₀, m, hm, hm', hαa⟩ := torsFrame_val ρ.P ρ.rig (spMap y₀) (ρ.fr_tors a)
  obtain ⟨κ', -, hT⟩ := norm_const_gen p u.V (FractionRing u.V) τ u.j (fun _ => rfl) (isLocalHom_j u) _ _ u.G.hom j GK.hom
    hsm hgi gj.1 _ _ _ ψ ω ρ.P.isLB u.U.LG.isLB hω _ _ _ (pow_comm gj n) (pow_comm gψ n) n α hα
  obtain ⟨l₁, hl₁⟩ := exists_chart_pt u.U.LG.isLB c
  have hx₀n : x₀ ≫ (𝟙 GK ^ n).left = x₀ := by rw [Category.assoc, eSec_pow]
  have h₀ := hT c₀ x₀ l₀ l₀ (fun _ => m₀) hc₀ hx₀j hx₀q hl₀ (by rwa [Category.assoc, eSec_pow]) (hx₀ψ ▸ hm₀)
    (by rwa [← Category.assoc, hx₀ψ, Category.assoc, eSec_pow])
  have h₁ := hT c x l₁ l₀ m hc hxj hxq hl₁ (hcn ▸ hl₀) (hxψ ▸ hm) (hxψn ▸ hm')
  rw [hx₀n, hx₀ψ, hα₀ m₀ hm₀] at h₀
  rw [hxn, hxψ] at h₁
  set e := valR (spMap y₀) (LB.wchart ρ.P.L (fun _ : Fin 1 => (ρ.pt a).left) fun _ => m 0)
    ((ρ.fr a).s fun _ => m 0).val with he
  have hfr : ‖ω x l₁ (m 0) * e‖ = κ₁ := by
    have hω₁ : ω x₀ l₀ (m 1) ≠ 0 := hω.ne _ _ _ hl₀' (hx₀ψ ▸ hm')
    refine (pow_left_inj₀ (norm_nonneg _) hκ₁0.le hn).1 ?_
    have A : κ' * κ₁ = κ₁ ^ n ^ 2 := by
      rw [← h₀, hκ₁, ← norm_mul, ← norm_pow]
      exact congrArg _ (alg₁ _ _ hω₀ hr₀ _)
    rw [← A, ← h₁, hκ₁, ← hrig _ hm', ← norm_mul, ← norm_pow, mul_pow, hαa]
    exact congrArg _ (alg₂ _ _ _ _ hω₁)
  have hG := hS c x l₁ (m 0) hc hxj hxq hl₁ (hxψ ▸ hm)
  have hval : ∀ i, ‖(b.map τ).mulVec (fun i => valR (x ≫ ψ') (LB.wchart ρ.P.L
      (fun _ : Fin 1 => (snd (baseOver (Sp S.R)) ρ.P.A).left) fun _ => m 0) ((ρ.s i).f fun _ => m 0)) i *
      ω x l₁ (m 0) ^ S.N‖ = ‖(b.map τ).mulVec (fun i => y₀ ⟨S.ev a i, S.ev_mem a i⟩) i‖ * κ₁ ^ S.N := fun i => by
    rw [← hfr, ← norm_pow, ← norm_mul, hxψ']
    congr 1
    simp only [ev_val a (m 0) hm, Matrix.mulVec, dotProduct, Finset.sum_mul, ← he]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hp := pow_pos hκ₁0 S.N
  obtain ⟨⟨i, hi⟩, hub⟩ := hG
  refine ⟨⟨i, ?_⟩, ?_⟩
  · exact (eq_div_iff hp.ne').2 ((hval i).symm.trans hi)
  · rintro _ ⟨k, rfl⟩
    exact (le_div_iff₀ hp).2 ((hval k).symm.trans_le (hub ⟨k, rfl⟩))
end GlobalTheory.ZH.FrameNorm
