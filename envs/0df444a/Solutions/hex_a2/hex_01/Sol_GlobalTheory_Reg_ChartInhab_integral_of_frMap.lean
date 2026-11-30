-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.integral_of_frMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:06:15.611733+00:00
-- url     : https://prove2.me/submissions/fca10bcb-0b33-4768-86d0-d793af58e0f4

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Reg_ChartInhab_eps_hom
import Theorems.hex_5d.hex_8a.Thm_GlobalTheory_Reg_ChartInhab_exists_lift
import Theorems.hex_95.hex_57.Thm_GlobalTheory_Reg_ChartInhab_tan_iff
import Theorems.hex_f0.hex_8f.Thm_GlobalTheory_Reg_ChartInhab_eig_iff
import Theorems.hex_9f.hex_2e.Thm_GlobalTheory_Reg_ChartInhab_comb_iff
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_d7.hex_44.Thm_GlobalTheory_Reg_ChartInhab_exists_down
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_Reg_ChartInhab_exists_up
import Theorems.hex_9b.hex_65.Thm_GlobalTheory_Reg_ChartInhab_multiple_iff
import Theorems.hex_89.hex_ec.Thm_Formalism_L2_Pj_thf_secUp
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution (T : CDVR) [Algebra c.F T.V] (io : c.F →+* T.Fr) : letI := io.toAlgebra
    ∀ (j : T.V →ₐ[c.F] T.Fr), (∀ v, j v = algebraMap T.V T.Fr v) → ∀ (y : FrPt Xo c T.V) (z : FrPt Xo c T.Fr),
      FrMap j y z → Integral T io z := by
  letI := io.toAlgebra
  intro j hj y z ⟨hx, hu, pm, hs, hf, ha⟩
  have ej : j.toRingHom = algebraMap T.V T.Fr := RingHom.ext hj
  rw [ej] at hx hu hf
  have hinj : Function.Injective (algebraMap T.V T.Fr) := IsFractionRing.injective _ _
  have hio : ∀ r, algebraMap T.V T.Fr (algebraMap c.F T.V r) = io r := fun r => (hj _).symm.trans (j.commutes r)
  obtain ⟨G, m⟩ : ∃ G : SAB H (Sp T.V), Nonempty (SABMap G Xo.univ.t y.x) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull y.x Xo.univ.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨m⟩ := m
  obtain ⟨t', m2⟩ : ∃ t' : SAB H (Sp T.Fr), Nonempty (SABMap t' G (spMap (algebraMap T.V T.Fr))) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap (algebraMap T.V T.Fr)) G
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨m2⟩ := m2
  obtain ⟨w0, hw0⟩ := exists_rigIso m
  obtain ⟨w2, hw2⟩ := exists_rigIso m2
  obtain ⟨m1, hm1, w1, hw1, tri⟩ := exists_comp_rig m m2 z.x hx hw0 hw2
  have g0 := (isGen_iff w0).1 hw0.1
  have g1 := (isGen_iff w1).1 hw1.1
  have g2 := (isGen_iff w2).1 hw2.1
  refine ⟨G, t', m1, m2, ?_, ?_⟩
  · choose ub hub using fun τ i => exists_lift m (y.u τ i) (y.tan τ i).1
    have eig : ∀ τ v, IsEigV c io G τ v ↔ IsEigAt c τ (v.left ≫ m.φ) := fun τ v =>
      ⟨fun h a => (eig_iff m v a _).1 (h a _ (hio _)), fun h a s hs => by
        obtain rfl : s = algebraMap c.F T.V (embK c τ a) := hinj (hs.trans (hio _).symm)
        exact (eig_iff m v a _).2 (h a)⟩
    refine ⟨ub, fun τ i => (tan_iff m _).2 (hub τ i ▸ y.tan τ i), fun τ i => (eig τ _).2 (hub τ i ▸ y.eig τ i),
      fun τ v h₁ h₂ => ?_, fun τ i => ?_⟩
    · have e : y.u τ = fun i => (ub τ i).left ≫ m.φ := funext fun i => (hub τ i).symm
      have := y.basis τ _ ((tan_iff m v).1 h₁) ((eig τ v).1 h₂)
      rw [e] at this
      simpa only [comb_iff m] using this
    · have cond : (spMap (dualMap (algebraMap T.V T.Fr)) ≫ (ub τ i).left) ≫ G.G.hom =
          spMap (algebraMap T.Fr (DualNumber T.Fr)) ≫ spMap (algebraMap T.V T.Fr) := by
        rw [Category.assoc, Over.w (ub τ i), eps_hom, ← FramedBaseChange.spec_comp, ← FramedBaseChange.spec_comp]
        congr 1
        exact RingHom.ext fun a => by ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
      refine ⟨m2.cart.1.lift _ _ cond, ?_, m2.cart.1.lift_fst _ _ cond⟩
      rw [hm1, ← Category.assoc, m2.cart.1.lift_fst _ _ cond, Category.assoc, hub, hu]
  · obtain ⟨θ, hθ⟩ := exists_down m g0 y.s
    obtain ⟨σ', hσ'⟩ := sec_pull_down g2 G.PP.isLB t'.PP.isLB θ
    obtain ⟨s1, hs1⟩ := thf_secUp g1 Xo.univ.t.PP.isLB t'.PP.isLB σ'
    refine ⟨θ, fun σ => ?_, w1, w2, σ', s1, thfPull G.PP.L m2.φ θ, hw1, hw2, ?_, ?_, fun _ _ => rfl, ?_⟩
    · obtain ⟨s, hs⟩ := exists_up m g0 σ
      obtain ⟨a, ha, hu⟩ := y.gen s
      exact ⟨a, (multiple_iff m hθ hs a).1 ha, fun a' ha' => hu a' ((multiple_iff m hθ hs a').2 ha')⟩
    · exact fun (i : PUnit → Xo.univ.t.PP.L.ι) k => fn_ext fun p hp =>
        (gs_res _ p _ hp _).trans ((hs1 _ (𝟙 _) p i k hp.1 hp.2).trans (Eq.symm ((gs_mul _ p _ hp _ _).trans
          (congrArg₂ (· * ·) (gs_unit (𝟙 _) p _ hp _) (gs_res _ p _ hp _)))))
    · exact fun (i : PUnit → G.PP.L.ι) k => fn_ext fun p hp =>
        (gs_res _ p _ hp _).trans ((gs_appLE m2.φ _ _ _ (𝟙 _) p hp.1 _).trans
          ((hσ' _ (𝟙 _) p (i PUnit.unit) k (mem_pull.1 hp.1) hp.2).trans (Eq.symm ((gs_mul _ p _ hp _ _).trans
          (congrArg₂ (· * ·) (gs_unit (𝟙 _) p _ hp _) (gs_res _ p _ hp _))))))
    · intro g e₁ e₂ (J : PUnit → Xo.univ.t.PP.L.ι) hJ
      refine fn_ext fun p hp => ?_
      obtain ⟨k, hk⟩ := exists_chart t'.PP.isLB p
      obtain ⟨i, hi⟩ := exists_chart G.PP.isLB (m2.φ p)
      have hp' : m.φ (m2.φ p) ∈ Xo.univ.t.PP.L.U (J PUnit.unit) :=
        (congrArg (fun q => q p ∈ Xo.univ.t.PP.L.U (J PUnit.unit)) hm1).mp (mem_pull.1 hp)
      have eg : (𝟙 _ ≫ g) ≫ pm = (𝟙 _ ≫ m2.φ) ≫ toGx m := by
        rw [Category.id_comp, Category.id_comp]
        apply FramedBaseChange.pulledGroup_hom_ext
        · rw [Category.assoc, hs, e₁, hm1, Category.assoc, toGx_snd]
        · rw [Category.assoc, hf, ← Category.assoc, e₂, Category.assoc, toGx_fst]
          exact m2.cart.1.w.symm
      have hle := FramedBaseChange.chart_le pm hs (fun _ => J PUnit.unit)
      rw [hs1 _ (𝟙 _) p J k hp hk, gs_appLE g _ _ hJ (𝟙 _) p hp, ← ha _ hle,
        gs_appLE pm _ _ hle (𝟙 _ ≫ g) p (hJ hp), eg, hθ _ (𝟙 _ ≫ m2.φ) p _ i hp' hi,
        hσ' _ (𝟙 _) p i k hi hk, tri _ (𝟙 _) p _ i k hp' hi hk, Units.val_mul, _root_.mul_assoc]
end GlobalTheory.Reg.ChartInhab
