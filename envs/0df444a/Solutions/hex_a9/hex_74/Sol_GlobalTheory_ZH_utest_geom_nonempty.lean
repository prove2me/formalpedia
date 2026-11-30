-- Prove2me | solution 1 for GlobalTheory.ZH.utest_geom_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:32:05.679499+00:00
-- url     : https://prove2.me/submissions/c8e165bf-7c4f-47b8-8e23-7c97c2d14a43

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeilPairingLabelledTorsionUniformTestStatement
import Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIsoStatement
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Theorems.hex_73.hex_ab.Thm_GlobalTheory_ThetaGeom_val_powFrame
import Theorems.hex_83.hex_69.Thm_GlobalTheory_ThetaGeom_comb_iff
import Theorems.hex_88.hex_b9.Thm_GlobalTheory_ThetaGeom_genThrough_pow
import Theorems.hex_19.hex_98.Thm_GlobalTheory_ThetaGeom_secRel_comb
import Theorems.hex_76.hex_c6.Thm_GlobalTheory_ThetaGeom_norm_move
import Theorems.hex_01.hex_e2.Thm_GlobalTheory_ZH_spMap_appTop_fn
import Theorems.hex_b3.hex_70.Thm_GlobalTheory_ZH_valAt_of_isValueAt
import Theorems.hex_9e.hex_c7.Thm_GlobalTheory_FrameMove_val_powFrame
import Theorems.hex_b7.hex_a1.Thm_GlobalTheory_T_exists_frames_on_uniformised_fibre_through_iso
import Theorems.hex_10.hex_5c.Thm_GlobalTheory_T_weilPairing_labelledTorsion_uniformTest
import Theorems.hex_f4.hex_29.Thm_GlobalTheory_ThetaPtMove_exists_secRel
import Theorems.hex_ba.hex_91.Thm_GlobalTheory_ThetaPtMove_isTwistPull_move
import Theorems.hex_28.hex_85.Thm_GlobalTheory_ThetaPtMove_isValueAt_move
import Theorems.hex_38.hex_39.Thm_GlobalTheory_ThetaPtMove_psi_pow
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_ThetaPtMove_symLift_move
import Theorems.hex_6f.hex_c9.Thm_GlobalTheory_ZH_utest_torsion_points
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_66.hex_5b.Thm_P2M_GlobalTheory_ThetaPtMove_exists_genThrough__63f4702df31d
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ThetaPtMove GlobalTheory.ThetaGeom
namespace GlobalTheory.ZH
theorem _root_.solution : Laws → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀), Nonempty u.Geom := by
  intro hL o Ω _ _ _ _ S ρ p _ y₀ u
  obtain ⟨x, hx, hadd, hinj, hsurj⟩ := utest_torsion_points o Ω S ρ p y₀ u
  obtain ⟨w, hw⟩ := u.lb
  obtain ⟨rig, fr, hrig, vrig, hfr⟩ := GlobalTheory.T.exists_frames_on_uniformised_fibre_through_iso o Ω S ρ p y₀ u x hx w hw
  have hp := u.cart
  have hL₀ := ρ.P.isLB
  have hL₁ := u.A.isLB
  have := u.A.isAb.comm
  let τ : (TFK (R := u.V) (PadicAlgCl p)).left ⟶ (baseOver (Sp S.R)).left := spMap y₀
  have hτ : τ ≫ (baseOver (Sp S.R)).hom = (TFK (R := u.V) (PadicAlgCl p)).hom ≫ spMap u.yK := by
    refine (Category.comp_id _).trans (Eq.trans (congrArg spMap u.fac.symm) ?_)
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨th, hth⟩ := exists_secRel hp τ hτ hw hL₀ hL₁ ρ.th₁
  choose s hs using fun i => exists_secRel hp τ hτ hw hL₀ hL₁ (ρ.s i)
  obtain ⟨α, hα, vα⟩ := exists_genThrough₂ hp τ hτ hw hL₀ hL₁ (psi_pow hp τ hτ (ρ.n ^ ρ.k)) ρ.α ρ.α_gen
  have hpow : ∀ (n : ℕ) a, x (n • a) = x a ^ n := fun n a => by
    induction n with
    | zero =>
      have h := hadd 0 0
      rw [add_zero] at h
      rw [zero_smul, pow_zero]
      exact left_eq_mul.1 h
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hN : ∀ a, x (S.r • a) ^ S.N = 1 := fun a => by
    rw [hpow, ← pow_mul]
    exact (hfr a).1.1
  choose U hU hU' using fun a => symLift_move hp τ hτ hw hL₀ hL₁ (hx (S.r • a)).symm (hN a) (ρ.U_sym a)
  obtain ⟨r₀, hr₀, -⟩ := thetaGrp_acts_linearly hL.globalFns _ ρ.P S.N (baseOver (Sp S.R))
  obtain ⟨r₁, hr₁, -⟩ := thetaGrp_acts_linearly hL.globalFns _ u.A S.N (TFK (R := u.V) (PadicAlgCl p))
  refine ⟨⟨x, hx, hadd, fun z hz => ?_, GlobalTheory.T.weilPairing_labelledTorsion_uniformTest hL o Ω S ρ p y₀ u x hx, rig, hrig, fr, fun a => (hfr a).1, th,
    fun a z J hJ => ?_, s, fun a i => valAt_of_isValueAt ?_, α, hα,
    norm_move hp τ hτ hL₀ hL₁ vrig vα ρ.α_norm,
    isTwistPull_move hp τ hτ hL₀ hL₁ (psi_pow hp τ hτ (ρ.n ^ ρ.k)) hα vα hth (hs ρ.i₀) ρ.s_zero,
    U, hU, fun a i σ => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hsurj z hz
    exact ⟨a, rfl, fun b hb => hinj hb⟩
  · have h := isValueAt_move hp τ hτ hL₀ hL₁ (hx a).symm (hfr a).2 hth (ρ.th_val a)
    have q := sv_of_isValueAt h (𝟙 _) z hJ
    rw [Category.id_comp, spMap_appTop_fn] at q
    rw [val_powFrame, Nat.cast_one, zpow_one]
    exact q
  · have h := isValueAt_move hp τ hτ hL₀ hL₁ (hx a).symm (genThrough_pow τ (hfr a).2 S.N) (hs i) (ρ.ev_val i a)
    rw [spMap_appTop_fn] at h
    exact h
  · have a₀ : IsActOf ρ.P.A ρ.P.L S.N (ρ.U a) (ρ.s i) (SecM.toSec _ (r₀ (ρ.U a) (SecM.ofSec _ (ρ.s i)))) :=
      (hr₀ _ _ _).2 rfl
    let c : S.J → Γ((baseOver (Sp S.R)).left, ⊤) := fun l => fn (algebraMap o S.R (S.ρ a l i))
    have hc : (fun l => τ.appTop.hom (c l)) = fun l => (Scheme.ΓSpecIso (CommRingCat.of (PadicAlgCl p))).inv.hom
        (y₀ (algebraMap o S.R (S.ρ a l i))) := funext fun l => spMap_appTop_fn y₀ _
    have a₁ := hU' a _ _ _ (SecM.toSec _ (∑ l, τ.appTop.hom (c l) • SecM.ofSec _ (s l))) (hs i)
      (secRel_comb hp τ hτ c hs rfl ((comb_iff _ _ _).1 (ρ.U_act a i _ a₀))) a₀
    have a₂ := (hr₁ _ _ _).1 a₁
    have a₃ := comb_iff (fun l => τ.appTop.hom (c l)) s σ
    refine (hr₁ _ _ _).trans (Iff.trans ⟨fun h => a₃.2 (h.symm.trans a₂), fun h => a₂.trans (a₃.1 h).symm⟩ ?_)
    exact forall_congr' fun j => Eq.congr_right (Finset.sum_congr rfl fun l _ => by rw [congrFun hc l])
end GlobalTheory.ZH
