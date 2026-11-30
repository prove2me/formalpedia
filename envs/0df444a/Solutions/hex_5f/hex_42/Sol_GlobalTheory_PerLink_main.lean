-- Prove2me | solution 1 for GlobalTheory.PerLink.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:58:21.848494+00:00
-- url     : https://prove2.me/submissions/02705e0e-bb2b-4a64-83a4-40fba880c0b0

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
import Theorems.hex_cc.hex_ee.Thm_GlobalTheory_PerLink_isFor
import Theorems.hex_b3.hex_c8.Thm_GlobalTheory_PerLink_exists_lift
import Theorems.hex_d9.hex_b2.Thm_GlobalTheory_PerLink_jet_eq
import Theorems.hex_4a.hex_58.Thm_GlobalTheory_PerLink_lift_fn
import Theorems.hex_24.hex_25.Thm_GlobalTheory_AnPer_Hol_fn_algebraMap
import Theorems.hex_03.hex_83.Thm_GlobalTheory_AnPer_Hol_fn_der
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyOne_class
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_Cris_Form_ev_sq
import Theorems.hex_81.hex_15.Thm_GlobalTheory_Cris_ev_sq
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cb.hex_fb.Thm_P2M_GlobalTheory_valAt__zero_f075fc9dd23d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerLink
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
attribute [local instance] opModule isCentralScalar_kaehler isScalarTower_kaehler
set_option maxHeartbeats 800000
namespace GlobalTheory.PerLink
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ (c : FirstDeRham (str A)) (q : u.Λ →+ ℂ) (per : u.Λ →+ Hol (fibFam u).V), (∀ l, per l = algebraMap ℂ _ (q l)) → IsPeriod (fibUnif u) c per → IsPer u.ex u.Λ (cmp1 (str A) c) q := by
  intro A _ g L u c q per hper hP
  obtain ⟨f, rfl⟩ := H1.mk_surjective _ c
  have h1 := hP (ch u) (rl u) (isFor u)
  rw [CoefMap.pullCohomologyOne_class, Charts.perCl, H1.mk_eq_mk] at h1
  obtain ⟨G₀, hG⟩ := h1
  let G : ∀ T : (ch u).Obj, T.C := G₀
  have hG' : ∀ {T T' : (ch u).Obj} (φ : T ⟶ T'), G T' - φ.φ (G T) =
      evc u f φ - @algebraMap _ _ _ _ T'.alg (per φ.deg) := fun {T T'} φ =>
    congrFun (congrFun (congrFun hG T) T') φ
  let H : ∀ U : A.left.affineOpens, Hol (W u U.1) := fun U => (G ((ch u).triv U) : Hol (W u U.1)) - eva u f U
  let pt : (Fin g → ℂ) → Tot Empty g := fun z => (0, z)
  have key : ∀ (l : u.Λ) (U V : A.left.affineOpens) (a : Opposite.op U ⟶ Opposite.op V), ∀ z ∈ pre u.ex V.1,
      (H V).fn (pt z) + q l = (H U).fn (pt (z + l)) + val u.ex V.1 ((cmpZZ (str A) f).1.1 _ _ a) z := by
    intro l U V a z hz
    have hle : (ch u).le l V U := leOfHom a.unop
    have hz' : pt z ∈ W u V.1 := hz
    have k1 := hG' (Charts.ptHom ((ch u).triv V) hle)
    have k2 := ev_sq f (al u U) ((rl u).functor.map (Charts.ptHom ((ch u).triv V) hle))
      (Thick.trivHom (hx := affPt_w (str A) U) (T := TU V) (Sec.res (str A) (leOfHom a.unop))
        (affPt_res (str A) (leOfHom a.unop))) (al u V) (fun b => sh_valHom u hle b)
    have k3 : H V + (ch u).cst V (per l) = Charts.sh hle (H U) + valHom u V.1 ((cmpZZ (str A) f).1.1 _ _ a) := by
      have k1' : (G ((ch u).triv V) : Hol (W u V.1)) - Charts.sh hle (G ((ch u).triv U)) =
        evc u f (Charts.ptHom ((ch u).triv V) hle) - (ch u).cst V (per l) := k1
      have k2' : Charts.sh hle (eva u f U) + evc u f (Charts.ptHom ((ch u).triv V) hle) =
        valHom u V.1 ((cmpZZ (str A) f).1.1 _ _ a) + eva u f V := k2
      simp only [H, map_sub]
      linear_combination k1' + k2'
    have k4 := congrArg (fun x : Hol (W u V.1) => x.fn (pt z)) k3
    simp only [Hol.fn_add _ _ hz'] at k4
    rw [Charts.fn_cst _ _ _ hz', Charts.fn_sh hle _ hz', fn_valHom u _ _ hz', hper, Hol.fn_algebraMap (W := ⊤) _ (Opens.mem_top _)] at k4
    exact k4
  have hd : ∀ U : A.left.affineOpens, ∀ z ∈ pre u.ex U.1, HasFDerivAt (fun z => (H U).fn (pt z))
      ((fderiv ℂ (H U).fn (pt z)).comp (ContinuousLinearMap.inr ℂ _ _)) z := fun U z hz =>
    ((H U).analytic (pt z) hz).differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right 0 z)
  refine ⟨cmpZZ (str A) f, fun U z => (H U).fn (pt z), rfl, ⟨fun U z hz => (hd U z hz).differentiableAt.differentiableWithinAt,
    fun U V a z hz => ?_, fun U z hz => ?_⟩, fun U l z hz => ?_⟩
  · have := key 0 U V a z hz
    simpa using this
  · obtain ⟨ℓ, h, hD⟩ := exists_lift (valHom u U.1) (dw (W := W u U.1))
    have hz' : pt z ∈ W u U.1 := hz
    have m := jet_eq u f U ℓ h hD (G ((ch u).triv U)) (G ((ch u).jet U)) _ (hG' (Charts.jet0 (K := ch u) U)) (hG' (Charts.jet1 (K := ch u) U))
    rw [(hd U z hz).fderiv]
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    have := lift_fn u U.1 ℓ h hD a hz' (connForm f (affPt (str A) U) (affPt_w _ U))
    rw [m, dw, Hol.fn_der _ _ hz'] at this
    simp only [LinearMap.comp_apply, LinearMap.single_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    exact this
  · have := key l U U (𝟙 _) z hz
    have h0 : (cmpZZ (str A) f).1.1 _ _ (𝟙 (Opposite.op U)) = 0 := Z1.id ⟨_, (mem_cechDeRhamTotalCocyclesOne_iff.1 (cmpZZ (str A) f).2).1⟩ _
    rw [h0] at this
    have v0 : val u.ex U.1 (0 : Γ(A.left, U.1)) z = 0 := valAt'_zero _ _
    exact (this.trans (by rw [add_eq_left]; exact v0)).symm
end GlobalTheory.PerLink
