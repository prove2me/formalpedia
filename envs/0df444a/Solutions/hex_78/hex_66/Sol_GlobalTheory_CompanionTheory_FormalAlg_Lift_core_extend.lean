-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.core_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:58:30.782741+00:00
-- url     : https://prove2.me/submissions/14d60411-d62b-4b30-8459-099a089f3ef9

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_a0.hex_15.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_pow_mul_eq_algebraMap
import Theorems.hex_bd.hex_6c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_rs_refl
import Theorems.hex_31.hex_53.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_genPow
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_fn
import Theorems.hex_a4.hex_52.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_eq_basicOpen
import Theorems.hex_98.hex_e9.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_isNilpotent_of_basicOpen_eq_bot
import Theorems.hex_f6.hex_8d.Thm_GlobalTheory_AffineThickening_rs_rs
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_genPow

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hN : N.IsLB) (hV : IsAffineOpen V) (τ σ : SecOn (pw N d) V)
    (y : SecOn (pw N (-d)) V) (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V)
    {V' : X.Opens} (h : V' ≤ V) (hσ : V' = nvl σ) (u : SecOn (pw N d) V')
    (hu : nvl (u - SecOn.restrict (pw N d) h σ) = ⊥) (t : ℤ) (b : SecOn (pw N (d * t)) V') :
    ∃ (k : ℕ) (a : SecOn (pw N (d * (t + k))) V), ∀ i : N.ι,
      cd (SecOn.restrict (pw N (d * (t + k))) h a) i = cd b i * cd u i ^ k := by
  obtain ⟨f, hf⟩ := exists_fn hN τ y hy 1 d (by ring) le_rfl σ
  simp only [rs_refl] at hf
  have hbo : nvl σ = X.basicOpen f := nvl_eq_basicOpen hN σ f (fun i => genU τ y hy i ^ (1 : ℤ))
    (fun i => by rw [hf i])
  obtain rfl : V' = X.basicOpen f := hσ.trans hbo
  obtain ⟨c, hc⟩ := exists_fn hN τ y hy 1 d (by ring) h u
  obtain ⟨g, hg⟩ := exists_fn hN τ y hy t (d * t) rfl h b
  have hν : X.basicOpen (c - rs X h f) = ⊥ := by
    rw [← hu]
    symm
    refine nvl_eq_basicOpen hN _ _
      (fun i => ru (inf_le_inf_right _ h) (genU τ y hy i ^ (1 : ℤ))) fun i => ?_
    have e1 : cd (u - SecOn.restrict (pw N d) h σ) i =
      cd u i - rs X (inf_le_inf_right _ h) (cd σ i) := rfl
    have e2 : ((ru (inf_le_inf_right _ h) (genU τ y hy i ^ (1 : ℤ)) : Γ(X, X.basicOpen f ⊓ N.U i)ˣ) :
        Γ(X, X.basicOpen f ⊓ N.U i)) = rs X (inf_le_inf_right _ h)
          ((genU τ y hy i ^ (1 : ℤ) : Γ(X, V ⊓ N.U i)ˣ) : Γ(X, V ⊓ N.U i)) := rfl
    rw [e1, hc i, hf i, map_mul, e2, map_sub, rs_rs, rs_rs]
    ring
  have hnil := isNilpotent_of_basicOpen_eq_bot (hV.basicOpen f) _ hν
  haveI := hV.isLocalization_basicOpen f
  obtain ⟨k, h0, hh⟩ := exists_pow_mul_eq_algebraMap f c g hnil
  refine ⟨k, h0 • genPow τ y hy (t + k) (d * (t + k)) rfl, fun i => ?_⟩
  have e0 : rs X h h0 = c ^ k * g := hh
  have e1 : cd (SecOn.restrict (pw N (d * (t + k))) h
      (h0 • genPow τ y hy (t + k) (d * (t + k)) rfl)) i =
      rs X (inf_le_inf_right _ h) (rs X inf_le_left h0 *
        ((genU τ y hy i ^ (t + k) : Γ(X, V ⊓ N.U i)ˣ) : Γ(X, V ⊓ N.U i))) := rfl
  have e2 : rs X (inf_le_inf_right (N.U i) h) (rs X (inf_le_left : V ⊓ N.U i ≤ V) h0) =
      rs X inf_le_left c ^ k * rs X inf_le_left g := by
    have := congrArg (rs X (inf_le_left : X.basicOpen f ⊓ N.U i ≤ X.basicOpen f)) e0
    rw [map_mul, map_pow, rs_rs] at this
    rw [rs_rs]
    exact this
  have e3 : genU τ y hy i ^ (t + k) = genU τ y hy i ^ t * (genU τ y hy i ^ (1 : ℤ)) ^ k := by
    rw [zpow_add, zpow_one, zpow_natCast]
  rw [e1, map_mul, e2, hg i, hc i, e3, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    mul_pow]
  ring
end GlobalTheory.CompanionTheory.FormalAlg.Lift
