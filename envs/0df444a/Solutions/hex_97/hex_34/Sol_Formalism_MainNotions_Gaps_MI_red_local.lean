-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.red_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:50.711324+00:00
-- url     : https://prove2.me/submissions/9078e3b4-0553-4fea-9fd7-fe39f2b3d07d

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Theorems.hex_69.hex_a0.Thm_Formalism_MainNotions_Gaps_MI_mat_eq_one
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {R K : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (k g : ℕ) (hg : g.Prime)
    (φ : R →+* ZMod g) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (L : Submodule R (Fin k → K)) [Submodule.IsLattice K L]
    (G : Subgroup ((Fin k → K) ≃ₗ[K] (Fin k → K)))
    (hG : ∀ a ∈ G, ∀ x ∈ L, a x ∈ L) :
    ∃ ρ : G →* GL (Fin k) (ZMod g), ∀ a : G, IsOfFinOrder a →
      (∃ N : ℕ, ρ a ^ (g ^ N) = 1) → ∃ N : ℕ, a ^ (g ^ N) = 1 := by
  have : Fact g.Prime := ⟨hg⟩
  let f : G →* Module.End R L :=
    { toFun := fun a =>
        ((a : (Fin k → K) ≃ₗ[K] (Fin k → K)).toLinearMap.restrictScalars R).restrict (hG a a.2)
      map_one' := by ext x; rfl
      map_mul' := fun a b => by ext x; rfl }
  have hfin : Module.finrank R L = k := by
    rw [Submodule.IsLattice.finrank_of_pi K L, Fintype.card_fin]
  let b : Module.Basis (Fin k) R L := Module.finBasisOfFinrankEq R L hfin
  let T : G →* Matrix (Fin k) (Fin k) R :=
    ((LinearMap.toMatrixAlgEquiv b : Module.End R L ≃ₐ[R] Matrix (Fin k) (Fin k) R) :
      Module.End R L →* Matrix (Fin k) (Fin k) R).comp f
  let Tφ : G →* Matrix (Fin k) (Fin k) (ZMod g) :=
    ((φ.mapMatrix : Matrix (Fin k) (Fin k) R →+* Matrix (Fin k) (Fin k) (ZMod g)) :
      Matrix (Fin k) (Fin k) R →* Matrix (Fin k) (Fin k) (ZMod g)).comp T
  have hTinj : ∀ c : G, T c = 1 → c = 1 := by
    intro c hc
    have h1 : f c = 1 := by
      have : (LinearMap.toMatrixAlgEquiv b) (f c) = (LinearMap.toMatrixAlgEquiv b) 1 := by
        rw [map_one]; exact hc
      exact (LinearMap.toMatrixAlgEquiv b).injective this
    have h2 : ∀ x ∈ L, (c : (Fin k → K) ≃ₗ[K] (Fin k → K)) x = x := by
      intro x hx
      have := congrArg (fun e : Module.End R L => ((e ⟨x, hx⟩ : L) : Fin k → K)) h1
      exact this
    have h3 : (c : (Fin k → K) ≃ₗ[K] (Fin k → K)).toLinearMap = LinearMap.id :=
      LinearMap.ext_on (Submodule.IsLattice.span_eq_top (M := L)) (fun x hx => h2 x hx)
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact h3
  refine ⟨Tφ.toHomUnits, ?_⟩
  rintro a ⟨n, hn, han⟩ ⟨N, hN⟩
  have han' : a ^ n = 1 := by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using han
  obtain ⟨s, t, htg, hnt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' g hg.ne_one
  refine ⟨N + s, hTinj _ ?_⟩
  have htu : IsUnit ((t : ℕ) : R) := by
    apply hφ
    rw [map_natCast]
    intro h0
    exact htg ((ZMod.natCast_eq_zero_iff t g).1 h0)
  apply mat_eq_one _ t htu
  · rw [← map_pow, ← pow_mul, pow_add, mul_assoc, ← hnt, mul_comm, pow_mul, han', one_pow, map_one]
  · intro i j
    have h1 : Tφ (a ^ g ^ (N + s)) = 1 := by
      have h2 : Tφ a ^ (g ^ N) = 1 := by
        have := congrArg (fun u : GL (Fin k) (ZMod g) => (u : Matrix (Fin k) (Fin k) (ZMod g))) hN
        simpa using this
      rw [pow_add, pow_mul, map_pow, map_pow, h2, one_pow]
    have h3 : φ ((T (a ^ g ^ (N + s)) - 1) i j) = 0 := by
      have := congrFun (congrFun h1 i) j
      have h4 : φ (T (a ^ g ^ (N + s)) i j) = (1 : Matrix (Fin k) (Fin k) (ZMod g)) i j := this
      rw [Matrix.sub_apply, map_sub, h4]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
    intro hu
    have := hu.map φ
    rw [h3] at this
    exact not_isUnit_zero this
end Formalism.MainNotions.Gaps.MI
