-- Prove2me | solution 1 for PI.NRL.trace_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:27.643988+00:00
-- url     : https://prove2.me/submissions/71fc7dd2-a943-419c-802f-a967702a205e

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
import Theorems.hex_66.hex_49.Thm_PI_NRL_coe_nat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_1a.hex_4f.Thm_PI_NRL_hT_cj_left
import Theorems.hex_f0.hex_77.Thm_PI_NRL_hT_osmul_right
import Theorems.hex_53.hex_2c.Thm_PI_NRL_herm_eq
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
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.NRL
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) {n : ℕ} (f : Fin n → S.V) (g : 𝓞 E)
    (htr : (∃ k : ℕ, (g : E) = 2 * (k : E) + 1) ∨ ∃ ω : 𝓞 E, (ω : E) + star (ω : E) = 1)
    (Z : Set (Fin n)) (t : Fin n → 𝓞 E) (v : S.V) (hv : v ∈ Λ)
    (hZ : ∀ c ∈ Z, S.hT v (f c) = 0) (hc : ∀ c ∉ Z, ∃ q : 𝓞 E, S.hT v (f c) = ((t c + g * q : 𝓞 E) : E)) :
    ∃ v' ∈ Λ, ∃ l : 𝓞 E, (l : E) + star (l : E) = -S.hT v' v' ∧ (∀ c ∈ Z, S.hT v' (f c) = 0) ∧
      ∀ c ∉ Z, ∃ q : 𝓞 E, S.hT v' (f c) = ((t c + g * q : 𝓞 E) : E) := by
  obtain ⟨o, ho⟩ := hint v hv v hv
  have hself : star (o : E) = (o : E) := by rw [← ho, ← herm_eq]
  rcases htr with ⟨k, hk⟩ | ⟨ω, hω⟩
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * (k + 1) := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (k + 1) * (k + 1) := ⟨_, rfl⟩
    have hmE : (M : E) = 2 * ((k : E) + 1) := by rw [hM]; push_cast; ring
    have hNE : (N : E) = 2 * ((k : E) + 1) * ((k : E) + 1) := by rw [hN]; push_cast; ring
    have hmg : (M : E) = (g : E) + 1 := by rw [hmE, hk]; ring
    refine ⟨cj (M : 𝓞 E) • v, Λ.smul_mem _ hv, -((N : 𝓞 E) * o), ?_, fun c hcZ => ?_, fun c hcZ => ?_⟩
    · rw [hT_cj_left, hT_osmul_right, coe_cj, ho]
      simp only [coe_nat, map_neg, map_mul, map_natCast, star_neg, star_mul', hself, star_natCast]
      rw [hNE, hmE]; ring
    · rw [hT_cj_left, hZ c hcZ, mul_zero]
    · obtain ⟨q, hq⟩ := hc c hcZ
      refine ⟨t c + (M : 𝓞 E) * q, ?_⟩
      rw [hT_cj_left, hq]
      simp only [coe_nat, map_add, map_mul, map_natCast]
      linear_combination ((t c : E) + (g : E) * (q : E) - (g : E) * (q : E)) * hmg
  · refine ⟨v, hv, -(ω * o), ?_, hZ, hc⟩
    rw [ho]
    simp only [map_neg, map_mul, star_neg, star_mul', hself]
    linear_combination (-(o : E)) * hω
end PI.NRL
