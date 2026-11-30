-- Prove2me | solution 1 for GlobalTheory.TateTop.Gen.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:46:57.234884+00:00
-- url     : https://prove2.me/submissions/a957b2c9-4bc4-472b-b00a-449b6c7b7f65

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_f6.hex_07.Thm_GlobalTheory_TateTop_dvd_iff_toZModPow
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_TateTop_Gen_mono
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
namespace Gen
theorem _root_.solution [ContinuousMul G] (hχ : Continuous fun g => (χ g : ℤ_[l])) {c c' : G × G → ℤ_[l]}
    (h : Gen χ r c) (h' : Gen χ (r + 1) c') :
    ∃ c'' : G × G → ℤ_[l], Gen χ (r + 1) c'' ∧ ∀ p, (l : ℤ_[l]) ^ r ∣ c'' p - c p := by
  have hl : l.Prime := Fact.out
  rcases r with _ | r
  · exact ⟨c', h', fun p => by simp⟩
  have : NeZero (l ^ (r + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  set π : ℤ_[l] →+* ZMod (l ^ (r + 1)) := PadicInt.toZModPow (r + 1) with hπ
  let : Module ℤ_[l] (ZMod (l ^ (r + 1))) := Module.compHom _ π
  have hs : ∀ (a : ℤ_[l]) (m : ZMod (l ^ (r + 1))), a • m = π a * m := fun _ _ => rfl
  have h0 : π ((l : ℤ_[l]) ^ (r + 1)) = 0 := (dvd_iff_toZModPow _).1 dvd_rfl
  have hM : ∀ m : ZMod (l ^ (r + 1)), (l : ℤ_[l]) ^ (r + 1) • m = 0 := fun m => by
    rw [hs, h0, zero_mul]
  obtain ⟨h1, -, h3⟩ := h _ hM
  obtain ⟨x, b, hb, hx⟩ := (h'.mono _ hM).2.1 _ (h1 1)
  simp only [cob, hs, mul_one] at hx
  have hu : IsUnit ((x.val : ℕ) : ℤ_[l]) := by
    by_contra hu
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 hu)
    have hw' := congrArg π hw
    rw [map_natCast, ZMod.natCast_zmod_val, map_mul] at hw'
    have h4 := h3 (π ((l : ℤ_[l]) ^ r)) (fun g => π ((l : ℤ_[l]) ^ r) * b g)
      (hb.comp fun a => π ((l : ℤ_[l]) ^ r) * a) fun p => by
        simp only [cob, hs]
        rw [pow_succ (l : ℤ_[l]), map_mul] at h0
        rw [hx p, hw']
        linear_combination π (c' p) * π w * h0
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hl.one_lt] at h4
    omega
  refine ⟨_, h'.twist hχ hu (β := fun g => (((b g).val : ℕ) : ℤ_[l]))
    (hb.comp fun a => ((a.val : ℕ) : ℤ_[l])), fun p => ?_⟩
  rw [dvd_iff_toZModPow, ← hπ]
  simp only [cob, smul_eq_mul, map_sub, map_add, map_mul π, map_natCast, ZMod.natCast_zmod_val, hx p,
    sub_self]
end Gen
end GlobalTheory.TateTop
