-- Prove2me | solution 1 for GlobalTheory.TiltAlgClosed.roots_modP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:41:33.677464+00:00
-- url     : https://prove2.me/submissions/0a2b4f9d-4112-4fe1-954e-134259e5a9ac

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Theorems.hex_d9.hex_8d.Thm_GlobalTheory_TiltAlgClosed_exists_prod_dvd_pow
import Theorems.hex_d3.hex_f5.Thm_GlobalTheory_TiltAlgClosed_splits_of_monic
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
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
variable {O : Type*} (K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)]
include K
namespace GlobalTheory.TiltAlgClosed
theorem _root_.solution {g : (ModP O p)[X]} (hg : g.Monic) {d : ℕ} (hd : g.natDegree = d)
    (hd0 : d ≠ 0) :
    (∃ x, g.eval x = 0) ∧ {y | ∃ x, g.eval x = 0 ∧ y = x ^ p ^ d}.Finite := by
  classical
  have hl : g ∈ Polynomial.lifts (Ideal.Quotient.mk (span {(p : O)})) :=
    (Polynomial.mem_lifts _).mpr
      (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g)
  obtain ⟨f, rfl, hdeg, hf⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hg
  have hs := splits_of_monic O K hf
  have hcard : Multiset.card f.roots = d := by
    rw [← hs.natDegree_eq_card_roots, hdeg, hd]
  have hev : ∀ x : O, (f.map (Ideal.Quotient.mk (span {(p : O)}))).eval
      (Ideal.Quotient.mk (span {(p : O)}) x) = Ideal.Quotient.mk (span {(p : O)}) (f.eval x) := by
    intro x
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  constructor
  · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard ▸ Nat.pos_of_ne_zero hd0)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [hev, ((Polynomial.mem_roots hf.ne_zero).mp ha).eq_zero, map_zero]
  · refine ((f.roots.toFinset.finite_toSet).image
      (fun a => (Ideal.Quotient.mk (span {(p : O)}) a : ModP O p) ^ p ^ d)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hev, hs.eval_eq_prod_roots_of_monic hf, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton] at hx
    rcases exists_prod_dvd_pow (f.roots.map (x - ·)) with h0 | ⟨c, hc, hdvd⟩
    · have := congrArg Multiset.card h0
      rw [Multiset.card_map, hcard] at this
      exact absurd this hd0
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
      rw [Multiset.card_map, hcard] at hdvd
      refine ⟨a, by simpa using ha, ?_⟩
      have hle : d ≤ p ^ d := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      have h1 : (p : O) ∣ (x - a) ^ p ^ d := (hx.trans hdvd).trans (pow_dvd_pow _ hle)
      rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub] at h1
      have h2 := sub_pow_char_pow (R := ModP O p) (p := p) (n := d)
        (Ideal.Quotient.mk (span {(p : O)}) x) (Ideal.Quotient.mk (span {(p : O)}) a)
      exact (sub_eq_zero.mp (h2.symm.trans h1)).symm
end GlobalTheory.TiltAlgClosed
