-- Prove2me | solution 1 for GlobalTheory.PlaceProj.eq_em_of_not_mm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:43.271464+00:00
-- url     : https://prove2.me/submissions/623532a6-b273-4aee-8a84-7947ee6e1918

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_37.hex_12.Thm_GlobalTheory_PlaceProj_mm_neg
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_PlaceProj_ge_of_mm
import Theorems.hex_96.hex_98.Thm_GlobalTheory_PlaceProj_mm_l
import Theorems.hex_b3.hex_c3.Thm_GlobalTheory_PlaceProj_mm_l_mul
import Theorems.hex_63.hex_47.Thm_GlobalTheory_PlaceProj_not_mm_of_v
import Theorems.hex_82.hex_fd.Thm_GlobalTheory_PlaceProj_twisted_der_eq_zero
import Theorems.hex_c4.hex_6a.Thm_GlobalTheory_PlaceProj_hom_eq_of_ker
import Theorems.hex_0e.hex_57.Thm_GlobalTheory_PlaceProj_red_eq
import Theorems.hex_9a.hex_b6.Thm_GlobalTheory_PlaceProj_red_eq_zero
import Theorems.hex_a6.hex_d4.Thm_GlobalTheory_PlaceProj_frob_iter
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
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
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace GlobalTheory.PlaceProj
theorem _root_.solution (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l))
    (hsep : ∀ a a', a ≠ a' → ∃ x, V.v (em a x - em a' x) = 0) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hε1 : ∀ a, V.MM (em a ε - 1)) (hεP : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (ψ : O →+* C) (hψ : ∀ x, V.Ge 0 (ψ x)) (h : ¬ V.MM (ψ ε)) : ∃ a, ψ = em a := by
  have hu := v_eq_zero_of_not_mm (hψ ε) h
  have hq : ∀ a x, V.MM (em a (x ^ V.l ^ d - x)) := fun a x => by
    have := mm_neg (frob_iter em hint hfr a x d)
    simpa using this
  have hall : ∀ x, V.MM (em 0 x) → ∀ a, V.MM (em a x) := fun x hx a => by
    have h1 := frob_iter em hint hfr 0 x a.val
    rw [zero_add, ZMod.natCast_zmod_val] at h1
    obtain ⟨m, hm⟩ : ∃ m, V.l ^ a.val = m + 1 := ⟨V.l ^ a.val - 1, by
      have := pow_pos V.l_prime.pos a.val; omega⟩
    rw [hm] at h1
    have := mm_add h1 (mm_mul ((hint 0 x).pow m) hx)
    convert this using 1; ring
  haveI : CharP (intRing V ⧸ maxId V) V.l := by
    rw [CharP.charP_iff_prime_eq_zero V.l_prime]
    rw [← map_natCast (Ideal.Quotient.mk (maxId V)), Ideal.Quotient.eq_zero_iff_mem]
    show V.MM _
    simpa using mm_l
  obtain ⟨a, ha⟩ := hom_eq_of_ker V.l V.l_prime (fun a => red (em a) (hint a)) (fun a a' haa => by
      by_contra hne
      obtain ⟨x, hx⟩ := hsep a a' hne
      exact not_mm_of_v hx ((red_eq _ _ _ _).1 (RingHom.congr_fun haa x))) 0
    (fun x => by
      rw [Nat.card_zmod, ← map_pow, red_eq]
      simpa using hq 0 x)
    (fun a x hx => (red_eq_zero _ _).2 (hall x ((red_eq_zero _ _).1 hx) a)) (red ψ hψ)
    (fun x hx => by
      rw [red_eq_zero] at hx ⊢
      obtain ⟨y, hy⟩ := hεP x (hall x hx)
      apply mm_of_unit_mul hu
      rw [← map_mul, hy, map_mul, map_natCast]
      exact mm_l_mul (hψ y))
  refine ⟨a, RingHom.ext fun x => sub_eq_zero.1 ?_⟩
  have hc : ∀ x, V.MM (ψ x - em a x) := fun x => (red_eq _ _ _ _).1 (RingHom.congr_fun ha x)
  exact twisted_der_eq_zero ψ (em a) hψ (hint a) hc ε hε (hε1 a) d (NeZero.ne d)
    (fun x => hεP _ fun a => hq a x) (ψ.toAddMonoidHom - (em a).toAddMonoidHom)
    (fun x y => by simp; ring) 0 (fun x => ge_of_mm (hc x)) x
end GlobalTheory.PlaceProj
