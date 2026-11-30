-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:30.254116+00:00
-- url     : https://prove2.me/submissions/bbdbb6eb-1749-4569-b02a-df6565403a1d

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_1c.hex_70.Thm_UpperTheory_G2_RowLab_Hyp_mm_neg
import Theorems.hex_93.hex_85.Thm_UpperTheory_G2_RowLab_Hyp_mm_l
import Theorems.hex_bb.hex_7e.Thm_UpperTheory_G2_RowLab_Hyp_mm_pow_iff
import Theorems.hex_30.hex_1a.Thm_UpperTheory_G2_RowLab_Hyp_eq_zero_of_ge
import Theorems.hex_30.hex_64.Thm_UpperTheory_G2_RowLab_Hyp_not_mm_two
import Theorems.hex_8b.hex_13.Thm_UpperTheory_G2_RowLab_Hyp_resIdeal_prime
import Theorems.hex_c7.hex_3b.Thm_UpperTheory_G2_RowLab_Hyp_exists_pow_le
import Theorems.hex_38.hex_c3.Thm_UpperTheory_G2_RowLab_Hyp_exists_seq
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Hyp
namespace UpperTheory.G2.RowLab.Hyp
theorem _root_.solution {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C] (V : VF C)
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) (h2 : V.l ≠ 2)
    {d : ℕ} [NeZero d] (em : ZMod d → 𝓞 E →+* C) (hi : ∀ a x, V.Ge 0 (em a x)) (hd : ZMod d)
    (s : 𝓞 E →+* 𝓞 E) (hs : ∀ x, s (s x) = x) (hconj : ∀ a x, em (a + hd) x = em a (s x))
    (hfrob : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) (hsep : ∃ x, V.v (em 0 x - em hd x) = 0) :
    ∃ ζ : ZMod d → C, (∀ a, ζ (a + hd) * ζ a = -1) ∧ ∀ N : ℕ, ∃ z : 𝓞 E, ∀ a, V.Ge N (ζ a - em a z) := by
  have hstep : ∀ a x, V.MM (em (a + 1) x) ↔ V.MM (em a x) := by
    intro a x
    rw [← mm_pow_iff (hi a x) V.l_prime.ne_zero]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa using mm_add h (mm_neg (hfrob a x))
    · simpa using mm_add (hfrob a x) h
  have hall : ∀ a x, V.MM (em a x) ↔ V.MM (em 0 x) := by
    intro a x
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  set P := resIdeal V (em 0) (hi 0) with hP
  have hmem : ∀ x, x ∈ P ↔ V.MM (em 0 x) := fun x => Iff.rfl
  have hne : P ≠ ⊥ := by
    intro h
    have h1 : ((V.l : ℕ) : 𝓞 E) ∈ P := by rw [hmem, map_natCast]; exact mm_l
    rw [h, Ideal.mem_bot] at h1
    exact V.l_prime.ne_zero (by exact_mod_cast h1)
  have : P.IsMaximal := (resIdeal_prime V (em 0) (hi 0)).isMaximal hne
  have : Finite (𝓞 E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hne
  obtain ⟨z, hz1, hz2⟩ := exists_seq s hs P
    (fun x hx => by rw [hmem, ← hconj, hall]; exact hx)
    (by
      obtain ⟨x, hx⟩ := hsep
      refine ⟨x, fun h => ?_⟩
      rw [hmem, map_sub, ← hconj, zero_add] at h
      have h' := mm_neg h
      rw [neg_sub] at h'
      exact absurd hx (ne_of_gt h'))
    (by rw [hmem, map_ofNat]; exact not_mm_two h2)
  obtain ⟨e, he⟩ := exists_pow_le V em hi P (fun x hx a => (hall a x).mpr hx)
  have hlim : ∀ a, ∃ x, ∀ n : ℕ, V.Ge n (x - em a (z (e * n))) := fun a =>
    hc _ fun n => by
      rw [← map_sub, mul_add]
      exact he n (hz2 _ _) a
  choose ζ hζ using hlim
  refine ⟨ζ, fun a => ?_, fun N => ⟨z (e * N), fun a => hζ a N⟩⟩
  rw [← add_eq_zero_iff_eq_neg]
  refine eq_zero_of_ge (V := V) fun n => ?_
  have hint : V.Ge 0 (ζ a) := by
    have := ((hζ a 0).mono (by simp)).add (hi a (z (e * 0)))
    simpa using this
  have h3 : V.Ge n (em a (z (e * n) * s (z (e * n)) + 1)) := he n (hz1 _) a
  rw [map_add, map_mul, map_one, ← hconj] at h3
  have h4 := (h3.add (hint.mul_int (hζ (a + hd) n))).add ((hi (a + hd) (z (e * n))).mul_int (hζ a n))
  convert h4 using 1
  ring
end UpperTheory.G2.RowLab.Hyp
