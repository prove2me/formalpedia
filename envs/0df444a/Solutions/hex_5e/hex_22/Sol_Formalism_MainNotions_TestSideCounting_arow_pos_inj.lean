-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.arow_pos_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:34.043227+00:00
-- url     : https://prove2.me/submissions/e70fca6f-8aef-4937-b364-310621525960

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Theorems.hex_95.hex_9f.Thm_Formalism_MainNotions_TestSideCounting_fr_pos_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_b1.hex_9f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_anti
import Theorems.hex_85.hex_da.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_get
import Theorems.hex_52.hex_7c.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_newer
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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


section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
section Inj
variable {n' r : ℕ} [NeZero n']
private theorem emod_eq_of_posOf_eq (n' : ℕ) [NeZero n'] {x y : ℤ} (h : posOf n' x = posOf n' y) :
    x % n' = y % n' := by
  have hpos : (0:ℤ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  simp only [posOf, Fin.mk.injEq] at h
  have hx0 := Int.emod_nonneg x hpos.ne'
  have hx1 := Int.emod_lt_of_pos x hpos
  have hy0 := Int.emod_nonneg y hpos.ne'
  have hy1 := Int.emod_lt_of_pos y hpos
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega
private theorem posOf_sub_mul_eq_and_even_iff (n' : ℕ) [NeZero n'] (hn : Even n') (x q : ℤ) :
    posOf n' (x - n' * q) = posOf n' x ∧ (Even (x - n' * q) ↔ Even x) := by
  have hn' : Even (n' : ℤ) := by exact_mod_cast hn
  constructor
  · simp [posOf, Int.sub_emod]
  · simp [Int.even_sub, Int.even_mul, hn']
private theorem arow_lt_self_of_valid {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁)
    (hn : Even n') (hr : 1 ≤ r) (s : ℤ) (l : ℕ) (hl : l < r) : Arow F s l < s := by
  rw [symbolGeneratorData.dv_Arow_get hV hn hr s l hl]
  generalize_proofs hp
  have hm := List.getElem_mem hp
  simp only [evensBefore, List.mem_reverse, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico] at hm
  exact hm.1.2
end Inj
end Formalism.MainNotions.TestSideCounting
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
variable {n' r : ℕ} [NeZero n']
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r} (hF : FramesOK TT L₁ L₂ N₁ G' F)
    (hn : Even n') (hG : G' ≤ n') (s : ℤ) : Function.Injective (fun l : Fin r => posOf n' (Arow F s l.val)) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    intro a
    exact a.elim0
  have hV := hF.2.1
  have h1 := fr_pos_inj hF hG 0
  have hpos : (0:ℤ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  have key : ∀ l l' : ℕ, l < l' → l' < r →
      posOf n' (Arow F s l) = posOf n' (Arow F s l') → False := by
    intro l l' hll hl' heq
    have hbc : Arow F s l' < Arow F s l := symbolGeneratorData.dv_Arow_anti hV hn hr0 s l l' hll hl'
    have hmod := emod_eq_of_posOf_eq n' heq
    have hdvd : (n' : ℤ) ∣ Arow F s l - Arow F s l' := Int.ModEq.dvd hmod.symm
    have hcb : (n' : ℤ) ≤ Arow F s l - Arow F s l' := Int.le_of_dvd (by omega) hdvd
    have hcs := arow_lt_self_of_valid hV hn hr0 s l (by omega)
    have hex : ∀ i : Fin r, ∃ m : Fin l', posOf n' (Arow F s m.val) = posOf n' (F.fr 0 i.val) := by
      intro i
      set b := Arow F s l'
      set x := F.fr 0 i.val
      have hq1 := Int.mul_ediv_add_emod (x - b - 1) n'
      have hq2 := Int.emod_nonneg (x - b - 1) hpos.ne'
      have hq3 := Int.emod_lt_of_pos (x - b - 1) hpos
      obtain ⟨hp1, hp2⟩ := posOf_sub_mul_eq_and_even_iff n' hn x ((x - b - 1) / n')
      have hTT := hV.2.2.2.2.1 0 i.val i.2
      have hlo : b < x - n' * ((x - b - 1) / n') := by
        generalize (n' : ℤ) * ((x - b - 1) / n') = m at hq1 ⊢
        generalize (x - b - 1) % (n' : ℤ) = e at hq1 hq2 hq3
        omega
      have hhi : x - n' * ((x - b - 1) / n') < s := by
        generalize (n' : ℤ) * ((x - b - 1) / n') = m at hq1 ⊢
        generalize (x - b - 1) % (n' : ℤ) = e at hq1 hq2 hq3
        omega
      obtain ⟨m, hm, hy⟩ := symbolGeneratorData.dv_Arow_newer hV hn hr0 s l' hl' (x - n' * ((x - b - 1) / n'))
        ⟨hp1 ▸ hTT.1, hp2.mpr hTT.2⟩ hhi hlo
      exact ⟨⟨m, hm⟩, by rw [← hy, hp1]⟩
    choose ψ hψ using hex
    have hinj : Function.Injective ψ := by
      intro i i' hii
      apply h1
      show posOf n' (F.fr 0 i.val) = posOf n' (F.fr 0 i'.val)
      rw [← hψ i, ← hψ i', hii]
    have := Fintype.card_le_of_injective ψ hinj
    simp at this
    omega
  intro a b hab
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h2 | h2
  · exact key a b h2 b.2 hab
  · exact key b a h2 a.2 hab.symm
end Formalism.MainNotions.TestSideCounting
