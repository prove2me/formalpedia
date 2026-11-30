-- Prove2me | solution 1 for Formalism.MainNotions.N.Inst.inj_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:32.241573+00:00
-- url     : https://prove2.me/submissions/d9708e51-d89d-4413-8df0-27a31634ea5a

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace Formalism.MainNotions.N.Inst
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] {t : ℕ} {F : Type} [Fintype F]
    (Φ : F → (Fin t → A)) (hinj : Function.Injective Φ) (P : Polynomial A)
    (hP : ∀ x, ∏ c, (Polynomial.X - Polynomial.C (Φ x c)) = P)
    (hcard : t.factorial ≤ Fintype.card F) (x : F) : Function.Injective (Φ x) := by
  classical
  by_contra hni
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, Φ x i = Φ x j ∧ i ≠ j := by
    unfold Function.Injective at hni
    push_neg at hni
    exact hni
  have hroot : ∀ z, Multiset.map (Φ z) Finset.univ.val = P.roots := by
    intro z
    have hm : (Finset.univ.val.map fun c => Polynomial.X - Polynomial.C (Φ z c)) =
        (Finset.univ.val.map (Φ z)).map fun a => Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]
      rfl
    rw [← hP z, Finset.prod_eq_multiset_prod, hm, Polynomial.roots_multiset_prod_X_sub_C]
  have hperm : ∀ y, ∃ σ : Fin t ≃ Fin t, ∀ c, Φ y c = Φ x (σ c) := by
    intro y
    have hcd : ∀ a, Fintype.card {c // Φ y c = a} = Fintype.card {c // Φ x c = a} := by
      intro a
      have h := congrArg (Multiset.count a) ((hroot y).trans (hroot x).symm)
      rw [Multiset.count_map, Multiset.count_map] at h
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun c => eq_comm (a := Φ y c) (b := a)),
        Fintype.card_congr (Equiv.subtypeEquivRight fun c => eq_comm (a := Φ x c) (b := a)),
        Fintype.card_subtype, Fintype.card_subtype]
      rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
      convert h
    exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcd a),
      fun c => (Equiv.ofFiberEquiv_map _ c).symm⟩
  choose σ hσ using hperm
  let τ : F → Equiv.Perm (Fin t) := fun y => if σ y = Equiv.swap i j then 1 else σ y
  have hswap : ∀ c, Φ x (Equiv.swap i j c) = Φ x c := by
    intro c
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hij]
    · rw [h2, hij]
    · rfl
  have hsw : (Equiv.swap i j : Equiv.Perm (Fin t)) ≠ 1 := by
    intro h
    have h1 := congrArg (fun f : Equiv.Perm (Fin t) => f i) h
    have h2 : j = i := by simpa using h1
    exact hne h2.symm
  have hτv : ∀ y c, Φ y c = Φ x (τ y c) := by
    intro y c
    by_cases h : σ y = Equiv.swap i j
    · dsimp only [τ]
      rw [if_pos h, hσ y c, h]
      exact hswap c
    · dsimp only [τ]
      rw [if_neg h, hσ y c]
  have hτne : ∀ y, τ y ≠ Equiv.swap i j := by
    intro y
    by_cases h : σ y = Equiv.swap i j
    · dsimp only [τ]
      rw [if_pos h]
      exact hsw.symm
    · dsimp only [τ]
      rw [if_neg h]
      exact h
  have hτinj : Function.Injective τ := by
    intro y y' h
    apply hinj
    funext c
    rw [hτv y c, hτv y' c, h]
  have hlt := Fintype.card_lt_of_injective_not_surjective τ hτinj
    (fun hs => by
      obtain ⟨y, hy⟩ := hs (Equiv.swap i j)
      exact hτne y hy)
  rw [Fintype.card_perm, Fintype.card_fin] at hlt
  omega
end Formalism.MainNotions.N.Inst
