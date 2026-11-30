-- Prove2me | solution 1 for GlobalTheory.IwaInt.prod_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:54:47.933819+00:00
-- url     : https://prove2.me/submissions/33179751-b507-4c23-ba89-e53a9a6758df

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
namespace GlobalTheory.IwaInt
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (x : Fin n → ℝ), (∀ l, 0 < x l) →
    (∏ t : {t // pV ε t}, x t.1.2.1) = (∏ t : {t // pV ε t}, x t.1.1) ∧
    (∏ t : {t // pW ε t}, x t.1.2.1) / (∏ t : {t // pW ε t}, x t.1.1) = ∏ l, x l ^ (4 * Formalism.REAL.rhoC ε l) := by
  intro n ε x hx
  classical
  constructor
  · let e : {t // pV ε t} ≃ {t // pV ε t} :=
      { toFun := fun t => ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.symm⟩
        invFun := fun t => ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  · have hs : ∀ g : Fin n × Fin n × Bool → ℝ, (∏ t : {t // pW ε t}, g t.1) =
        ∏ i, ∏ j, ((if pW ε (i, j, true) then g (i, j, true) else 1) *
          (if pW ε (i, j, false) then g (i, j, false) else 1)) := fun g => by
      rw [← Finset.prod_subtype (Finset.univ.filter (pW ε)) (by simp) g, Finset.prod_filter,
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool]
    rw [hs fun t => x t.2.1, hs fun t => x t.1, Finset.prod_comm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    have h1 : ∀ i, ((if pW ε (i, l, true) then x l else 1) * (if pW ε (i, l, false) then x l else 1)) =
        (if l < i ∧ ε i = ε l then x l ^ 2 else 1) * (if i = l then x l else 1) := fun i => by
      rcases lt_trichotomy i l with h | h | h
      · simp [pW, h.ne, h.le, h.not_gt]
      · subst h; simp [pW]
      · by_cases he : ε i = ε l <;> simp [pW, h, h.ne', he, sq]
    have h2 : ∀ j, ((if pW ε (l, j, true) then x l else 1) * (if pW ε (l, j, false) then x l else 1)) =
        (if j < l ∧ ε j = ε l then x l ^ 2 else 1) * (if j = l then x l else 1) := fun i => by
      rcases lt_trichotomy i l with h | h | h
      · by_cases he : ε l = ε i
        · simp [pW, h, h.ne, he, sq]
        · have he' : ¬ ε i = ε l := fun a => he a.symm
          simp [pW, h, h.ne, he, he']
      · subst h; simp [pW]
      · simp [pW, h.ne, h.ne', h.le, h.not_gt]
    simp only [h1, h2, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
    have hl := hx l
    simp only [Formalism.REAL.rhoC]
    rw [mul_div_mul_right _ _ (by positivity), ← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_sub hl]
    congr 1
    push_cast
    ring
end GlobalTheory.IwaInt
