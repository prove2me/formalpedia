-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.row_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:47.062338+00:00
-- url     : https://prove2.me/submissions/853ce7b1-aba9-4dab-b8a5-ee76e239795b

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_eI
import Theorems.hex_86.hex_78.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_esI
import Theorems.hex_c7.hex_47.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_wI
import Theorems.hex_09.hex_63.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_val
import Theorems.hex_04.hex_54.Thm_GlobalTheory_SnMass_VolN_DepCoords_wI_val
import Theorems.hex_cf.hex_ad.Thm_GlobalTheory_SnMass_VolN_DepCoords_esI_val
import Theorems.hex_00.hex_04.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_eI
import Theorems.hex_b9.hex_d7.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_esI
import Theorems.hex_f0.hex_76.Thm_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_SnMass_VolN_DepCoords_un_entry
import Theorems.hex_4f.hex_5c.Thm_GlobalTheory_SnMass_VolN_DepCoords_idx_cases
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
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
namespace GlobalTheory.SnMass.VolN.DepCoords
theorem _root_.solution {x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hx : x ∈ Nset k r) (n : ℕ) :
    ∀ (s : Fin r), s.val = n → ∀ t : Fin r, s ≤ t →
      x (esI k r s) (esI k r t) = if s = t then 1 else 0 := by
  obtain ⟨hU, hcol, -⟩ := hx
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs t hst
  have hsl := s.isLt
  have htl := t.isLt
  have hst' : s.val ≤ t.val := hst
  have e := un_entry hU (eI k r s) (esI k r t)
  rw [Hpk_apply, mir_eI, sg_eI] at e
  have hsum : ∑ l, star (x (mir k r l) (eI k r s)) * sg k r l * x l (esI k r t) =
      x (esI k r s) (esI k r t) := by
    rw [Finset.sum_eq_single (esI k r s)]
    · rw [mir_esI, sg_esI, hcol s (eI k r s) (le_of_eq (eI_val s).symm)]
      simp
    · intro l _ hl
      rcases idx_cases l with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩
      · have hal := a.isLt
        rw [mir_eI, hcol s (esI k r a) (by rw [esI_val]; omega)]
        rw [if_neg (fun h' => by have := congrArg Fin.val h'; rw [esI_val, eI_val] at this; omega)]
        simp
      · have hjl := j.isLt
        rw [mir_wI, hcol s (wI k r j) (by rw [wI_val]; omega)]
        rw [if_neg (fun h' => by have := congrArg Fin.val h'; rw [wI_val, eI_val] at this; omega)]
        simp
      · have ha : a ≠ s := fun h => hl (by rw [h])
        have hav : a.val ≠ s.val := fun h => ha (Fin.ext h)
        rw [mir_esI]
        rcases Nat.lt_or_gt_of_ne hav with h | h
        · rw [ih a.val (by omega) a rfl t (show a.val ≤ t.val by omega)]
          rw [if_neg (fun h' => by have := congrArg Fin.val h'; omega)]
          simp
        · rw [hcol s (eI k r a) (by rw [eI_val]; omega)]
          rw [if_neg (fun h' => by have := congrArg Fin.val h'; rw [eI_val, eI_val] at this; omega)]
          simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum] at e
  rw [e]
  by_cases h : s = t
  · subst h
    simp
  · have h' : ¬ esI k r t = esI k r s := fun h' => h (Fin.ext (by
      have := congrArg Fin.val h'
      rw [esI_val, esI_val] at this
      omega))
    rw [if_neg h, if_neg h']
end GlobalTheory.SnMass.VolN.DepCoords
