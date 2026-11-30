-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.dep_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:38.545486+00:00
-- url     : https://prove2.me/submissions/9e951caa-d7aa-4bba-b5f8-b1cfa57f9e25

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_eI
import Theorems.hex_86.hex_78.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_esI
import Theorems.hex_c7.hex_47.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_wI
import Theorems.hex_00.hex_04.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_eI
import Theorems.hex_b9.hex_d7.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_esI
import Theorems.hex_b9.hex_40.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_eI
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_wI
import Theorems.hex_f5.hex_b9.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_esI
import Theorems.hex_4f.hex_5c.Thm_GlobalTheory_SnMass_VolN_DepCoords_idx_cases
import Theorems.hex_f4.hex_73.Thm_GlobalTheory_SnMass_VolN_DepCoords_mirror
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_SnMass_VolN_DepCoords_mirror_zero
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_ne
import Theorems.hex_1a.hex_02.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_ne_wI
import Theorems.hex_84.hex_35.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_ne_esI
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
theorem _root_.solution {x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hx : x ∈ Nset k r) {d : ℕ}
    (h1 : 1 ≤ d) (hd : Dep k r d (x - 1))
    (hf : ∀ β : Bk r, degB r β < d + 1 → cM k r β (Matrix.of.symm x) = 0) : Dep k r (d + 1) (x - 1) := by
  obtain ⟨hU, -⟩ := hx
  have hsub : ∀ i j : Fin (2 * r + k + 1), i ≠ j → (x - 1) i j = x i j := fun i j h => by
    rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
  have fU : ∀ a b : Fin r, a < b → b.val - a.val < d + 1 → (x - 1) (eI k r a) (eI k r b) = 0 := by
    intro a b hab hdeg
    have h := hf (Sum.inl ⟨(a, b), hab⟩) hdeg
    have h' : x (eI k r a) (eI k r b) = 0 := h
    rw [hsub _ _ (eI_ne (ne_of_lt hab)), h']
  have fH : ∀ (a : Fin r) (l : Fin (k + 1)), r - a.val < d + 1 → (x - 1) (eI k r a) (wI k r l) = 0 := by
    intro a l hdeg
    have h := hf (Sum.inr (Sum.inl a)) hdeg
    have h' : (fun j => x (eI k r a) (wI k r j)) = (0 : Fin (k + 1) → ℂ) := h
    rw [hsub _ _ (eI_ne_wI a l)]
    exact congrFun h' l
  have fC : ∀ a b : Fin r, a < b → 2 * r - a.val - b.val < d + 1 →
      (x - 1) (eI k r a) (esI k r b) = 0 := by
    intro a b hab hdeg
    have h := hf (Sum.inr (Sum.inr (Sum.inl ⟨(a, b), hab⟩))) hdeg
    have h' : x (eI k r a) (esI k r b) = 0 := h
    rw [hsub _ _ (eI_ne_esI a b), h']
  have fD : ∀ a : Fin r, 2 * r - 2 * a.val = d → (x - 1) (eI k r a) (esI k r a) = 0 := by
    intro a hdeg
    have ha := a.isLt
    have h := hf (Sum.inr (Sum.inr (Sum.inr a))) (show 2 * r - 2 * a.val < d + 1 by omega)
    have him : (x (eI k r a) (esI k r a)).im = 0 := h
    have hab : pos k r (esI k r a) = pos k r (eI k r a) + d := by
      rw [pos_esI, pos_eI]
      omega
    have hm := mirror hU h1 hd hab
    rw [mir_esI, mir_eI, sg_esI, sg_eI, mul_one, one_mul, hsub _ _ (eI_ne_esI a a)] at hm
    rw [hsub _ _ (eI_ne_esI a a)]
    apply Complex.ext
    · have hre := congrArg Complex.re hm
      simp at hre
      rw [Complex.zero_re]
      linarith
    · rw [Complex.zero_im]
      exact him
  have hd' := hd
  unfold Dep at hd' ⊢
  intro i j hij
  by_cases hlt : pos k r j < pos k r i + d
  · exact hd' i j hlt
  have heq : pos k r j = pos k r i + d := by omega
  rcases idx_cases i with ⟨a, rfl⟩ | ⟨l, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases idx_cases j with ⟨b, rfl⟩ | ⟨m, rfl⟩ | ⟨b, rfl⟩
  · have hn := heq
    rw [pos_eI, pos_eI] at hn
    exact fU a b (show a.val < b.val by omega) (by omega)
  · have hn := heq
    rw [pos_wI, pos_eI] at hn
    exact fH a m (by omega)
  · have hn := heq
    rw [pos_esI, pos_eI] at hn
    have ha := a.isLt
    have hb := b.isLt
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact fC a b h (by omega)
    · have : a = b := Fin.ext h
      subst this
      exact fD _ (by omega)
    · apply mirror_zero hU h1 hd heq
      rw [mir_esI, mir_eI]
      exact fC b a h (by omega)
  · have hn := heq
    rw [pos_eI, pos_wI] at hn
    have := b.isLt
    omega
  · have hn := heq
    rw [pos_wI, pos_wI] at hn
    omega
  · have hn := heq
    rw [pos_esI, pos_wI] at hn
    have := b.isLt
    apply mirror_zero hU h1 hd heq
    rw [mir_esI, mir_wI]
    exact fH b l (by omega)
  · have hn := heq
    rw [pos_eI, pos_esI] at hn
    have := a.isLt
    have := b.isLt
    omega
  · have hn := heq
    rw [pos_wI, pos_esI] at hn
    have := a.isLt
    omega
  · have hn := heq
    rw [pos_esI, pos_esI] at hn
    have := a.isLt
    have := b.isLt
    apply mirror_zero hU h1 hd heq
    rw [mir_esI, mir_esI]
    exact fU b a (show b.val < a.val by omega) (by omega)
end GlobalTheory.SnMass.VolN.DepCoords
