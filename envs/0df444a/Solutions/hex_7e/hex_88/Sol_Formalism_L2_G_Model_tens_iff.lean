-- Prove2me | solution 1 for Formalism.L2.G.Model.tens_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:15.343352+00:00
-- url     : https://prove2.me/submissions/d56939e5-3778-45f7-b738-a1e9fc017e4f

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_1a.hex_5c.Thm_Formalism_L2_G_Model_map_embS
import Theorems.hex_00.hex_f4.Thm_Formalism_L2_G_Model_fl_map_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a7.hex_5c.Thm_Formalism_L2_G_Model_Lin_emb
import Theorems.hex_13.hex_1b.Thm_Formalism_L2_G_Model_Th0_emb
import Theorems.hex_4a.hex_7b.Thm_Formalism_L2_G_Model_mono_factor
import Theorems.hex_45.hex_79.Thm_Formalism_L2_G_Model_partS_Hd
import Theorems.hex_fd.hex_b0.Thm_Formalism_L2_G_Model_prod_emb_Pol
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution (R K : Type) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ) (vec : S → Bool) (d : S → ℕ)
    (N : S → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (M : S → Submodule R (MvPolynomial (Fin (m + 1) × Fin (m + 1)) K))
    (hM : ∀ s x, x ∈ M s ↔ ∃ P ∈ Hd R (m + 1) (d s),
      x = theta K m (vec s) (lin (N s) (map (algebraMap R K) P)))
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) K) :
    x ∈ tensorLat R K M ↔
      ∃ F ∈ Pol R (m + 1) d, x = Th0 K m vec (Lin N (map (algebraMap R K) F)) := by
  constructor
  · intro hx
    unfold tensorLat at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      have h1 := fun s => (hM s (F s)).1 (hF s)
      choose P hP1 hP2 using h1
      refine ⟨∏ s, embS R s (P s), prod_emb_Pol d P hP1, ?_⟩
      rw [map_prod, map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro s _
      rw [map_embS, Lin_emb, Th0_emb, ← hP2 s]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨F, hF, rfl⟩ := hx
      obtain ⟨G, hG, rfl⟩ := hy
      exact ⟨F + G, Submodule.add_mem _ hF hG, by simp only [map_add]⟩
    | smul a x _ hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      refine ⟨a • F, Submodule.smul_mem _ _ hF, ?_⟩
      rw [fl_map_smul, ← algebraMap_smul K a (map (algebraMap R K) F), map_smul, map_smul, algebraMap_smul]
  · rintro ⟨F, hF, rfl⟩
    unfold Formalism.MainNotions.G.Pol at hF
    rw [restrictSupport_eq_span] at hF
    induction hF using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨μ, hμ, rfl⟩ := hy
      beta_reduce
      rw [mono_factor, map_prod, map_prod, map_prod]
      apply Submodule.subset_span
      refine ⟨fun s => theta K m (vec s) (lin (N s) (map (algebraMap R K) (monomial (partS μ s) 1))),
        fun s => (hM s _).2 ⟨_, partS_Hd R d μ hμ s, rfl⟩, ?_⟩
      apply Finset.prod_congr rfl
      intro s _
      rw [map_embS, Lin_emb, Th0_emb]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [fl_map_smul, ← algebraMap_smul K a (map (algebraMap R K) x), map_smul, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ _ hx
end Formalism.L2.G.Model
