-- Prove2me | solution 1 for GlobalTheory.LowDet.generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:34:18.461737+00:00
-- url     : https://prove2.me/submissions/c425a596-4737-47c6-b9ee-1098041a8b3e

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
import Theorems.hex_39.hex_9d.Thm_GlobalTheory_LowDet_mem_rows
import Theorems.hex_55.hex_9c.Thm_GlobalTheory_LowDet_lift_mod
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
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {A B m n : Type} [CommRing A] [CommRing B] [Fintype m] [Fintype n] (π : B →+* A) (x y : B)
  (hπ : Function.Surjective π) (hker : ∀ b, π b = 0 → b ∈ Ideal.span {x, y}) (G : Matrix m n B) (P : Matrix n n B)
include hπ hker
namespace GlobalTheory.LowDet
theorem _root_.solution (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : ∀ v₀ : n → A, ∃ w₀, v₀ - w₀ ᵥ* G.map π ∈ what₂ (P.map π)) (v : n → B) :
    ∃ w z, v = w ᵥ* G + z ᵥ* P := by
  classical
  have hI : Ideal.span {x, y} ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_le]
    rintro b (rfl | rfl)
    · exact Ideal.radical_le_jacobson (mem_nilradical.2 hx)
    · exact Ideal.radical_le_jacobson (mem_nilradical.2 hy)
  have htop : (⊤ : Submodule B (n → B)) ≤ what₂ G ⊔ what₂ P := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI
    intro v _
    obtain ⟨w₀, hw₀⟩ := h (π ∘ v)
    obtain ⟨w, z, p, q, -, hv⟩ := lift_mod π x y hπ hker G P v w₀ hw₀
    rw [hv]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left ((mem_rows G _).2 ⟨w, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ((mem_rows P _).2 ⟨z, rfl⟩))
    · exact Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
    · exact Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (htop Submodule.mem_top : v ∈ what₂ G ⊔ what₂ P)
  obtain ⟨w, rfl⟩ := (mem_rows G a).1 ha
  obtain ⟨z, rfl⟩ := (mem_rows P b).1 hb
  exact ⟨w, z, hab.symm⟩
end GlobalTheory.LowDet
