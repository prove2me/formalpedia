-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_diag_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:38.996611+00:00
-- url     : https://prove2.me/submissions/fc9891dc-d790-4097-9255-f992b6bae95e

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_8a.hex_86.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_weight_cast
import Theorems.hex_2d.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_applyWord_homog
import Theorems.hex_3f.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowDeg_le
import Theorems.hex_11.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowDeg_eq_weight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_e6.hex_48.Thm_Formalism_GradedWeylDivisibility_rowActDiagWeight
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {K : Type} [Field K] {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) (hn0 : 0 < n)
    (w : List (Fin r × Fin r × ℕ)) (j : Fin r) (p : K) (hp : p ≠ 0) :
    ∃ e : ℕ, e ≤ ν ⟨0, hn0⟩ ∧
      p ^ ν ⟨0, hn0⟩ • Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j p⁻¹))
          (MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν))) =
        p ^ (ν ⟨0, hn0⟩ - e) • MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν)) := by
  set g := Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν) with hg_def
  by_cases hg0 : g = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [hg0]; simp
  obtain ⟨m, hm⟩ : ∃ m, m ∈ g.support := by
    by_contra h
    push Not at h
    exact hg0 (MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
  obtain ⟨μ, hμ⟩ := bwA_applyWord_homog (R := ℤ) hn ν hν w
  set μN := Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) m with hμN
  have hhom : MvPolynomial.IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n) (MvPolynomial.map (Int.castRingHom K) g) μN := by
    intro m' hm'
    rw [MvPolynomial.coeff_map] at hm'
    have h1 : MvPolynomial.coeff m' g ≠ 0 := fun h => hm' (by rw [h]; simp)
    have e1 := hμ h1
    have e2 := hμ (MvPolynomial.mem_support_iff.1 hm)
    rw [bwA_weight_cast] at e1 e2
    rw [← e2] at e1
    funext i
    exact_mod_cast congrFun e1 i
  have hdw := Formalism.GradedWeylDivisibility.rowActDiagWeight K r n (Function.update 1 j p⁻¹) μN _ hhom
  have hprod : (∏ a, (Function.update (1 : Fin r → K) j p⁻¹ a) ^ μN a) = p⁻¹ ^ μN j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [Function.update_of_ne hb]
    · simp
  have hmem : g ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ r n ν :=
    Formalism.GradedWeylDivisibility.weylLeDual ℤ r n hn ν hν (Submodule.subset_span ⟨w, rfl⟩)
  have hle := bwA_rowDeg_le hn ν hν g hmem m hm j
  rw [bwA_rowDeg_eq_weight] at hle
  have hnu : Formalism.GradedWeylDivisibility.rowNu (r := r) ν ⟨0, by have := j.2; omega⟩ = ν ⟨0, hn0⟩ := by
    unfold Formalism.GradedWeylDivisibility.rowNu; rw [dif_pos hn0]
  rw [hnu] at hle
  refine ⟨μN j, hle, ?_⟩
  rw [hdw, hprod, smul_smul]
  congr 1
  rw [inv_pow]
  exact (pow_sub₀ _ hp hle).symm
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
