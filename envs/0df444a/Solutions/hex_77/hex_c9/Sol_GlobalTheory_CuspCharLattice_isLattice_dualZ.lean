-- Prove2me | solution 1 for GlobalTheory.CuspCharLattice.isLattice_dualZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:53.484483+00:00
-- url     : https://prove2.me/submissions/471427e2-8530-4e14-9ad8-a810c1ea8410

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open GlobalTheory GlobalTheory.CuspCharLattice
variable {R : Ranks} {H : Host R} {n : ℕ}
namespace GlobalTheory.CuspCharLattice
theorem _root_.solution (Y : Submodule (𝓞 H.E) (V H n))
    (h1 : ∀ i, ∃ c : H.E, c ≠ 0 ∧ (Pi.single i c : V H n) ∈ Y)
    (h2 : ∃ d : 𝓞 H.E, d ≠ 0 ∧ ∀ x ∈ Y, ∀ i, d • x i ∈ (1 : Submodule (𝓞 H.E) H.E)) :
    Submodule.IsLattice H.E (dualZ Y) := by
  classical
  refine ⟨?_, ?_⟩
  · choose c hc hcY using h1
    let J : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 H.E)) H.E := fun i =>
      FractionalIdeal.dual ℤ ℚ (FractionalIdeal.spanSingleton _ (c i))
    have hfg : (Submodule.pi Set.univ fun i => (J i : Submodule (𝓞 H.E) H.E)).FG :=
      Submodule.fg_pi fun i => FractionalIdeal.fg_of_isNoetherianRing le_rfl (J i)
    refine Submodule.FG.of_le hfg fun y hy i _ => ?_
    change y i ∈ J i
    rw [FractionalIdeal.mem_dual (FractionalIdeal.spanSingleton_ne_zero_iff.2 (hc i))]
    intro a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 ha
    obtain ⟨z, hz⟩ := hy _ (Y.smul_mem o (hcY i))
    refine ⟨z, ?_⟩
    rw [← Pi.single_smul, dotProduct_single] at hz
    rw [Algebra.traceForm_apply, hz]
    simp
  · obtain ⟨d, hd, h⟩ := h2
    have hd' : algebraMap (𝓞 H.E) H.E d ≠ 0 := by simpa using hd
    rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hm : (Pi.single i (algebraMap (𝓞 H.E) H.E d) : V H n) ∈ dualZ Y := by
      intro y hy
      obtain ⟨b, hb⟩ := Submodule.mem_one.1 (h y hy i)
      rw [single_dotProduct, ← Algebra.smul_def, ← hb]
      have hi : IsIntegral ℤ (Algebra.trace ℚ H.E (algebraMap (𝓞 H.E) H.E b)) :=
        Algebra.isIntegral_trace b.2
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
      exact ⟨z, by rw [← hz]; simp⟩
    have : (Pi.single i (x i) : V H n) = (x i / algebraMap (𝓞 H.E) H.E d) •
        (Pi.single i (algebraMap (𝓞 H.E) H.E d) : V H n) := by
      rw [← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ hd']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hm)
end GlobalTheory.CuspCharLattice
