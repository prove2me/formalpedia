-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.hcTypeW_uRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:34:42.553139+00:00
-- url     : https://prove2.me/submissions/08b3a5b4-6d5b-4c0a-83ec-12e26be83b97

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Theorems.hex_51.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_std_out
import Theorems.hex_f6.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_eq_blockW
import Theorems.hex_62.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_blkW_mul
import Theorems.hex_50.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_blkW_one
import Theorems.hex_2b.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_blkW_unitary
import Theorems.hex_fe.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_jm_allPos
import Theorems.hex_5a.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_conj_facts
import Theorems.hex_0f.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_mem_UWset_mul
import Theorems.hex_b3.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_continuous_blkW_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul
import Theorems.hex_6f.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_mul_inv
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : HCTypeWURepStatement := by
  intro k r z u Vp _ _ π hz hT hπ
  obtain ⟨g, hg, hρ⟩ := hπ
  have hgH : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := hg.1
  obtain ⟨hρC, hρI, hρc⟩ := hρ.2.2.1
  have key : ∀ x ∈ Formalism.QuantumDeterminants.UWset k r z,
      blkW k r (g⁻¹ * x * g) ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) ∧
        π x = π (g * Formalism.MainNotions.S.blockW k r (blkW k r (g⁻¹ * x * g)) * g⁻¹) ∧
        ∀ i : Fin (2 * r + k + 1), ¬(r ≤ i.val ∧ i.val < r + k) → ∀ j,
          (g⁻¹ * x * g) i j = if i = j then 1 else 0 := by
    intro x hx
    obtain ⟨hyH, hfix⟩ := conj_facts hT hg hx
    obtain ⟨hcol, hrow⟩ := std_out hyH hfix
    refine ⟨?_, ?_, hrow⟩
    · show Formalism.REAL.inUJ (Formalism.MainNotions.S.allPos k) (blkW k r (g⁻¹ * x * g))
      unfold Formalism.REAL.inUJ
      rw [jm_allPos, Matrix.mul_one, blkW_unitary hyH hrow]
    · rw [← eq_blockW hcol hrow]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_mul_inv k r hgH, Matrix.mul_one, ← Matrix.mul_assoc,
        ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_mul_inv k r hgH, Matrix.one_mul]
  have h1mem : (1 : Mat k r) ∈ Formalism.QuantumDeterminants.UWset k r z := by
    refine ⟨?_, fun a => ⟨Matrix.one_mulVec _, Matrix.one_mulVec _⟩, Matrix.one_mulVec _⟩
    show (1 : Mat k r)ᴴ * Formalism.QuantumDeterminants.Hpk k r * 1 = Formalism.QuantumDeterminants.Hpk k r
    simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(key 1 h1mem).2.1]
    have e1 : g⁻¹ * (1 : Mat k r) * g = 1 := by
      rw [Matrix.mul_one, ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_inv_mul k r hgH]
    rw [e1, blkW_one]
    exact hρC.1
  · intro a ha b hb
    have hab := mem_UWset_mul ha hb
    rw [(key _ hab).2.1, (key a ha).2.1, (key b hb).2.1]
    have e : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g g⁻¹, ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_mul_inv k r hgH, Matrix.one_mul]
    rw [e, blkW_mul _ _ (key b hb).2.2]
    exact hρC.2 _ (key a ha).1 _ (key b hb).1
  · intro x hx v
    rw [(key x hx).2.1]
    exact hρI _ (key x hx).1 v
  · intro v
    have hc : ContinuousOn
        ((fun h => π (g * Formalism.MainNotions.S.blockW k r h * g⁻¹) v) ∘ fun x : Mat k r => blkW k r (g⁻¹ * x * g))
        (Formalism.QuantumDeterminants.UWset k r z) :=
      (hρc v).comp (continuous_blkW_conj g).continuousOn fun x hx => (key x hx).1
    refine hc.congr fun x hx => ?_
    simp only [Function.comp]
    rw [← (key x hx).2.1]
end ReciprocityTheory.ChartRestriction.DS.Lap
