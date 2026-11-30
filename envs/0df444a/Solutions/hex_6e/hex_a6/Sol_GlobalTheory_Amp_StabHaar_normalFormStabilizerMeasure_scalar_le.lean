-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_scalar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:28:51.904041+00:00
-- url     : https://prove2.me/submissions/0ceb3726-2971-4584-976a-5c55d3d05dbc

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_cb.hex_53.Thm_GlobalTheory_Amp_StabHaar_map_conj_conj
import Theorems.hex_da.hex_2d.Thm_GlobalTheory_Amp_StabHaar_unit_of_GG
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_Amp_StabHaar_Rset_conj
import Theorems.hex_d8.hex_4b.Thm_GlobalTheory_Amp_StabHaar_leb_congr
import Theorems.hex_c6.hex_44.Thm_GlobalTheory_Amp_StabHaar_range_subset
import Theorems.hex_c4.hex_8e.Thm_GlobalTheory_Amp_StabHaar_le_of_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_d7.hex_46.Thm_GlobalTheory_Amp_CommonStab_range_subset
import Theorems.hex_77.hex_26.Thm_GlobalTheory_T_commonStabilizerSet_eq_range_normalForm
import Theorems.hex_98.hex_db.Thm_GlobalTheory_T_stabilizer_haar_unimodular_normal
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


section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
private theorem conj_mem_Rset_of_two_Nset_decompositions {γ g₀ g₀' n₁ n₂ m₁ m₂ : Mat k r} (hn₁ : n₁ ∈ Nset k r)
    (hn₂ : n₂ ∈ Nset k r) (hm₁ : m₁ ∈ Nset k r) (hm₂ : m₂ ∈ Nset k r) (hγ : γ = n₁ * g₀ * n₂)
    (hγ' : γ = m₁ * g₀' * m₂) {x : Mat k r} (hx : x ∈ Rset k r g₀) :
    m₂ * n₂⁻¹ * x * (m₂ * n₂⁻¹)⁻¹ ∈ Rset k r g₀' := by
  have hu₂ : IsUnit n₂.det := unit_of_GG hn₂.1
  have h1 : n₂⁻¹ * x * n₂ ∈ Rset k r γ := by
    rw [hγ, Rset_conj g₀ hn₁ hn₂]
    have e : n₂ * (n₂⁻¹ * x * n₂) * n₂⁻¹ = x := by
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₂, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₂, Matrix.mul_one]
    rw [e]; exact hx
  rw [hγ', Rset_conj g₀' hm₁ hm₂] at h1
  have e2 : m₂ * (n₂⁻¹ * x * n₂) * m₂⁻¹ = m₂ * n₂⁻¹ * x * (m₂ * n₂⁻¹)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu₂]
    simp only [Matrix.mul_assoc]
  rw [← e2]; exact h1
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {j : ℕ} (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) (s s' : ℝ) (μ : Measure (Mt k r))
    (h : IsNormalFormStabilizerMeasure k r hj z z' γ s μ) (h' : IsNormalFormStabilizerMeasure k r hj z z' γ s' μ) : ENNReal.ofReal s ≤ ENNReal.ofReal s' := by
  obtain ⟨hz, hz', hT, n₁, hn₁, n₂, hn₂, g₀, β, c, hg₀, hγ, hμ⟩ := h
  obtain ⟨-, -, -, m₁, hm₁, m₂, hm₂, g₀', β', c', hg₀', hγ', hμ'⟩ := h'
  obtain ⟨hR, hcl⟩ := GlobalTheory.T.commonStabilizerSet_eq_range_normalForm k r j hj z z' g₀ β c hz hz' hT hg₀
  obtain ⟨hR', hcl'⟩ := GlobalTheory.T.commonStabilizerSet_eq_range_normalForm k r j hj z z' g₀' β' c' hz hz' hT hg₀'
  obtain ⟨hH, -⟩ := GlobalTheory.T.stabilizer_haar_unimodular_normal k r j hj z z' g₀ β c hz hz' hT hg₀
  obtain ⟨-, hNmul, hNinv⟩ := nSubgroup k r
  have hv₂ : IsUnit m₂.det := unit_of_GG hm₂.1
  have hn : m₂ * n₂⁻¹ ∈ Nset k r := hNmul _ hm₂ _ (hNinv _ hn₂)
  have hn' : n₂ * m₂⁻¹ ∈ Nset k r := hNmul _ hn₂ _ (hNinv _ hm₂)
  have hsub : Set.range (rEl k r j β) ⊆ Set.range (rEl k r j β') := by
    refine range_subset j hn ?_ ?_
    · rw [← hR']; exact hcl'.2.1
    · intro x hx
      rw [← hR] at hx
      rw [← hR']
      exact conj_mem_Rset_of_two_Nset_decompositions hn₁ hn₂ hm₁ hm₂ hγ hγ' hx
  have hsup : Set.range (rEl k r j β') ⊆ Set.range (rEl k r j β) := by
    refine range_subset j hn' ?_ ?_
    · rw [← hR]; exact hcl.2.1
    · intro x hx
      rw [← hR'] at hx
      rw [← hR]
      exact conj_mem_Rset_of_two_Nset_decompositions hm₁ hm₂ hn₁ hn₂ hγ' hγ hx
  have hL : lebR0 k r j β' = lebR0 k r j β := (leb_congr j (Set.Subset.antisymm hsub hsup)).symm
  rw [hL] at hμ'
  have key : (ENNReal.ofReal s • lebR0 k r j β).map (conjM (m₂ * n₂⁻¹)) = ENNReal.ofReal s' • lebR0 k r j β := by
    have e1 : ((ENNReal.ofReal s • lebR0 k r j β).map (conjM n₂⁻¹)).map (conjM m₂) =
        ((ENNReal.ofReal s' • lebR0 k r j β).map (conjM m₂⁻¹)).map (conjM m₂) := by rw [← hμ, ← hμ']
    rw [map_conj_conj, map_conj_conj, Matrix.mul_nonsing_inv _ hv₂, conj_one, Measure.map_id] at e1
    exact e1
  have hcl0 : IsClosedSub k r (Set.range (rEl k r j β)) := by rw [← hR]; exact hcl
  rw [hR] at hH
  exact le_of_conj j hn (lebR0 k r j β) hcl0 hH _ _ key
end GlobalTheory.Amp.StabHaar
