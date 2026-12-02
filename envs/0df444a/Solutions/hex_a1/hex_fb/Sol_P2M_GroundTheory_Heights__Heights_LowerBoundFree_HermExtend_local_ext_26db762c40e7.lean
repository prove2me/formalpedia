-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:09:21.635466+00:00
-- url     : https://prove2.me/submissions/e3020790-e590-4f8d-9a37-36c9d52c2ce6

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_30.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_secAt_proj_a4ae2ccc7942
import Theorems.hex_6b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_secAt_proj_self_e134c68e7ce5
import Theorems.hex_db.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_coef_ne_zero_a18ea9446006
import Theorems.hex_dc.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isOpen_blocksNe_4bc4fdf13d8c
import Theorems.hex_cf.hex_62.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiff_secAt_2110167893ea
import Theorems.hex_2c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_refNorm_c009ca5968a6
import Theorems.hex_9f.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99
import Theorems.hex_45.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution (hP : IsMultiHomogIdeal P) (hpos : ∀ z ∈ mcPts P, 0 < F z)
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    (hS : SmoothAlong (mcPts P) F) {z₀ : (Σ k, ι k) → ℂ} (hz₀ : z₀ ∈ mcPts P) :
    ∃ W ∈ 𝓝 (proj z₀), ∃ g : ((Σ k, ι k × ι k) → ℂ) → ℝ, ContDiffOn ℝ 𝕟 g W ∧
      ∀ Q ∈ W ∩ proj '' mcPts P, g Q = descend P a F Q := by
  obtain ⟨U, hU, G, hG, hGF⟩ := hS z₀ hz₀
  let O := (interior U ∩ G ⁻¹' Set.Ioi 0) ∩ blocksNe ι
  have hOopen : IsOpen O :=
    ((hG.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi).inter
      isOpen_blocksNe
  have hz₀O : z₀ ∈ O := by
    refine ⟨⟨mem_interior_iff_mem_nhds.2 hU, ?_⟩, hz₀.1⟩
    show 0 < G z₀
    rw [← hGF z₀ ⟨mem_of_mem_nhds hU, hz₀⟩]
    exact hpos z₀ hz₀
  refine ⟨secAt z₀ ⁻¹' O, ?_, fun Q => Real.log (G (secAt z₀ Q) / refNorm a (secAt z₀ Q)), ?_, ?_⟩
  · refine (contDiff_secAt z₀).continuous.continuousAt.preimage_mem_nhds ?_
    rw [secAt_proj_self hz₀.1]
    exact hOopen.mem_nhds hz₀O
  · have h1 : ContDiffOn ℝ 𝕟 (fun Q => G (secAt z₀ Q)) (secAt z₀ ⁻¹' O) :=
      (hG.mono interior_subset).comp (contDiff_secAt z₀).contDiffOn fun Q hQ => hQ.1.1
    have h2 : ContDiffOn ℝ 𝕟 (fun Q => refNorm a (secAt z₀ Q)) (secAt z₀ ⁻¹' O) :=
      (contDiffOn_refNorm a).comp (contDiff_secAt z₀).contDiffOn fun Q hQ => hQ.2
    refine (h1.div h2 fun Q hQ => (refNorm_pos a hQ.2).ne').log fun Q hQ => ?_
    exact (div_pos hQ.1.2 (refNorm_pos a hQ.2)).ne'
  · rintro Q ⟨hQ, w, hw, rfl⟩
    rw [descend_proj hF hw]
    have e := secAt_proj z₀ w
    have hc : ∀ k, coefAt z₀ w k ≠ 0 := coef_ne_zero (by rw [← e]; exact hQ.2)
    have hmem : torusSmul (coefAt z₀ w) w ∈ mcPts P := mcPts_smul hP _ hc hw
    have hU' : torusSmul (coefAt z₀ w) w ∈ U := by
      rw [← e]; exact interior_subset hQ.1.1
    show Real.log (G (secAt z₀ (proj w)) / refNorm a (secAt z₀ (proj w))) = _
    rw [e, ← hGF _ ⟨hU', hmem⟩]
    exact logRatio_smul hF hw hc
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
