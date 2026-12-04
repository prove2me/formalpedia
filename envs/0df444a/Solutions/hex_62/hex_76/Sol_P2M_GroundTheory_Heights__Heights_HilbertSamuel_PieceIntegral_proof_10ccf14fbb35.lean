-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceIntegral_proof_10ccf14fbb35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:45:54.210427+00:00
-- url     : https://prove2.me/submissions/6fbc30e2-8e3c-4b42-80ef-8c3359a014de

import Mathlib
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_6c.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClopenDegree
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Definitions.hex_b4.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceIntegral
import Theorems.hex_67.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa
import Theorems.hex_e7.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PieceIntegral
theorem _root_.solution (h : ClopenDegree.Statement) : PieceIntegral.Statement := by
  intro K _ _ ι _ P e L I hP hL hPI hopen
  set Z : Set ((Σ k, ι k) → ℂ) := {z | ∀ f ∈ I, eval z f = 0} with hZ
  set A := Z ∩ mcPts P with hA
  have h1 : ptsIntegral P (pot L) (Z.indicator fun _ => (1 : ℝ)) =
      ptsIntegral P (pot L) (A.indicator fun _ => (1 : ℝ)) := by
    refine ptsIntegral_congr_integrand P _ fun z hz => ?_
    by_cases hzZ : z ∈ Z
    · rw [Set.indicator_of_mem hzZ, Set.indicator_of_mem (show z ∈ A from ⟨hzZ, hz⟩)]
    · rw [Set.indicator_of_notMem hzZ, Set.indicator_of_notMem fun h' => hzZ h'.1]
  have hZc : IsClosed Z := by
    have hZi : Z = ⋂ f ∈ I, {z | eval z f = 0} := by
      ext z
      simp [hZ]
    rw [hZi]
    exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hcl : IsClopen (((↑) : mcPts P → (Σ k, ι k) → ℂ) ⁻¹' A) := by
    constructor
    · have hpre : (((↑) : mcPts P → (Σ k, ι k) → ℂ) ⁻¹' A) = (↑) ⁻¹' Z := by
        ext ⟨z, hz⟩
        simp [hA]
      rw [hpre]
      exact hZc.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      rintro ⟨z, hz⟩ ⟨hzZ, -⟩
      rw [nhds_subtype]
      exact ((hopen z hz hzZ).comap Subtype.val).mono fun y hy => ⟨hy y.2, y.2⟩
  have hAeq : A = zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
    ext z
    simp only [hA, hZ, mcPts, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_zeroLocus_iff, aeval_eq_eval]
    constructor
    · rintro ⟨hz, hU, -⟩
      exact ⟨hz, hU⟩
    · rintro ⟨hz, hU⟩
      exact ⟨hz, hU, fun f hf => hz _ (hPI (Ideal.mem_map_of_mem _ hf))⟩
  rw [h1, h K ι P e L A hP hL Set.inter_subset_right hcl, intNum_radical_eq_offBlocks, hAeq]
end PieceIntegral
end GroundTheory.Heights₂.Heights.HilbertSamuel
