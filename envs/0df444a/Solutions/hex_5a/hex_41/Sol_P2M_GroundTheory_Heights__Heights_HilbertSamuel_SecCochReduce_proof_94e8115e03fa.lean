-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_proof_94e8115e03fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:47:57.818211+00:00
-- url     : https://prove2.me/submissions/034f1de4-2304-463a-aebf-4f62241892db

import Mathlib
import Definitions.hex_c8.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
import Definitions.hex_de.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecCochReduce
import Theorems.hex_ea.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecCochReduce_map_map_int_98b3a3667647
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_18.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260
import Theorems.hex_40.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
import Theorems.hex_4b.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_unique_132ff10800f9
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_56.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_2a2df3a9625f
import Theorems.hex_05.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
import Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SecCochReduce
theorem _root_.solution : SecCochReduce.Statement := by
  intro K _ _ ι _ _ Ω _ y p a s hs
  funext J
  rw [FibreReduction.redCoch_apply]
  by_cases hz : ∃ k, y ⟨k, GenOnFibres.cellChart J k⟩ = 0
  · obtain ⟨k, h0⟩ := hz
    have := GenOnFibres.subsingleton_loc (S := ZMod p) (GenOnFibres.cellChart_mem J k) h0
    exact Subsingleton.elim _ _
  · push Not at hz
    obtain ⟨e, F, hF, _, heq⟩ := GenOnFibres.secCoch_spec (S := ℤ) hs J hz
    have hrep : GenOnFibres.IsRep y (ZMod p) (KH.cellMon (ZMod p) J.1)
        (FibreReduction.redLoc y p J.1 (GenOnFibres.secCoch y ℤ s a J)) (GenOnFibres.cellChart J) s a := by
      refine ⟨e, F, hF, GenOnFibres.cmon_mem (ZMod p) (GenOnFibres.cellChart_mem J) e, ?_⟩
      rw [heq, FibreReduction.redLoc_mk, FibreReduction.redRing_mk, SecCochReduce.map_map_int]
      congr 1
      exact Subtype.ext (SecCochReduce.map_map_int p _)
    exact hrep.unique (GenOnFibres.secCoch_spec hs J hz)
end SecCochReduce
end GroundTheory.Heights₂.Heights.HilbertSamuel
