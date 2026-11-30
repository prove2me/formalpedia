-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.map_Kg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:17.091336+00:00
-- url     : https://prove2.me/submissions/71f5d2f2-5298-4e70-942f-2152266ec3bd

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
import Theorems.hex_97.hex_8d.Thm_PositivityTheory_KB_SpectralGap_GlueM_mem_map_congruence_iff_conj_mem_lattice_of_inverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueM
theorem _root_.solution (π : 𝓞 L) : (Kg L N π 0).map (jS L N) = latS L N := by
  have hdg : dg L N π 0 = 1 := by simp [dg]
  ext y
  rw [mem_map_congruence_iff_conj_mem_lattice_of_inverse L N π 0 1 (by rw [hdg, one_mul]) (by rw [hdg, one_mul]) 1 1 (fun w => by simp [hdg]) y]
  simp
end PositivityTheory.KB.SpectralGap.GlueM
