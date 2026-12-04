-- Prove2me | solution 1 for Formalism.L2.SG.lowerTriangularModel.sum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:02.214121+00:00
-- url     : https://prove2.me/submissions/c9eb73ec-c4a4-4b6b-8ca1-eb75e549e73c

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_70.hex_dc.Thm_Formalism_L2_SG_lowerTriangularModel_low_upper
import Theorems.hex_12.hex_c5.Thm_Formalism_L2_SG_lowerTriangularModel_M_upper
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.lowerTriangularModel
variable {m : ℕ} (w : Equiv.Perm (Fin m))
local notation "L" => Formalism.FourierDecayAlt.P.Dx2.Rad.low w
namespace Formalism.L2.SG.lowerTriangularModel
theorem _root_.solution (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) (i j : Fin m) :
    ∑ c, L y i c * M w y c j = ∑ c ∈ Finset.univ.filter (fun c => j ≤ c ∧ c ≤ i), L y i c * M w y c j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rfl
  · rcases not_and_or.1 h with h1 | h1
    · rw [M_upper w y c j (not_le.1 h1), mul_zero]
    · rw [low_upper w y i c (not_le.1 h1), zero_mul]
end Formalism.L2.SG.lowerTriangularModel
