-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_proof_43c251c81f80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:32:27.916066+00:00
-- url     : https://prove2.me/submissions/4f879e3a-e7e3-47db-b53e-0ac1d81667c1

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_21.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
import Definitions.hex_69.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAmpleCountAlongMultiplesX
import Theorems.hex_38.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e
import Theorems.hex_a6.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace AmpleCountAlongMultiples
theorem _root_.solution (hBig : NefBigCountAlongMultiples.Statement)
    (hF : AmpleVNefOnFibres.Statement) (hPk : PackingStatement) (hN : ShiftNefBig.Statement)
    (hV : ShiftVolumeBound.Statement) (hI : ShiftIntersectionPolynomial.Statement)
    (hG : ShiftDegreePolynomial.Statement) : AmpleCountAlongMultiples.Statement := by
  intro K _ _ ι _ _ Ω _ y D N P0 II hD hII har hb hP0 hs hcj _ hfib ε hε
  have hnef : NefOnFibres (mCoordIdeal y) N.a := hF K ι Ω y N.a hfib
  by_cases hT : II K ι (mCoordIdeal y) (D + 1) (fun _ => N) - ε ≤ 0
  · exact ⟨1, le_rfl, Eventually.of_forall fun n =>
      (mul_nonpos_of_nonpos_of_nonneg hT (by positivity)).trans (Real.log_natCast_nonneg _)⟩
  by_cases hg : genDeg (mCoordIdeal y) D N.a ≤ 0
  · exact absurd (AmpleCountAlongMultiples.top_nonpos hBig hPk hN hV hI hG hD hII har hb hP0 hs hnef hcj hg)
      (by linarith)
  exact hBig K ι Ω y D N P0 II hD hII har hb ⟨hP0, hs, hcj, hnef, by omega⟩ ε hε
end AmpleCountAlongMultiples
end GroundTheory.Heights₂.Heights.Targets
