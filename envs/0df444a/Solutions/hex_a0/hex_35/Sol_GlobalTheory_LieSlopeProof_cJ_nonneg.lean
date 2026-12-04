-- Prove2me | solution 1 for GlobalTheory.LieSlopeProof.cJ_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:58.211784+00:00
-- url     : https://prove2.me/submissions/691f9e67-5e81-43c9-8f60-f81fa98b4d86

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AverageEmbeddingsFieldExtensionStatement
import Definitions.hex_04.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLeStatement
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegreeStatement
import Definitions.hex_63.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineDegreeLowerBoundStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumRangeCastId
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieSlopeProof
namespace GlobalTheory.LieSlopeProof
theorem _root_.solution (g : ℕ) : 0 ≤ cJ g := by
  unfold cJ
  have h1 : 0 ≤ Real.log (4 / Real.pi) := Real.log_nonneg (by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four])
  have h2 : 0 ≤ Real.log (Nat.factorial g : ℝ) := Real.log_natCast_nonneg _
  have h3 : 0 ≤ Real.log (15 + 14 * Real.log (Nat.factorial g)) := Real.log_nonneg (by linarith)
  positivity
end GlobalTheory.LieSlopeProof
