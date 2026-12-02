-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx.trace_zero_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T17:34:34.390992+00:00
-- url     : https://prove2.me/submissions/16efe589-c206-4c5d-9d66-c2f5e457d52a

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_de.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CMFieldDegreeEqTwiceCardStatement
import Definitions.hex_65.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenusEqCardMulSignatureStatement
import Definitions.hex_ca.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticeRationalEmbeddingStatement
import Definitions.hex_62.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormHermitianDescentStatement
import Definitions.hex_e1.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SkewHermitianFormExistsStatement
import Definitions.hex_db.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormLatticeCompatibleStatement
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealBasisFromLatticeBasisStatement
import Definitions.hex_69.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddingInverseRootImaginaryStatement
import Definitions.hex_e8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbedding
import Theorems.hex_8e.hex_3d.Thm_GroundTheory_Automorphic_traceForm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx
theorem _root_.solution {E : Type} [Field E] [NumberField E] (w : E)
    (hw : ∀ a : 𝓞 E, Algebra.trace ℚ E ((a : E) * w) = 0) : w = 0 := by
  have nd := traceForm_nondegenerate ℚ E
  apply nd.1
  intro a
  have halg : IsAlgebraic ℤ a :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨n, hn, hint⟩ := halg.exists_integral_multiple
  have h1 : Algebra.trace ℚ E ((n • a) * w) = 0 := hw ⟨n • a, hint⟩
  have hnq : ((n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hn
  have h2 : (n • a) * w = ((n : ℚ)) • (w * a) := by
    rw [← Int.cast_smul_eq_zsmul ℚ n a, smul_mul_assoc, mul_comm a w]
  rw [h2, map_smul, smul_eq_mul] at h1
  rw [Algebra.traceForm_apply]
  exact (mul_eq_zero.1 h1).resolve_left hnq
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx
