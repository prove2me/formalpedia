-- Prove2me | solution 2 for GlobalTheory.T.finitely_generated_lattice_full_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:34.389681+00:00
-- url     : https://prove2.me/submissions/93368bb0-21f3-43bf-bf31-054855e0fa81

import Mathlib
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyGeneratedLatticeFullEmbedding
import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyGeneratedLatticeFullEmbeddingStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e3.hex_cb.Thm_GlobalTheory_exists_injective_full_comap_map_eq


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (W : Submodule (𝓞 K) (Fin m → K)), W.FG → ∃ α : (Fin (latRank K W) → K) →ₗ[K] (Fin m → K), Function.Injective α ∧ Full (W.comap (α.restrictScalars (𝓞 K))) ∧ (W.comap (α.restrictScalars (𝓞 K))).map (α.restrictScalars (𝓞 K)) = W := by
  first | exact @GlobalTheory.exists_injective_full_comap_map_eq | exact GlobalTheory.exists_injective_full_comap_map_eq | (intros; apply GlobalTheory.exists_injective_full_comap_map_eq <;> assumption)
end _root_.GlobalTheory.T
