-- Prove2me | solution 2 for GlobalTheory.LineDegMono.exists_smul_mem_lineLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:55.575485+00:00
-- url     : https://prove2.me/submissions/e943d1df-423d-41a6-9719-95ac3fe2fa9c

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
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerTer
import Definitions.hex_93.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbedding
import Theorems.hex_ec.hex_1d.Thm_GlobalTheory_LineDegMono_exists_smul_mem
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem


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
noncomputable section
open GlobalTheory GlobalTheory.LineDegMono
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.LineDegMono
theorem _root_.solution {M : Submodule (𝓞 K) (Fin n → K)} (hM : Full M) (x : Fin n → K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ lineLat M x := by
  have hx : x ∈ Submodule.span K (M : Set (Fin n → K)) := by rw [hM.2]; trivial
  obtain ⟨d, hd, hdx⟩ := exists_smul_mem M hx
  refine ⟨d, hd, Submodule.mem_inf.mpr ⟨hdx, ?_⟩⟩
  rw [Submodule.restrictScalars_mem, ← algebraMap_smul K d x]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
end GlobalTheory.LineDegMono
