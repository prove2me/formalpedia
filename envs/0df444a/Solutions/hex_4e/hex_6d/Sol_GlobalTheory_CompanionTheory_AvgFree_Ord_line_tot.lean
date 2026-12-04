-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.Ord.line_tot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:53.155779+00:00
-- url     : https://prove2.me/submissions/bea50f53-36f9-40ec-8b08-c3f32da9d952

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_2f.hex_76.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SpectralNormIntegrality_SpecInt
import Definitions.hex_1e.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Ord
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.AvgFree.Ord
theorem _root_.solution {k K : Type} [Field k] [CommRing K] [Algebra k K] (A : ValuationSubring k) (O : Subring K)
    (hA : ∀ r ∈ A, algebraMap k K r ∈ O) (φ : K →ₐ[k] k) (e : K)
    (hl : ∀ x, e * x = φ x • e) (x y : K) : ∃ z ∈ O, e * x = z * (e * y) ∨ e * y = z * (e * x) := by
  by_cases hy : φ y = 0
  · exact ⟨0, O.zero_mem, Or.inr (by rw [hl y, hy, zero_smul, zero_mul])⟩
  by_cases hx : φ x = 0
  · exact ⟨0, O.zero_mem, Or.inl (by rw [hl x, hx, zero_smul, zero_mul])⟩
  rcases A.mem_or_inv_mem (φ x / φ y) with h | h
  · refine ⟨_, hA _ h, Or.inl ?_⟩
    rw [hl x, hl y, ← Algebra.smul_def, smul_smul, div_mul_cancel₀ _ hy]
  · refine ⟨_, hA _ h, Or.inr ?_⟩
    rw [hl x, hl y, ← Algebra.smul_def, smul_smul, inv_div, div_mul_cancel₀ _ hx]
end GlobalTheory.CompanionTheory.AvgFree.Ord
