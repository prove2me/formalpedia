-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinPrimeBase_proof_127091e14d42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:43.936486+00:00
-- url     : https://prove2.me/submissions/6cf28db1-e86e-45b3-be6d-cdad2160417d

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open LinearPrimeBase
namespace GroundTheory.Heights₂.Heights
namespace LinPrimeBase
theorem _root_.solution : LinPrimeBase.Statement := by
  intro T _ k _ α M hα _hM c hc
  have h₁ : α (c (Sum.inl ())) ≠ 0 := fun h => hc (Sum.inl ()) (by
    rw [linPrime, RingHom.mem_ker]
    exact (LinPrimeExample.linPointMap_first α M _).trans (by rw [h, map_zero, zero_mul]))
  have h₂ : M (c (Sum.inr ())) 0 ≠ 0 := fun h => hc (Sum.inr ()) (by
    rw [linPrime, RingHom.mem_ker]
    exact (LinPrimeExample.linPointMap_second α M _).trans (by rw [Fin.sum_univ_one, h, map_zero, zero_mul]))
  refine chart_equiv α M hα (c (Sum.inl ())) (c (Sum.inr ())) h₁ h₂ _
    (Ideal.subset_span ⟨Sum.inl (), rfl⟩) (Ideal.subset_span ⟨Sum.inr (), rfl⟩) (Ideal.span_mono ?_)
  rintro _ ⟨κ, rfl⟩
  rcases κ with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
end LinPrimeBase
end GroundTheory.Heights₂.Heights
