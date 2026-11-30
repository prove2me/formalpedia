-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.F_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:49:15.628218+00:00
-- url     : https://prove2.me/submissions/ee8a74c9-be49-4057-9651-67acb0780749

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition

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
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (h2 : B1b) (k : ℕ) (g h : GL (Fin 2) ℝ) (z : P) :
    F k (h⁻¹ * g * h) z = F k g (h • z) := by
  unfold B1b at h2
  obtain ⟨hj, hjne, hq, -⟩ := h2
  set m := h⁻¹ * g * h with hm
  have e : g * h = h * m := by rw [hm]; group
  have e2 : g • h • z = h • m • z := by rw [smul_smul, smul_smul, e]
  apply mul_left_cancel₀ (hjne k h z)
  have h3 := hj k g h z
  have h4 := hj k h m z
  have h5 := hq k h z (m • z)
  simp only [F]
  rw [e2]
  rw [e] at h3
  calc j1 k h z * (q1 k z (m • z) * j1 k m z)
      = q1 k (h • z) (h • m • z) * (j1 k h (m • z) * j1 k m z) := by linear_combination (-(j1 k m z)) * h5
    _ = j1 k h z * (q1 k (h • z) (h • m • z) * j1 k g (h • z)) := by rw [← h4, h3]; ring
end UpperTheory.Esk.RadialIntegralLemmas
