-- Prove2me | solution 1 for PositivityTheory.RgUd.CellE.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:57.947556+00:00
-- url     : https://prove2.me/submissions/6f76b154-3c20-4c75-b81b-8b7884d1ae39

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GroundTheory.Automorphic.Whittaker
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellE
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellE
theorem _root_.solution (b s : ℝ) (hb : 0 < b) (r m i : ℕ) (hr : 1 ≤ r) (w : ℂ) (hw : ‖w‖ = b ^ ((m : ℝ) * s)) (q : ℝ) :
    (b ^ (i * m * (r + m - m - 1)))⁻¹ * (Complex.normSq (((Real.sqrt b : ℝ) : ℂ) ^ (i * m * r) * w ^ i) * q) =
      (b ^ m * (b ^ ((m : ℝ) * s)) ^ 2) ^ i * q := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e1 : r' + 1 + m - m - 1 = r' := by omega
  rw [map_mul, map_pow, map_pow, Complex.normSq_ofReal, Real.mul_self_sqrt hb.le, Complex.normSq_eq_norm_sq, hw, e1,
    mul_pow, ← pow_mul, show i * m * (r' + 1) = i * m * r' + m * i by ring, pow_add, pow_mul]
  have : b ^ (i * m * r') ≠ 0 := by positivity
  field_simp
  rw [pow_mul]
  ring
end PositivityTheory.RgUd.CellE
