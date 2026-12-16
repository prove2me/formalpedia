-- Prove2me | solution 1 for GlobalTheory.PolFan.smoothEnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:39.868259+00:00
-- url     : https://prove2.me/submissions/97d0266d-a65a-4a1b-ab67-78e53f427dc8

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumMulEqOfSumToRealEq
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_PolFan_SmoothEnd_isPolFan_of_maxMult_le_one
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory.PolFan.SmoothEnd
namespace GlobalTheory.PolFan
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ lab : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q φ → SimpLab H.bar q φ lab → maxMult H.bar q φ ≤ 1 → IsPolFan H.bar q φ ∧ NoSelfInt H.bar q φ := by
  intro E _ _ _ H q φ lab hD hPF hSL hM
  exact isPolFan_of_maxMult_le_one hD hPF hSL hM
end GlobalTheory.PolFan
