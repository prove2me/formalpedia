-- Prove2me | solution 1 for GlobalTheory.PolFan.ConeSpan.exists_margin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:02:04.884035+00:00
-- url     : https://prove2.me/submissions/82e65633-d3aa-44bf-9d4a-78e79d2edd55

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMarginStatement
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegCombOfMemPsdCone
import Theorems.hex_8a.hex_fe.Thm_GlobalTheory_T_exists_margin_quadForm_pos_of_perturbation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.ConeSpan
namespace GlobalTheory.PolFan.ConeSpan
theorem _root_.solution {ι : Type} [Fintype ι] (M : ι → ι → ℝ)
    (hM : ∀ c : ι → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * M i j) :
    ∃ η : ℝ, 0 < η ∧ ∀ E : ι → ι → ℝ, (∀ i j, |E i j| ≤ η) → ∀ c : ι → ℝ, c ≠ 0 →
      0 < ∑ i, ∑ j, c i * c j * (M i j + E i j) := GlobalTheory.T.exists_margin_quadForm_pos_of_perturbation M hM
end GlobalTheory.PolFan.ConeSpan
