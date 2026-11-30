-- Prove2me | solution 1 for GlobalTheory.CuspCompare.col_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:47.429704+00:00
-- url     : https://prove2.me/submissions/37ca3dd9-25f9-4653-9534-5bec1cf05a92

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_b2.hex_f5.Thm_GlobalTheory_CuspCompare_map_one_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {E A : Type} [CommRing E] [CommRing A] (ι : E →+* A) {n r : ℕ}
  {C R : Matrix (Fin n) (Fin r) E} {B L : Matrix (Fin r) (Fin n) E}
namespace GlobalTheory.CuspCompare
theorem _root_.solution (hL : L * C = 1) (y : Fin n → A) : (∃ a, y = C.map ι *ᵥ a) ↔ (1 - C * L).map ι *ᵥ y = 0 := by
  have h : L.map ι * C.map ι = 1 := by rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero ι) (map_one ι)]
  rw [map_one_sub, sub_mulVec, one_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨a, rfl⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
  · exact fun e => ⟨_, e.trans (mulVec_mulVec _ _ _).symm⟩
end GlobalTheory.CuspCompare
