-- Prove2me | solution 1 for GlobalTheory.QuadricSection.qrefl_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:13:04.520419+00:00
-- url     : https://prove2.me/submissions/08e8fc27-42da-40a2-bd1e-f78543943e4d

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory GlobalTheory.QuadricSection
variable {n : Type} [Fintype n] [DecidableEq n]
open MeasureTheory Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.QuadricSection
namespace _root_.GlobalTheory.QuadricSection
theorem _root_.solution (J : Matrix n n ℂ) (x y : n → ℂ)
    (hc : _root_.GlobalTheory.QuadricSection.coef J x y ≠ 0) :
    _root_.GlobalTheory.QuadricSection.qrefl J x y *ᵥ x = y := by
  have hdot : (star (x - y) ᵥ* J) ⬝ᵥ x = _root_.GlobalTheory.QuadricSection.coef J x y := by
    rw [_root_.GlobalTheory.QuadricSection.coef, dotProduct_mulVec]
  rw [_root_.GlobalTheory.QuadricSection.qrefl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    hdot, op_smul_eq_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_sub_cancel]
end _root_.GlobalTheory.QuadricSection
end GlobalTheory.QuadricSection
