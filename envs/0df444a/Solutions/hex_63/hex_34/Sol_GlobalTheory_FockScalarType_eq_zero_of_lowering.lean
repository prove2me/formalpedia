-- Prove2me | solution 1 for GlobalTheory.FockScalarType.eq_zero_of_lowering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:25.920957+00:00
-- url     : https://prove2.me/submissions/87407114-1293-4369-bdd4-eae7b1da0a18

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Theorems.hex_ca.hex_cb.Thm_GlobalTheory_FockScalarType_isHW_of_mem
import Theorems.hex_c8.hex_84.Thm_GlobalTheory_FockDeg_fockAct2_eq
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_JointHarm_IsSide_degW_le
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_JointHarm_IsSide_homog_of_hw
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_JointHarm_fockAct2_eq
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_JointHarm_isSide_one
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_JointHarm_mem_harm1
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_JointHarm_odd_kron2
import Theorems.hex_f0.hex_49.Thm_GlobalTheory_JointHarm_parts_omAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.FockScalarType
variable {p q r s : ℕ}
namespace GlobalTheory.FockScalarType
theorem _root_.solution {x : ℚ} {e e₀ : ℕ} {g v : Pol p q r s} (hg0 : g ≠ 0)
    (hg : g ∈ homog (Ln p q r s) e₀) (hgc : g ∈ charSub p q r s x) (he : e₀ < e)
    (hv : v ∈ homog (Ln p q r s) e) (hvc : v ∈ charSub p q r s x)
    (hd : ∀ Z : Mat r s, IsPC Z → dnOp (kron2 p q Z) v = 0) : v = 0 := by
  by_contra h0
  have h1 := isSide_one.degW_le Function.bijective_id hg (isHW_of_mem hg0 hgc)
  obtain ⟨d, hd1, hd2⟩ := isSide_one.homog_of_hw Function.bijective_id (isHW_of_mem h0 hvc)
    ((mem_harm1 v).1 fun Z hZ => by
      rw [fockAct2_eq, (parts_omAct (odd_kron2 hZ) v).2, hd Z hZ])
  obtain rfl : d = e := IsHomogeneous.inj_right hd2 hv h0
  rw [← hd1, Nat.cast_le] at h1
  omega
end GlobalTheory.FockScalarType
