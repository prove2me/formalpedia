-- Prove2me | solution 1 for GlobalTheory.JointHarm.joint_harmonics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:18.32605+00:00
-- url     : https://prove2.me/submissions/0bcb8473-d1a4-4d6d-b602-27fdfa1f1991

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_c9.hex_6e.Thm_GlobalTheory_JointHarm_four_of_joint
import Theorems.hex_06.hex_ad.Thm_GlobalTheory_JointHarm_finrank_jointHW
import Theorems.hex_8c.hex_00.Thm_GlobalTheory_JointHarm_span_jointHarm
import Theorems.hex_d2.hex_f1.Thm_GlobalTheory_JointHarm_fnShape_of_jointShape
import Theorems.hex_20.hex_5e.Thm_GlobalTheory_JointHarm_jointShape_of_fnShape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ) :
    (JointShape p q r s μ μ' →
      Module.finrank ℂ ↥(hwSub (fockAct1 p q r s) μ ⊓ hwSub (fockAct2 p q r s) μ' ⊓
        Submodule.span ℂ (jointHarm p q r s)) = 1) ∧
    (¬ JointShape p q r s μ μ' →
      hwSub (fockAct1 p q r s) μ ⊓ hwSub (fockAct2 p q r s) μ' ⊓
        Submodule.span ℂ (jointHarm p q r s) = ⊥) := by
  rw [span_jointHarm]
  constructor
  · intro h
    obtain ⟨α, β, γ, δ, h'⟩ := fnShape_of_jointShape p q r s μ μ' h
    exact finrank_jointHW h'
  · intro h
    refine (Submodule.eq_bot_iff _).2 fun P hP => by_contra fun h0 => h ?_
    obtain ⟨α, β, γ, δ, h', -⟩ := four_of_joint h0 hP
    exact jointShape_of_fnShape p q r s μ μ' ⟨α, β, γ, δ, h'⟩
end GlobalTheory.JointHarm
