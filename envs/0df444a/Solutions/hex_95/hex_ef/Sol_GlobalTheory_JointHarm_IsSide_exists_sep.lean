-- Prove2me | solution 1 for GlobalTheory.JointHarm.IsSide.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:02.549014+00:00
-- url     : https://prove2.me/submissions/c29493ac-23ce-441d-a732-f282796ba1fc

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
import Theorems.hex_1a.hex_c0.Thm_GlobalTheory_JointHarm_exists_sep
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_JointHarm_IsSide_mem_hwSub
import Theorems.hex_8b.hex_cc.Thm_GlobalTheory_JointHarm_IsSide_mem_wtSub
import Theorems.hex_21.hex_fd.Thm_GlobalTheory_JointHarm_zAB
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_JointHarm_zA_inj
import Theorems.hex_6e.hex_25.Thm_GlobalTheory_JointHarm_zB_inj
import Theorems.hex_fd.hex_c2.Thm_GlobalTheory_JointHarm_zCD
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_JointHarm_zC_inj
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_JointHarm_zD_inj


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
variable {σ : Type} [Fintype σ] {p q r s : ℕ} {e : Ln p q r s → σ}
  {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
namespace GlobalTheory.JointHarm
namespace IsSide
theorem _root_.solution (he : Function.Injective e) (h : IsSide e act) {μ : Ix p q → ℚ}
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hw : P ∈ hwSub act μ)
    (hh : P ∈ harmSub (zA e) (zB e) ⊓ harmSub (zC e) (zD e)) :
    (∃ A B : Fin p → ℕ, Antitone A ∧ Monotone B ∧ (∀ t, A t = 0 ∨ B t = 0) ∧
      (∀ t, shiftNu (cPair r s) μ (.inl t) = (A t : ℚ) - B t) ∧ Sep (zA e) (zB e) A B P) ∧
    ∃ A B : Fin q → ℕ, Antitone A ∧ Monotone B ∧ (∀ t, A t = 0 ∨ B t = 0) ∧
      (∀ t, shiftNu (cPair r s) μ (.inr t) = (A t : ℚ) - B t) ∧ Sep (zC e) (zD e) A B P := by
  obtain ⟨h1, h2, h3⟩ := (h.mem_hwSub μ P).1 hw
  obtain ⟨h4, h5⟩ := (h.mem_wtSub μ P).1 h1
  exact ⟨GlobalTheory.JointHarm.exists_sep (zA_inj he) (zB_inj he) (zAB he) hP hh.1 h2 h4,
    GlobalTheory.JointHarm.exists_sep (zC_inj he) (zD_inj he) (zCD he) hP hh.2 h3 h5⟩
end IsSide
end GlobalTheory.JointHarm
