-- Prove2me | solution 1 for GlobalTheory.PD.Model.rB_self_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:35.137932+00:00
-- url     : https://prove2.me/submissions/5aa3c68b-4116-4d70-9282-d1f4cadd3523

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_86.hex_f6.Thm_GlobalTheory_PD_Model_isFrac_rA
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.PD.Model
theorem _root_.solution (hP : IsPd k x) (i : Fin (d + 1)) : rB k F x {i} = rA k x {i} := by

  have : IsFractionRing (rA k x {i}) F := isFrac_rA k x hP i
  have : IsIntegrallyClosed (rA k x {i}) := IsIntegrallyClosed.of_equiv (chartEquiv k x hP i).toRingEquiv
  ext z
  simp only [rB, Subalgebra.mem_restrictScalars, IsIntegrallyClosed.integralClosure_eq_bot, Algebra.mem_bot]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.2
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩
end GlobalTheory.PD.Model
