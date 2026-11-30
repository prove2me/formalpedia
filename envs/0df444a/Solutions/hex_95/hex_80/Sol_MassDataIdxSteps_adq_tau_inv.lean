-- Prove2me | solution 1 for MassDataIdxSteps.adq_tau_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:04:18.320138+00:00
-- url     : https://prove2.me/submissions/e6794413-2e88-4c27-9e99-430c7f7ab4b8

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Theorems.hex_69.hex_79.Thm_MassDataIdxSteps_adq_tau
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8c.hex_5e.Thm_PIW_MassDataColumns_gOf_nonunit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
include hb
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p Q)) :
    (adqTau X u p θ Q)⁻¹ ∈ OvA X p ∧ adqTau X u p θ Q ≠ 0 := by
  obtain ⟨o, ho⟩ := adq_tau X hb u p θ Q hθ hL
  have hg : ((gOf p : ℕ) : OvA X p) * o ∈ IsLocalRing.maximalIdeal (OvA X p) :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (gOf_nonunit X p))
  have hu1 : IsUnit (1 - ((gOf p : ℕ) : OvA X p) * o) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).mp hg)
  have hu : IsUnit (-1 + ((gOf p : ℕ) : OvA X p) * o) := by
    have := hu1.neg
    rwa [neg_sub, sub_eq_neg_add] at this
  obtain ⟨w, hw⟩ := hu
  have hτ : adqTau X u p θ Q = ((w : OvA X p) : FpX X p) := by
    rw [hw, ho]
    push_cast
    rfl
  have e : ((w : OvA X p) : FpX X p) * ((↑w⁻¹ : OvA X p) : FpX X p) = 1 :=
    congrArg Subtype.val w.mul_inv
  refine ⟨?_, ?_⟩
  · rw [hτ, inv_eq_of_mul_eq_one_right e]
    exact (↑w⁻¹ : OvA X p).2
  · rw [hτ]
    intro h0
    exact w.ne_zero (Subtype.ext h0)
end MassDataIdxSteps
