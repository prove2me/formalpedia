-- Prove2me | solution 2 for GlobalTheory.GKPort.Closure.casimir_kequiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:38.659997+00:00
-- url     : https://prove2.me/submissions/e90c737e-c8f7-4809-a2c7-0eab51701db9

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_53.hex_fa.Thm_GlobalTheory_GKPort_Closure_casimir_eq_etr
import Theorems.hex_4e.hex_75.Thm_GlobalTheory_GKPort_Closure_vK_coe
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_GKPort_Closure_vAct_kconj
import Theorems.hex_c2.hex_1e.Thm_GlobalTheory_GKPort_Closure_vAct_conj_etr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4f.hex_4b.Thm_GlobalTheory_GKLie_etr_intertwine
import Theorems.hex_d3.hex_28.Thm_GlobalTheory_GKLie_kset_facts
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
namespace GlobalTheory.GKPort.Closure
theorem _root_.solution (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    {κ : Matrix (Fin n) (Fin n) ℂ} (hκ : κ ∈ Kset ε) (v w : V) (hw : (w : H) = ρ κ v) :
    ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) w : V) : H) = ρ κ ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) v : V) : H) := by
  have hw' : w = vK hV κ hκ v := Subtype.ext (by rw [hw, vK_coe])
  have hU : IsUnit κ := (isUnit_iff_isUnit_det κ).2 (isUnit_det_of_left_inverse (kset_facts hκ).1)
  have hint := etr_intertwine (fun a b => vAct hρ hV (single a b 1))
    (fun a b => vAct hρ hV (κ * single a b 1 * κ⁻¹)) (vK hV κ hκ) (fun a b => vAct_kconj hρ hV hκ _) 2
  rw [vAct_conj_etr hρ hV κ hU 2] at hint
  have hE : vE hρ hV = fun a b => vAct hρ hV (single a b 1) := rfl
  rw [casimir_eq_etr, hE]
  rw [hw', ← vK_coe hV κ hκ, ← Module.End.mul_apply, ← Module.End.mul_apply, hint]
end GlobalTheory.GKPort.Closure
