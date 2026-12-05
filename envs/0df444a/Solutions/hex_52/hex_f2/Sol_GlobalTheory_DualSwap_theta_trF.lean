-- Prove2me | solution 1 for GlobalTheory.DualSwap.theta_trF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:00:08.096503+00:00
-- url     : https://prove2.me/submissions/c2e898fe-37d3-4f9b-8efe-4eaa24351880

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_15.hex_97.Thm_GlobalTheory_DualSwap_continuous_tr
import Theorems.hex_03.hex_2d.Thm_GlobalTheory_DualSwap_symplOH_tr
import Theorems.hex_a7.hex_d3.Thm_GlobalTheory_DualSwap_trF_heis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
theorem solution {f : WO (dualSp T ΛT hT) (dualSp S ΛS hS) → ℂ} (h : IsThetaFunO ψ (dualSp T ΛT hT) (dualSp S ΛS hS) f) :
    IsThetaFunO ψ S T (trF f) := by
  exact {
    quasi γ w := by
      have := h.quasi γᵀ wᵀ
      rw [← symplOH_tr S T ΛS ΛT hS hT]
      exact this
    level := by
      obtain ⟨U, hU, hU'⟩ := h.level
      refine ⟨U.comap trA, hU.preimage continuous_tr, fun u hu hu' => ?_⟩
      have := congrArg trF (hU' uᵀ hu (congrArg Matrix.transpose hu'))
      rwa [trF_heis] at this
    cont := h.cont.comp continuous_tr
    smooth k L hL hL' w := h.smooth k (trA.comp L) (continuous_tr.comp hL) (fun t => congrArg Matrix.transpose (hL' t)) wᵀ }
