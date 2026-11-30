-- Prove2me | solution 1 for GlobalTheory.T.unitaryLatticeDenominatorHeightBound_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:19.003614+00:00
-- url     : https://prove2.me/submissions/82291c5d-b6a3-4b46-aee0-f1e0352867af

import Mathlib
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_AdeleDenominators_denomBound
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_SmoothForms_denomBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D), DenomBound θ V := by
  first | exact @GlobalTheory.SmoothForms.denomBound | exact GlobalTheory.SmoothForms.denomBound | (intros; apply GlobalTheory.SmoothForms.denomBound <;> assumption)
end _root_.GlobalTheory.T
