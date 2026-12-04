-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_uR_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:51.209196+00:00
-- url     : https://prove2.me/submissions/8ed15d0e-e9c3-4c9f-accb-61e715a8cd53

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_inAt_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution {ε : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hεO : ε ∈ IntAf X.B.I.F X.B.I.E)
    (hU : ∀ s ∈ IntAf X.B.I.F X.B.I.E, ∃ s' ∈ IntAf X.B.I.F X.B.I.E,
      ε * ((1 + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * s) * s') = ε)
    (k : (Fin D.R.rS ⊕ Fin D.R.rS) ⊕ Unit) : ε • (lfUR X u k - referenceFrameFamily X k) ∈ mL X.B.I X.B.g := by
  rcases k with (a | a) | ⟨⟩
  · have h := lf_inAt_eps hεO hU (X.basisApprox a).1
    have e : ε • (lfUR X u (Sum.inl (Sum.inl a)) - referenceFrameFamily X (Sum.inl (Sum.inl a))) =
        -(ε • (X.e0 a - incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX a)))) := by
      rw [← smul_neg, neg_sub]; rfl
    rw [e]
    exact neg_mem h
  · have h := lf_inAt_eps hεO hU (X.basisApprox a).2
    have e : ε • (lfUR X u (Sum.inl (Sum.inr a)) - referenceFrameFamily X (Sum.inl (Sum.inr a))) =
        -(ε • (X.f0 a - incl X.B.I (crdOf X.B.I X.ιE X.bas (X.fY a)))) := by
      rw [← smul_neg, neg_sub]; rfl
    rw [e]
    exact neg_mem h
  · exact lf_inAt_eps hεO hU (X.xu_z u)
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
