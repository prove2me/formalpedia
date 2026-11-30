-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.gamma_quotient_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:22:21.139049+00:00
-- url     : https://prove2.me/submissions/4e10d0f2-2d57-4f9b-9cc9-9b4251fc9649

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatGammaQA := by
  intro O A₀ _ _ _ B hQ hw hrad
  obtain ⟨w, hw⟩ := hw
  have hQ' : B.Q = B.X + (B.p : A₀) := hQ
  refine ⟨1 + B.X * w, ?_, ⟨w, rfl⟩, ?_⟩
  · have := Ideal.mem_jacobson_bot.1 hrad w
    rwa [add_comm] at this
  · have h2 : B.γ B.X = B.X + B.X * B.Q * w := by linear_combination hw
    have h3 : B.γ B.Q = B.γ B.X + (B.p : A₀) := by
      conv_lhs => rw [hQ']
      rw [map_add, map_natCast]
    rw [h3, h2]
    linear_combination (-1 : A₀) * hQ'
end Formalism.RepresentationBoundsCohomology.JN
