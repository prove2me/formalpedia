-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.latS_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:48.033653+00:00
-- url     : https://prove2.me/submissions/0c9c2e5d-8429-4e02-bdbe-2f5055a57540

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueM
theorem _root_.solution (x : Sp L N) (hx : x ∈ latS L N) : ∃ γ : Gm L N, ofS L N x = emb L N γ := by
  obtain ⟨γ, rfl⟩ := hx
  refine ⟨Matrix.SpecialLinearGroup.toGL γ, ?_⟩
  funext w
  apply Units.ext
  ext i j
  simp [ofS, emb, toP, toK, embO]
end PositivityTheory.KB.SpectralGap.GlueM
