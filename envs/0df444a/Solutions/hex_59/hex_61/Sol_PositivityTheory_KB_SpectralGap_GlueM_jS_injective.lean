-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.jS_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:24:46.939841+00:00
-- url     : https://prove2.me/submissions/5a494ca6-4e82-466e-97f7-f4abea8925f0

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
import Theorems.hex_29.hex_0a.Thm_PositivityTheory_KB_SpectralGap_GlueM_coe_jS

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
theorem _root_.solution : Function.Injective (jS L N) := by
  intro g g' h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  have h1 := congrArg (fun x : Sp L N => ((x w : Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) h
  simp only [coe_jS] at h1
  ext i j
  exact w.embedding.injective (congrFun (congrFun h1 i) j)
end PositivityTheory.KB.SpectralGap.GlueM
