-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.scal_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:26.065544+00:00
-- url     : https://prove2.me/submissions/c5b251ce-2ec9-4931-8b71-8fc522a64583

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
theorem _root_.solution (s : InfinitePlace L → ℂˣ) (g : Gp L N) : scal L N s * g = g * scal L N s := by
  funext w
  apply Units.ext
  show Matrix.scalar (Fin N) (s w : ℂ) * ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
    ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * Matrix.scalar (Fin N) (s w : ℂ)
  exact (Matrix.scalar_commute _ (fun r' => Commute.all _ _) _).eq
end PositivityTheory.KB.SpectralGap.GlueM
