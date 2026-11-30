-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.ofS_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:49.160109+00:00
-- url     : https://prove2.me/submissions/3fb629df-0ad0-41ca-84c1-44c5edd2dae3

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
theorem _root_.solution (π : 𝓞 L) (hπ : π ≠ 0) (q : Sp L N) (s : InfinitePlace L → ℂˣ)
    (hq : ∀ w, (q w : Matrix (Fin N) (Fin N) ℂ) = (s w : ℂ) • (dg L N π 1).map w.embedding) :
    ofS L N q = scal L N s * toP L N (qel L N π hπ) := by
  funext w
  apply Units.ext
  show (q w : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (s w : ℂ) *
    ((qel L N π hπ : GL (Fin N) L) : Matrix (Fin N) (Fin N) L).map w.embedding
  rw [hq, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  congr 2
  show dg L N π 1 = diagonal fun i : Fin N => if (i : ℕ) = 0 then (π : L) else 1
  simp only [dg, Nat.lt_one_iff]
end PositivityTheory.KB.SpectralGap.GlueM
