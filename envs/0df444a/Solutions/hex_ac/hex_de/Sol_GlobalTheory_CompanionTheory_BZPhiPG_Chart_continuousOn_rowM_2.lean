-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZPhiPG.Chart.continuousOn_rowM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:31:25.416155+00:00
-- url     : https://prove2.me/submissions/eb7b51d1-e9cd-4c5b-afb9-473fdeee36ae

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_32.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnRowM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Chart
open GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k]
theorem solution {X ι : Type} [TopologicalSpace X] [DecidableEq ι] (ρ : X → ι → k) (c j : ι)
    (hρ : Continuous ρ) : Continuous fun x => rowM (ρ x) c j := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rowM; first | fun_prop | continuity | measurability | simp_all | aesop)
