-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_lattice_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:17:25.262174+00:00
-- url     : https://prove2.me/submissions/b5db5efc-62a6-45b6-8a4e-1cf776ced32a

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Theorems.hex_d9.hex_b2.Thm_Formalism_MainNotions_LeviCoordinates_abs_kernel_L2_of_count_and_decay
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_20.hex_c3.Thm_Formalism_MainNotions_LeviCoordinates_PhiIdem_of
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_ab.hex_5f.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_local_projector_of_abs_kernel_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hloc : LocalProjectorRealPlace D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (h1 : X.GapAboveThreeHalvesPower) (hu : UnimodA X) {h' B : ℝ} (hB : 0 < B) (hthr : 16 * B * Real.sqrt (2 * (X.qq : ℝ)) ≤ h')
    (hc : ConvDec X X.qq h') (hn : AllCount X B) : X.KernelDiag :=
  kernel_diagonal_of_local_projector_of_abs_kernel_L2 D hloc X hX h1 hu
    (abs_kernel_L2_of_count_and_decay X (RegData_of_HypB X hX) (PhiIdem_of D hloc X hX h1) (X.qq_spec hX).1 hB hthr hc hn)
end Formalism.MainNotions.LeviCoordinates
