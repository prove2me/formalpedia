-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_decay_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:47.84086+00:00
-- url     : https://prove2.me/submissions/992f3f52-be71-4f29-8ae8-f5327f281b0c

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Theorems.hex_14.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_ConvDec_of_decay
import Theorems.hex_4a.hex_60.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_lattice_count
import Theorems.hex_99.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_rrk_thr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
    (hn1 : 1 ≤ X.I.n) (h1 : X.GapAboveThreeHalvesPower) (h2 : X.GapAboveSquareRootThreshold 363) (hu : UnimodA X) (hc : ConvDecay X X.qq (X.h / 8))
    (hn : AllCount X (2 * (X.I.n : ℝ) ^ 2)) : X.KernelDiag :=
  kernel_diagonal_of_lattice_count D hloc X hX h1 hu
    (by have : (1 : ℝ) ≤ (X.I.n : ℝ) := by exact_mod_cast hn1
        positivity) (rrk_thr X hX h2) (ConvDec_of_decay X hX hc) hn
end Formalism.MainNotions.LeviCoordinates
