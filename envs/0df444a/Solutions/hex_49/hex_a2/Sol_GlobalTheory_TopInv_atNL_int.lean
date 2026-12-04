-- Prove2me | solution 1 for GlobalTheory.TopInv.atNL_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:31:00.487406+00:00
-- url     : https://prove2.me/submissions/98691eff-88ad-4423-aea8-b3523082b8cc

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution {N : ℕ} (i : ℕ) (w : Sp E N) (c : E) (h : ∀ l, IntAt P (w l / c)) : IntAt P (atNL E N i w / c) := by
  unfold atNL
  split_ifs with hi
  · exact h _
  · rw [LinearMap.zero_apply, zero_div]
    exact zero_mem (intS P)
end GlobalTheory.TopInv
