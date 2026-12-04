-- Prove2me | solution 1 for GlobalTheory.DatumLaw.zs_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:31.649599+00:00
-- url     : https://prove2.me/submissions/3f4daf1d-9da4-4f91-be75-b76c967d9559

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.DatumLaw
theorem _root_.solution {k rS r p s : ℕ} (hp : p + 1 ≠ k) (h1 : s ≠ p + 1) (h2 : ¬ Zs k rS r s (p + 1)) (h3 : p ≠ s) :
    Zs k rS r p s := by
  have e1 := SymLevelInv.symIdx_cases k rS p
  have e2 := SymLevelInv.symIdx_cases k rS s
  have e3 := SymLevelInv.symIdx_cases k rS (p + 1)
  unfold Zs at *
  omega
end GlobalTheory.DatumLaw
