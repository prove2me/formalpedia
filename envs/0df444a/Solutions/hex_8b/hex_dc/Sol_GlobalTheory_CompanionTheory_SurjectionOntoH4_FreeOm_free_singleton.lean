-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm.free_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:04:16.690638+00:00
-- url     : https://prove2.me/submissions/a3608478-76af-466e-8305-609003ba3789

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Definitions.hex_0f.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerFreeConeRing
import Theorems.hex_52.hex_2e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_FreeOm_free_of_bijective
import Theorems.hex_91.hex_96.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_FreeOm_free_Bp
import Theorems.hex_be.hex_4a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ChartBij_chart_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
theorem _root_.solution (k : Fin d) : Module.Free (R0 K n d {k}) Ω[R0 K n d {k}⁄K] := by
  haveI : Module.Free (Bp K n d) Ω[Bp K n d⁄K] := free_Bp
  exact free_of_bijective _ (ChartBij.chart_bijective (K := K) (n := n) k)
end GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
