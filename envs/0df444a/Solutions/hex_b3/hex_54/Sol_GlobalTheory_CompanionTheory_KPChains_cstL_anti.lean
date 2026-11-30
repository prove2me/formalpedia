-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KPChains.cstL_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:31:18.157706+00:00
-- url     : https://prove2.me/submissions/a82a07a0-d9a1-4ee2-8cdc-9657ac290843

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
import Theorems.hex_05.hex_94.Thm_GlobalTheory_CompanionTheory_KPChains_cstL_eq
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KPChains
open GlobalTheory.CompanionTheory.RealMult (cp Pair2)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq cp_jacobi sum_cp)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KPChains
theorem _root_.solution (i j k : Lt n) : cstL i j k = -cstL j i k := by
  rw [cstL_eq, cstL_eq]; ring
end GlobalTheory.CompanionTheory.KPChains
