-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.isJumpAll_of_isJumpV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:27:11.67739+00:00
-- url     : https://prove2.me/submissions/64b6dd81-5ea9-4182-acb0-e2a2c140dfd1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
import Theorems.hex_5e.hex_12.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelConstants_inf_inf_eq_of_inf_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l}
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
theorem _root_.solution (P : LocPrime l) (T : Lat K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (u : ℤ)
    (h : IsJumpV (P.PD K) T.ρ τ u) : IsJumpAll P T u := by
  intro h'
  apply h
  exact inf_inf_eq_of_inf_eq h'
end GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
