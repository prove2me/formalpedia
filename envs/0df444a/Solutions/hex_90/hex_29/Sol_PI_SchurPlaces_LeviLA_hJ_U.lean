-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.hJ_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:38.924052+00:00
-- url     : https://prove2.me/submissions/09f751c2-de3f-4ba3-b32e-654f39320924

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_91.hex_e0.Thm_PI_SchurPlaces_LeviLA_hJ_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε) (x y : Fin n → ℂ) :
    hJ ε ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ y) = hJ ε x y := by
  rw [hJ_mulVec, hU]; rfl
end PI.SchurPlaces.LeviLA
