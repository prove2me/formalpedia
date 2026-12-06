-- Prove2me | solution 2 for GlobalTheory.T.filtration_map_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:03.326964+00:00
-- url     : https://prove2.me/submissions/31c2c362-75b7-4b6f-b987-2d121d2eb507

import Mathlib
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariantStatement
import Theorems.hex_42.hex_e0.Thm_GlobalTheory_SteepMult_Equivariance_phiN_tAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V) (hN : KStable M.act N) (k : ℕ) (Z : Mat R S),
    IsKC Z → ∀ Ψ : (Fin k → NC R S) → N,
      phiN M.act N k (tAct k (restrAct M.act N hN) Z Ψ) = M.act Z (phiN M.act N k Ψ) := by
  first | exact @GlobalTheory.SteepMult.Equivariance.phiN_tAct | exact GlobalTheory.SteepMult.Equivariance.phiN_tAct | (intros; apply GlobalTheory.SteepMult.Equivariance.phiN_tAct <;> assumption)
end _root_.GlobalTheory.T
