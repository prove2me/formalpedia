-- Prove2me | solution 1 for GlobalTheory.SymLevelMul.fIdx_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:31:41.294047+00:00
-- url     : https://prove2.me/submissions/b149a5ee-f52c-4ed1-9c99-cf7449dc3939

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_2a.hex_10.Thm_GlobalTheory_SymLevelMul_fPos_fIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.SymLevelMul
theorem _root_.solution {k₀ c n p p' : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) (hp' : p' < n + c) :
    fIdx k₀ c n p = fIdx k₀ c n p' ↔ p = p' :=
  ⟨fun h => by rw [← (fPos_fIdx hk hp).2, h, (fPos_fIdx hk hp').2], fun h => by rw [h]⟩
end GlobalTheory.SymLevelMul
