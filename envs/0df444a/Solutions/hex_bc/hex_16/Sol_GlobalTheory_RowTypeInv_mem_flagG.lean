-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.mem_flagG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:27:18.518418+00:00
-- url     : https://prove2.me/submissions/98854e6b-ab9b-40b8-9695-431a1c688142

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Theorems.hex_f6.hex_bb.Thm_GlobalTheory_RowTypeInv_mem_sclLat
import Theorems.hex_09.hex_07.Thm_GlobalTheory_RowTypeInv_fPos_zero
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_RowTypeInv_scE_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.RowTypeInv
theorem _root_.solution (k₀ n s : ℕ) (v : Sp E (n + 0)) :
    v ∈ flagG P q k₀ n 0 s ↔
      ∀ l : Fin (n + 0), IntAt P (((q : E) ^ (if s ≤ l.1 then 1 else 0 : ℤ))⁻¹ * v l) := by
  unfold flagG
  rw [mem_sclLat]
  refine forall_congr' fun l => ?_
  rw [scE_lt n _ l.1 l.2, fPos_zero k₀ n l.1 l.2, zero_add]
end GlobalTheory.RowTypeInv
