-- Prove2me | solution 2 for Formalism.MainNotions.BridgeLemma.geo_castLE_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:40.48255+00:00
-- url     : https://prove2.me/submissions/ac459d90-f1aa-490b-9579-f5919d221b2c

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
theorem solution (b : Fin j) (hb : b.val < r) : Fin.castLE hj b = Fin.castSucc ⟨b.val, hb⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
