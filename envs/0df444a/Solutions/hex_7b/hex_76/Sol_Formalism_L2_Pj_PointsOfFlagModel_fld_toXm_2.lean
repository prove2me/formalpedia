-- Prove2me | solution 2 for Formalism.L2.Pj.PointsOfFlagModel.fld_toXm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:00.070582+00:00
-- url     : https://prove2.me/submissions/1a026778-92b0-4957-a545-51c9865b1918

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.PointsOfFlagModel
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l}
theorem solution {p : ℕ} {T : Tower p Xo c} (y : Pt T .yy) : fld (toXm y) = fld y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
