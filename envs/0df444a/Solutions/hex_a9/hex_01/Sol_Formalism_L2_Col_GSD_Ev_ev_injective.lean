-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.ev_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:10.199368+00:00
-- url     : https://prove2.me/submissions/39633899-37d7-4e77-9671-580cf4b091df

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution : Function.Injective E.ev := by
  intro x y h
  rw [E.ev_eq_lin x, E.ev_eq_lin y] at h
  have h1 := (LinearMap.ker_eq_bot.1 E.lin_ker) h
  apply S.bV.repr.injective
  ext i
  exact σ.injective (congrFun h1 i)
end Formalism.L2.Col.GSD.Ev
