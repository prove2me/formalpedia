-- Prove2me | solution 1 for Formalism.L2.Col.GFam.Ev.ev_eq_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:06:47.177135+00:00
-- url     : https://prove2.me/submissions/ba72c3dd-f97b-45bf-99d1-4309721bfb25

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFam.Ev
theorem _root_.solution (x : F.V) : E.ev x = E.lin fun i => σ (F.bV.repr x i) := by
  conv_lhs => rw [← F.bV.sum_repr x]
  rw [map_sum, lin, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ => LinearMap.map_smulₛₗ E.ev _ _
end Formalism.L2.Col.GFam.Ev
