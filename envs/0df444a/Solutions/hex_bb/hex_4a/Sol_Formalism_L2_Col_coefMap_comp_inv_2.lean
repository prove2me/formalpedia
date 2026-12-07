-- Prove2me | solution 2 for Formalism.L2.Col.coefMap_comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:36:41.097456+00:00
-- url     : https://prove2.me/submissions/68f455ce-bead-4fc8-88e8-bc09db4f93dd

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
theorem solution {G : Type} [Group G] (f : G →* Kˣ) :
    ((Units.map ι.toMonoidHom).comp f)⁻¹ = (Units.map ι.toMonoidHom).comp f⁻¹ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
