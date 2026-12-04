-- Prove2me | solution 1 for Formalism.L2.Col.LevFam.mem_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:45.872254+00:00
-- url     : https://prove2.me/submissions/11e2bdbd-2c73-4486-8a72-54063c677bb8

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n r : ℕ}
namespace Formalism.L2.Col
namespace LevFam
theorem _root_.solution {SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG) (h : ↥Λ.grp) (w : SG) :
    h.1 w ∈ (Λ w).H := h.2 w (Set.mem_univ w)
end LevFam
end Formalism.L2.Col
