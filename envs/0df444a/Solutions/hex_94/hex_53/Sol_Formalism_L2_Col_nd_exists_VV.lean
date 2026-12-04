-- Prove2me | solution 1 for Formalism.L2.Col.nd_exists_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:23:38.619306+00:00
-- url     : https://prove2.me/submissions/8ec0212c-b459-442c-8cd1-15e83b36bded

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_9d.hex_22.Thm_Formalism_L2_Col_ndX_ok
import Theorems.hex_b8.hex_2b.Thm_Formalism_L2_Col_VVTc_nonempty
import Theorems.hex_47.hex_5e.Thm_Formalism_L2_Col_exists_seenC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
namespace Formalism.L2.Col
theorem _root_.solution (u : ndPr.Word) : ∃ w : HeightOneSpectrum (𝓞 ndX.K), seenC ndPr u w ∧ (VVTc ndW u w).Nonempty := by
  obtain ⟨w, hw⟩ := exists_seenC ndX_ok ndPr_ok u
  exact ⟨w, hw, VVTc_nonempty ndW ndPr_ok hw ⟨(), Finset.mem_univ _⟩⟩
end Formalism.L2.Col
