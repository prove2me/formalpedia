-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.finite_order_of_totally_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:16:26.596367+00:00
-- url     : https://prove2.me/submissions/0790265d-fdbe-4f47-8ba0-3c552ada3ea9

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Theorems.hex_d8.hex_e4.Thm_Formalism_MainNotions_UnusedSlot33_totReal_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (hG : Formalism.MainNotions.Ext.FinOrdG) (D : D7) : DefiniteUnitaryFiniteOrder D := by
  intro σ _ J hJ hD U hU hUc y hy γ hγ hmem
  exact hG D.host.F D.host.E (fun φ => totReal_emb φ) σ D.R.k J hJ hD U hU hUc y hy γ hγ hmem
end Formalism.MainNotions.UnusedSlot33
