-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_psi_nonneg_5eb58b516430
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:13:02.587716+00:00
-- url     : https://prove2.me/submissions/7e237999-5b82-4b99-b738-1a201c429612

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {κ : Type} [Fintype κ] (y : κ → ℂ) : 0 ≤ sumOfSquaredModuli y :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.2 (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) 3)
end Formalism.MainNotions.BridgeLemma₂
