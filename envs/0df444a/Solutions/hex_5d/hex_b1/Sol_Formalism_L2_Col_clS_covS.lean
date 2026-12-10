-- Prove2me | solution 1 for Formalism.L2.Col.clS_covS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:07:47.002319+00:00
-- url     : https://prove2.me/submissions/10d66e2d-7934-4c6f-be1d-af527b952b83

import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Definitions.hex_09.hex_36.Def_Formalism_LocalToGlobal_Columns_ClXQSrcEvHolds
import Theorems.hex_67.hex_be.Thm_Formalism_L2_Col_clS_card
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_11.hex_3f.Thm_Formalism_L2_Col_clS_cov
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
namespace Formalism.L2.Col
theorem _root_.solution : TruncatedUnfoldingChangeOfVarsSource := by
  intro E _ _ _ P K _ n' c' n c hc hp hu psi D a b e hadd hint Ψ hsupp haD hinv r hr g hg hx hre _ heD A B hA hB _ wt y
  subst hc
  exact clS_cov (ciQ_mem P) hu hp (clS_card P) psi D a b e hadd hint Ψ hsupp haD hinv hr hg hx hre heD A B hA hB wt y
end Formalism.L2.Col
