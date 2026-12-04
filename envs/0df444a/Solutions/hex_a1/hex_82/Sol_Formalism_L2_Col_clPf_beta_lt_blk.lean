-- Prove2me | solution 1 for Formalism.L2.Col.clPf_beta_lt_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:14.356848+00:00
-- url     : https://prove2.me/submissions/4bc9cd19-0ac0-46d7-821e-7883ea66c3ee

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA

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
variable {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) (ht : 0 < t) {J u : ℕ} (hu : u < r + J * t) :
    betaExponentOfRanks k₀ rS r t u < r + J := by
  unfold betaExponentOfRanks
  split_ifs with hu'
  · unfold symIdx
    split_ifs <;> omega
  · have h := (Nat.div_lt_iff_lt_mul ht).mpr (show u - r < J * t by omega)
    omega
end Formalism.L2.Col
