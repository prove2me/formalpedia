-- Prove2me | solution 1 for Formalism.L2.Col.clPf_cons_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:04.265295+00:00
-- url     : https://prove2.me/submissions/41adc129-6b67-4eff-ad54-cab4f76a68d3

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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {i : ℕ} (hi : i + 1 < k₀) : symIdx k₀ rS (i + 1) = symIdx k₀ rS i + 1 ∨ i + 1 = k₀ + rS := by
  left
  unfold symIdx
  split_ifs <;> omega
end Formalism.L2.Col
