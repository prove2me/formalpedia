-- Prove2me | solution 1 for Formalism.L2.Col.clPf_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:07.497577+00:00
-- url     : https://prove2.me/submissions/a5af88f4-bda1-46b0-848c-3b2b9fb4c6e3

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
theorem _root_.solution {K : Type} [Field K] (a b c pg px pc tg tx tc u : K) (hu : u ≠ 0) :
    a * b * c * (pg * px * pc) * (tg * tx * tc)⁻¹ = a * (pg * u) * (tg * u)⁻¹ * (c * pc * tc⁻¹) * (b * px * tx⁻¹) := by
  linear_combination (-(a * b * c * pg * px * pc * tg⁻¹ * tx⁻¹ * tc⁻¹)) * (mul_inv_cancel₀ hu)
end Formalism.L2.Col
