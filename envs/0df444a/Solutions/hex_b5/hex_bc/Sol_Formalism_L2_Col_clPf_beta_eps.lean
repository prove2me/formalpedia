-- Prove2me | solution 1 for Formalism.L2.Col.clPf_beta_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:36:57.253418+00:00
-- url     : https://prove2.me/submissions/ad707df0-3609-479e-934e-66d65f4ee0ef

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
theorem _root_.solution (hr : k₀ + rS < r) {p u : ℕ} (hp : p < k₀) (h1 : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t u)
    (h2 : betaExponentOfRanks k₀ rS r t u ≤ betaExponentOfRanks k₀ rS r t (k₀ + rS)) (hu : u ≠ k₀ + rS) : u < k₀ := by
  unfold betaExponentOfRanks symIdx at h1 h2
  have h0 := Nat.zero_le ((u - r) / t)
  have h0' := Nat.zero_le ((p - r) / t)
  have h0'' := Nat.zero_le ((k₀ + rS - r) / t)
  split_ifs at h1 h2 <;> omega
end Formalism.L2.Col
