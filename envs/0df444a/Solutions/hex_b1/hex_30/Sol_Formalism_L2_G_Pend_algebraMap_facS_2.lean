-- Prove2me | solution 2 for Formalism.L2.G.Pend.algebraMap_facS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:20.340306+00:00
-- url     : https://prove2.me/submissions/a88bf4e9-bea8-4821-aadf-5f80e808f1c7

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)
namespace Formalism.L2.G.Pend
theorem _root_.solution (n : σ →₀ ℕ) : algebraMap K S (facS K n) = facS S n := by
  unfold facS
  rw [map_prod]
  exact Finset.prod_congr rfl fun x _ => map_natCast _ _
end Formalism.L2.G.Pend
