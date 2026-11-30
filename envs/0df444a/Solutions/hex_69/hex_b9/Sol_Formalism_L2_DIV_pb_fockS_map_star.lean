-- Prove2me | solution 1 for Formalism.L2.DIV.pb_fockS_map_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:38.996247+00:00
-- url     : https://prove2.me/submissions/980c5dbe-3cac-4ca4-aca9-2139b7505d45

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [StarRing K]
namespace Formalism.L2.DIV
theorem _root_.solution {σ : Type} (f g : MvPolynomial σ K) :
    fockS (MvPolynomial.map (starRingEnd K) f) g = fockB f g := by
  rw [fockS_eq_sum _ g f.support (MvPolynomial.support_map_subset ..)]
  unfold fockB
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map, starRingEnd_apply, star_star]
end Formalism.L2.DIV
