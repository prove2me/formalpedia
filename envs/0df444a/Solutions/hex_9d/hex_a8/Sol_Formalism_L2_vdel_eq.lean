-- Prove2me | solution 1 for Formalism.L2.vdel_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:30:50.894811+00:00
-- url     : https://prove2.me/submissions/1dfb70ef-4984-4677-9a2e-4520906891be

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_f0.hex_ad.Thm_Formalism_L2_s0_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.nd.Loc) : D.nd.vdel i = ∑ k ∈ Finset.Ioo 0 D.R.t,
    (((max 1 (D.host.QS.factorization (D.nd.l i)) : ℕ) : ℚ) + (padicValNat (D.nd.l i) k : ℚ)) := by
  unfold NData.vdel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [s0_eq]
end Formalism.L2
