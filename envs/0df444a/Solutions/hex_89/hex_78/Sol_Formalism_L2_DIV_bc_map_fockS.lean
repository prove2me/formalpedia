-- Prove2me | solution 1 for Formalism.L2.DIV.bc_map_fockS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:36.247078+00:00
-- url     : https://prove2.me/submissions/1f5ef6f7-a821-4a39-ad47-cc0269a7dcb2

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh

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
namespace Formalism.L2.DIV
theorem _root_.solution {K K' : Type} [Field K] [StarRing K] [Field K'] [StarRing K'] (j : K →+* K')
    (hj : ∀ x, j (star x) = star (j x)) {σ : Type} (f g : MvPolynomial σ K) :
    fockS (MvPolynomial.map j f) (MvPolynomial.map j g) = j (fockS f g) := by
  rw [fockS_eq_sum _ _ f.support (support_map_subset j f), fockS, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, hj, coeff_map, coeff_map, map_natCast]
end Formalism.L2.DIV
