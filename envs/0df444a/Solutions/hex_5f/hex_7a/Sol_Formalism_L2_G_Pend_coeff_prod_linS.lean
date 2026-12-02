-- Prove2me | solution 1 for Formalism.L2.G.Pend.coeff_prod_linS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:36:12.907145+00:00
-- url     : https://prove2.me/submissions/5e0b9c47-3286-4bce-a25a-97e4048b5276

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_d1.hex_33.Thm_Formalism_L2_G_Pend_linS_eq
import Theorems.hex_9d.hex_6b.Thm_Formalism_L2_G_Pend_map_linP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
theorem _root_.solution (m n : σ →₀ ℕ) :
    algebraMap K S (MvPowerSeries.coeff n (m.prod fun s e => linS Lk s ^ e)) =
      coeff n (aeval (linP fun x y => algebraMap K S (Lk x y)) (monomial m (1 : S))) := by
  have h1 : (m.prod fun s e => linS Lk s ^ e) =
      ((m.prod fun s e => linP Lk s ^ e : MvPolynomial σ K) : MvPowerSeries σ K) := by
    rw [← coeToMvPowerSeries.ringHom_apply, Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, coeToMvPowerSeries.ringHom_apply, linS_eq]
  rw [h1, coeff_coe, ← coeff_map, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_pow, map_linP]
end Formalism.L2.G.Pend
