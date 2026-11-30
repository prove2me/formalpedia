-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:22:34.874118+00:00
-- url     : https://prove2.me/submissions/ef9fdd13-b4ba-4761-a564-e6833bde4148

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Theorems.hex_82.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_X
import Theorems.hex_19.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_pow
import Theorems.hex_7b.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (j : ℕ) (ε : Fin N × Fin r →₀ ℕ) :
    (monomial ε (1 : K) : MvPolynomial (Fin N × Fin r) K) ∈
      YCond K (r := r) LL j ((∑ v : Fin N × Fin r, (ε v : ℤ) * (vWt LL j v.1 : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  have e : (monomial ε (1 : K) : MvPolynomial (Fin N × Fin r) K) = ∏ v : Fin N × Fin r, X v ^ ε v := by
    rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [e]
  exact ycond_prod LL j Finset.univ _ _ fun v _ => ycond_pow LL j _ (ycond_X LL j v.1 v.2) (ε v)
end Formalism.MainNotions.ColumnSystems.Pf
