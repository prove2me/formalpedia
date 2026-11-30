-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.idealPow_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:22.438243+00:00
-- url     : https://prove2.me/submissions/598bc190-ec63-453a-ac01-88a4048d8a14

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (τ : slopeLatticeData.FinPl K →₀ ℤ) (hτ : ∀ w, 0 ≤ τ w) : slopeLatticeData.idealPow τ ≤ 1 := by
  unfold slopeLatticeData.idealPow Finsupp.prod
  refine Finset.prod_induction _ (fun J => J ≤ (1 : FI)) (fun a b ha hb => ?_) le_rfl (fun w _ => ?_)
  · calc a * b ≤ 1 * 1 := mul_le_mul' ha hb
      _ = 1 := one_mul 1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hτ w)
    show ((w.1 : FI)) ^ τ w ≤ 1
    rw [hn, zpow_natCast]
    exact pow_le_one' FractionalIdeal.coeIdeal_le_one n
end Formalism.L2.GlobalTheoryTheory.FamRec
