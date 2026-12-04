-- Prove2me | solution 1 for GlobalTheory.SplitValuePow.not_isOfFinOrder_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:52.955484+00:00
-- url     : https://prove2.me/submissions/25d61c4e-de86-4c4a-9018-4b21a8c09266

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhereStatement
import Definitions.hex_5b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
import Definitions.hex_49.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsOfFinOrderHeckeCharacterValueCompletelySpli
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_SplitValuePow_val_pow
import Theorems.hex_3d.hex_e1.Thm_GlobalTheory_SplitValuePow_inf_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_CharVal_MaxV_pow
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_SplitValue_not_isOfFinOrder_val
import Theorems.hex_6d.hex_1f.Thm_GlobalTheory_T_exists_pow_heckeChar_unramified_everywhere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.SplitValuePow
namespace GlobalTheory.SplitValuePow
theorem _root_.solution : ∀ (D : D7) (χ : Formalism.L2.Host.HChar D.host.E) (a : D.what₂.Tau → ℚ) (p : ℕ), χ.HasInfQ (Formalism.L2.Host.embTau D) a → (∀ τ, a τ ≠ 0) → GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains.SplitsCompletely D p → ∀ w : HeightOneSpectrum (𝓞 D.host.E), (p : 𝓞 D.host.E) ∈ w.asIdeal → ¬ IsOfFinOrder (χ.val w) := by
  intro D χ a p ha ha0 hp w hw hfin
  obtain ⟨N, hN, hunr⟩ := GlobalTheory.T.exists_pow_heckeChar_unramified_everywhere D.host.E χ
  obtain ⟨n, hn2, hinf⟩ := ha
  have hn0 : ∀ τ, n τ ≠ 0 := fun τ h => ha0 τ (by have := hn2 τ; rw [h] at this; push_cast at this; linarith)
  have ht : ∀ v, (χ ^ N).TameAt v := fun v x hx _ => hunr v x hx
  have hinf' : (χ ^ N).HasInf (Formalism.L2.Host.embPsi D.host) (fun g => (N : ℤ) * n (D.eTau.symm g)) := by
    intro k
    rw [inf_pow, Units.val_pow_eq_pow_val, hinf k, ← Finset.prod_pow]
    refine Fintype.prod_equiv D.eTau _ _ fun τ => ?_
    show _ = _ ^ ((N : ℤ) * n (D.eTau.symm (D.eTau τ)))
    rw [Equiv.symm_apply_apply, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  refine GlobalTheory.SplitValue.not_isOfFinOrder_val D (χ ^ N) _ p ht hinf'
    (fun g => mul_ne_zero (by exact_mod_cast hN.ne') (hn0 _)) hp w hw ?_
  rw [val_pow]
  exact hfin.pow
end GlobalTheory.SplitValuePow
