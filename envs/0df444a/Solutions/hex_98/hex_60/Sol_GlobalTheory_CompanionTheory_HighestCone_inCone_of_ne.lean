-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HighestCone.inCone_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:24:32.088165+00:00
-- url     : https://prove2.me/submissions/d3d083f1-9527-44f6-93dc-dac3fbc8928c

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_d8.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemCone
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HighestCone
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {K : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CompanionTheory.HighestCone
theorem _root_.solution (lev : Fin n → ℕ) (ev : V →ₗ[ℂ] ℂ) (μ ν : Fin n → ℝ)
    (hev : ∀ a v, ev (K a a v) = (μ a : ℂ) * ev v) (c : Fin n → Fin n → ℕ)
    (hc : ∀ a b, c a b ≠ 0 → lev b < lev a) (y : V)
    (hy : ∀ t, K t t y = (((ν t + shift c t : ℝ)) : ℂ) • y) (hne : ev y ≠ 0) :
    inCone lev (ν - μ) := by
  have hμ : ∀ t, μ t = ν t + shift c t := by
    intro t
    have h := hev t y
    rw [hy t, map_smul, smul_eq_mul] at h
    have := mul_right_cancel₀ hne h
    exact_mod_cast this.symm
  refine ⟨fun a b => c b a, fun a b h => hc b a h, fun x => ?_⟩
  rw [Pi.sub_apply, hμ x]
  have hs : shift c x = ∑ a, ∑ b, (c b a : ℝ) * ((if x = b then 1 else 0) - (if x = a then 1 else 0)) := by
    unfold shift
    rw [Finset.sum_comm]
  rw [hs, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring
end GlobalTheory.CompanionTheory.HighestCone
