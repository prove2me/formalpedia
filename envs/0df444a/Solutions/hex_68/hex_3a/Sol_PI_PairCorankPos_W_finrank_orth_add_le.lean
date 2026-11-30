-- Prove2me | solution 1 for PI.PairCorankPos.W.finrank_orth_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:38:44.706436+00:00
-- url     : https://prove2.me/submissions/bbdda6bc-e750-4b13-a8d5-33133f222f7b

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution (S : HSpace E) {ι : Type} [Fintype ι] (u : ι → S.V)
    (hu : LinearIndependent E u) (U : Submodule E S.V) (hU : ∀ i, u i ∈ U) :
    finrank E (orth S U) + Fintype.card ι ≤ finrank E S.V := by
  let Φ : S.V →ₗ[E] (ι → E) := LinearMap.pi (fun i => S.hT (u i))
  have hle : orth S U ≤ LinearMap.ker Φ := by
    intro v hv
    rw [LinearMap.mem_ker]
    funext i
    have h1 := (Submodule.mem_iInf _).1 hv (u i)
    have h2 := (Submodule.mem_iInf _).1 h1 (hU i)
    exact h2
  have hrange : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : ι → E := fun i => f (fun j => if i = j then 1 else 0) with hc
    set w : S.V := ∑ i, star (c i) • u i with hw
    have hwv : ∀ v, S.hT w v = 0 := by
      intro v
      have h1 : f (Φ v) = 0 := hfle (LinearMap.mem_range_self Φ v)
      rw [LinearMap.pi_apply_eq_sum_univ f (Φ v)] at h1
      rw [hw, map_sum, LinearMap.sum_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul,
        smul_eq_mul, mul_comm]
      rfl
    have hw0 : w = 0 := S.nondeg.1 w hwv
    have hci : ∀ i, c i = 0 := by
      intro i
      have := Fintype.linearIndependent_iff.1 hu (fun i => star (c i)) (by rw [← hw0])
      exact star_eq_zero.1 (this i)
    apply hf0
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : f (fun j => if i = j then 1 else 0) = 0 := hci i
    rw [this, smul_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := Submodule.finrank_mono hle
  omega
end PI.PairCorankPos.W
