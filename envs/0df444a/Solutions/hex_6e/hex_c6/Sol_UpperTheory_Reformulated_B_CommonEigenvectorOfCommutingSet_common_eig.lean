-- Prove2me | solution 1 for UpperTheory.Reformulated.B.CommonEigenvectorOfCommutingSet.common_eig
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:27:13.797947+00:00
-- url     : https://prove2.me/submissions/469ea942-bbb3-4537-8bc9-582b50de866d

import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalue
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem _root_.solution :
    ∀ {k : Type} [inst : Field k] [IsAlgClosed k]
    {V : Type} [inst_2 : AddCommGroup V] [inst_3 : _root_.Module k V] [FiniteDimensional k V] (S : Set (Module.End k V)),
    (∀ f ∈ S, ∀ f' ∈ S, f * f' = f' * f) →
      ∀ (d : ℕ) (W : Submodule k V),
        Module.finrank k ↥W = d →
          W ≠ ⊥ →
            (∀ f ∈ S, ∀ x ∈ W, (f : V → V) x ∈ W) → ∃ v ∈ W, v ≠ (0 : V) ∧ ∀ f ∈ S, ∃ (c : k), (f : V → V) v = c • v  := by
  intro k _ _ V _ _ _ S hS d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W hd hW hinv
    by_cases hsc : ∀ f ∈ S, ∃ c : k, ∀ x ∈ W, f x = c • x
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
      refine ⟨v, hv, hv0, fun f hf => ?_⟩
      obtain ⟨c, hc⟩ := hsc f hf
      exact ⟨c, hc v hv⟩
    push Not at hsc
    obtain ⟨f, hf, hns⟩ := hsc
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    let g : Module.End k W := f.restrict (hinv f hf)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue g
    set W' : Submodule k V := W ⊓ LinearMap.ker (f - algebraMap k (Module.End k V) c) with hW'
    have mem' : ∀ x, x ∈ W' ↔ x ∈ W ∧ f x = c • x := by
      intro x
      rw [hW', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
    have h1 : W' ≠ ⊥ := by
      obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
      intro h
      have : (w : V) ∈ W' := by
        rw [mem']
        refine ⟨w.2, ?_⟩
        have := hw.apply_eq_smul
        exact congrArg Subtype.val this
      rw [h, Submodule.mem_bot] at this
      exact hw.2 (Subtype.ext this)
    have h2 : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      obtain ⟨x, hx, hne⟩ := hns c
      rw [← h, mem'] at hx
      exact hne hx.2
    have h3 : Module.finrank k W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt h2
    have h4 : ∀ f' ∈ S, ∀ x ∈ W', f' x ∈ W' := by
      intro f' hf' x hx
      rw [mem'] at hx ⊢
      refine ⟨hinv f' hf' x hx.1, ?_⟩
      have := LinearMap.congr_fun (hS f hf f' hf') x
      rw [Module.End.mul_apply, Module.End.mul_apply] at this
      rw [this, hx.2, map_smul]
    obtain ⟨v, hv, hv0, hev⟩ := ih _ h3 W' rfl h1 h4
    exact ⟨v, ((mem' v).mp hv).1, hv0, hev⟩
